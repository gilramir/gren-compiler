// geng simulate's runner (geng-lang docs/m4-simulation.md §SM12 parts 4-5,
// §SM14). `Terminal.SimulateRunner` carries this file, generated from it by
// `simulate/embed.py`; geng simulate writes it beside the program it built
// with --simulate and starts it with node.
//
//   node geng_simulate.js PROGRAM MODULE BUDGET LATE [NAME] [CHOICES]
//
// Each run evaluates the program afresh, which gives it a scheduler and an
// engine of its own (§SM11), with the run's settings in
// globalThis.__gengSimulation. For each simulation, or the one NAME names:
// every run whose choices depart from the first option at most k times, for
// k = 0, 1, 2 and up, until one fails, the search ends, or half the budget
// (seconds) is spent; then seeds 1, 2, 3 and up for the rest. The first failing
// run found by the search departs the fewest times, so it is the shortest to
// read. CHOICES replays one run of NAME and prints it whole.
//
// The runs are on a worker thread with a 1 GiB stack, which a backend's
// worker has in a real build (D645): a simulated program serves its workers'
// requests on its own thread (§SM23), and the Core it reads is as deep as a
// real build's.
"use strict";
const fs = require("fs");
const worker_threads = require("worker_threads");

const [program, moduleName, budgetArg, lateArg, onlyName, replay] = worker_threads.isMainThread
  ? process.argv.slice(2)
  : worker_threads.workerData.argv;
const budget = Number(budgetArg) * 1000;
const late = Number(lateArg);
const eventLimit = 100000;
// The main thread only starts the worker.
const source = worker_threads.isMainThread ? "" : fs.readFileSync(program, "utf8").replace(/^#!.*\n/, "");
// The bundle gets `require`: an extern file sealed beside its simulation loads
// node's modules at its top, which does nothing a run can see (§SM16).
const load = new Function("console", "process", "require", source);

// One run: the simulation's outcome, the choices it took and its trace.
function runOnce(name, settings) {
  let report = null;
  let crash = null;
  const output = [];
  const names = [];
  const config = {
    name: name,
    late: late,
    driven: true,
    seed: settings.seed === undefined ? 1 : settings.seed,
    choices: settings.choices || [],
    search: !!settings.search,
    output: function (stream, text) { output.push(text); },
    names: function (given) { names.push(...given); },
    report: function (_, ok, message) { report = { ok: ok, message: message }; },
  };
  globalThis.__gengSimulation = config;
  const quiet = Object.create(console);
  quiet.error = function (e) { crash = crash || e; };
  quiet.log = function () { output.push(Array.from(arguments).join(" ") + "\n"); };
  // A process with no streams: the scheduler then adds no hooks of its own,
  // and a crash is thrown to this runner rather than ending node.
  const proc = { env: process.env, cpuUsage: function () { return process.cpuUsage(); }, exitCode: 0 };
  try {
    load.call({}, quiet, proc, require);
  } catch (e) {
    crash = crash || e;
  }
  const engine = config.engine;
  let events = 0;
  let endless = false;
  if (engine && crash === null) {
    try {
      while (engine.step()) {
        if (++events >= eventLimit) { endless = true; break; }
      }
    } catch (e) {
      crash = e;
    }
  }
  let failure = null;
  if (crash !== null) failure = "it crashed: " + (crash && crash.stack ? crash.stack.split("\n").slice(0, 3).join("\n    ") : String(crash));
  else if (endless) failure = "it did not end: " + eventLimit + " events, and more to come";
  else if (name !== "" && report === null) failure = "it stalled: the task never finished, and nothing was left to happen";
  else if (report !== null && !report.ok) failure = "the task failed: " + report.message;
  return {
    failure: failure,
    taken: engine ? engine.taken : [],
    trace: engine ? engine.trace : [],
    output: output.join(""),
    names: names,
  };
}

function choicesOf(run) {
  return run.taken.map((c) => c.option).join(".");
}

// Every run within `bound` departures, depth first; stops at the first that
// fails or when the clock passes `until`. `cut` says whether the bound kept
// any run out, so whether a larger bound has more to find.
function searchWithin(name, bound, until, seen) {
  let prefix = [];
  let runs = 0;
  let cut = false;
  for (;;) {
    if (Date.now() > until) return { runs, cut: true, failed: null, timedOut: true };
    const run = runOnce(name, { choices: prefix, search: true });
    const key = choicesOf(run);
    if (!seen.has(key)) {
      seen.add(key);
      runs++;
      if (run.failure) return { runs, cut, failed: run, timedOut: false };
    }
    let next = null;
    for (let i = run.taken.length - 1; i >= 0 && next === null; i--) {
      if (run.taken[i].option + 1 >= run.taken[i].of) continue;
      const departures = run.taken.slice(0, i).filter((c) => c.option > 0).length + 1;
      if (departures > bound) { cut = true; continue; }
      next = run.taken.slice(0, i).map((c) => c.option).concat([run.taken[i].option + 1]);
    }
    if (next === null) return { runs, cut, failed: null, timedOut: false };
    prefix = next;
  }
}

function printFailure(name, how, run) {
  const choices = choicesOf(run);
  console.log("-- SIMULATION FAILED: " + name);
  console.log("");
  console.log("Found by " + how + ", and " + run.failure.replace(/^/, ""));
  console.log("");
  console.log("Its events, in order:");
  for (const e of run.trace) console.log("  " + String(e.at).padStart(8) + " ms  " + e.label + (e.of > 1 ? "  (one of " + e.of + " due)" : ""));
  if (run.output !== "") {
    console.log("");
    console.log("What it wrote:");
    for (const line of run.output.replace(/\n$/, "").split("\n")) console.log("  " + line);
  }
  console.log("");
  console.log("Its choices are " + (choices === "" ? "none" : choices) + ". To run it again:");
  console.log("");
  console.log("  geng simulate " + moduleName + " --name=" + JSON.stringify(name) + " --replay=" + (choices === "" ? "-" : choices) + (late !== 2 ? " --late=" + late : ""));
  console.log("");
}

function simulate(name, until) {
  const started = Date.now();
  const half = started + (until - started) / 2;
  const seen = new Set();
  let runs = 0;
  let bound = 0;
  let every = false;
  for (;; bound++) {
    const found = searchWithin(name, bound, half, seen);
    runs += found.runs;
    if (found.failed) {
      printFailure(name, "the search, " + bound + " departure" + (bound === 1 ? "" : "s") + " from the first choice (run " + runs + ")", found.failed);
      return false;
    }
    if (found.timedOut) { bound--; break; }
    if (!found.cut) { every = true; break; }
  }
  if (every) {
    console.log(name + ": passed, every path: " + runs + " run" + (runs === 1 ? "" : "s") + " (" + ((Date.now() - started) / 1000).toFixed(1) + " s)");
    return true;
  }
  let seeds = 0;
  for (let seed = 1; Date.now() < until; seed++) {
    const run = runOnce(name, { seed: seed });
    seeds++;
    if (run.failure) {
      printFailure(name, "seed " + seed, run);
      return false;
    }
  }
  console.log(name + ": passed, " + runs + " runs within " + Math.max(bound, 0) + " departure" + (bound === 1 ? "" : "s") + ", then " + seeds + " seeds (" + ((Date.now() - started) / 1000).toFixed(1) + " s)");
  return true;
}

function main() {
  const listed = runOnce("", {});
  if (listed.failure) {
    console.log("-- SIMULATION FAILED: " + moduleName);
    console.log("");
    console.log("Before any simulation ran, " + listed.failure);
    return 1;
  }
  const names = listed.names;
  if (names.length === 0) {
    console.log("-- NO SIMULATIONS");
    console.log("");
    console.log(moduleName + "'s main ran no Simulation.run, so there was nothing to simulate.");
    return 1;
  }
  if (onlyName !== undefined && onlyName !== "" && !names.includes(onlyName)) {
    console.log("-- NO SUCH SIMULATION");
    console.log("");
    console.log(moduleName + " has no simulation named " + JSON.stringify(onlyName) + ". It has:");
    for (const n of names) console.log("  " + JSON.stringify(n));
    return 1;
  }
  if (replay !== undefined && replay !== "") {
    const which = onlyName || (names.length === 1 ? names[0] : "");
    if (which === "") {
      console.log("-- WHICH SIMULATION?");
      console.log("");
      console.log("A replay is of one simulation, and " + moduleName + " has " + names.length + ". Name it with --name.");
      return 1;
    }
    const choices = replay === "-" ? [] : replay.split(".").map(Number);
    const run = runOnce(which, { choices: choices, search: true });
    if (run.failure) {
      printFailure(which, "replaying the choices " + replay, run);
      return 1;
    }
    console.log(which + ": passed, replaying the choices " + replay);
    for (const e of run.trace) console.log("  " + String(e.at).padStart(8) + " ms  " + e.label);
    return 0;
  }
  const chosen = onlyName ? [onlyName] : names;
  const each = budget / chosen.length;
  let failed = 0;
  for (const name of chosen) if (!simulate(name, Date.now() + each)) failed++;
  return failed === 0 ? 0 : 1;
}

if (worker_threads.isMainThread) {
  const worker = new worker_threads.Worker(__filename, {
    workerData: { argv: process.argv.slice(2) },
    resourceLimits: { stackSizeMb: 1024 },
  });
  let status = null;
  worker.on("message", (code) => { status = code; });
  worker.on("error", (e) => { console.log("-- THE RUNNER STOPPED\n\n" + ((e && e.stack) || e)); });
  worker.on("exit", () => { process.exitCode = status === null ? 1 : status; });
} else {
  worker_threads.parentPort.postMessage(main());
}
