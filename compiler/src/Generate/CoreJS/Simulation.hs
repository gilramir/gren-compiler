{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE QuasiQuotes #-}

-- | A simulation build's JavaScript (geng-lang @m4-simulation.md@ §SM12,
-- Dgmk63): the engine every simulated extern calls, and a module's extern file
-- made of its real implementation and its simulation.
--
-- On JavaScript the scheduler orders all of a program's work itself, and the
-- only nondeterminism is when each extern calls back and with what (§SM2). A
-- simulated extern hands its completion to the engine instead of to the host,
-- and the engine fires those completions one at a time, at virtual times,
-- whenever the program has nothing else to do. Every choice it makes (which of
-- the events due at once fires, how late a timer is) goes through 'choose', so
-- a run is its choices: drawn from a seed, or given as a prefix by a search.
module Generate.CoreJS.Simulation
  ( engine,
    engineLines,
    combined,
  )
where

import Data.ByteString qualified as BS
import Data.ByteString.Builder qualified as B
import Data.ByteString.Char8 qualified as BSC
import Data.ByteString.Lazy qualified as BL
import Data.Name qualified as Name
import Text.RawString.QQ (r)

-- | The engine, @_GengSim@, which comes before everything else in the bundle.
--
-- Its settings come from @globalThis.__gengSimulation@ when a runner set it,
-- and otherwise from the environment, so a simulation build run by @node@ on
-- its own is one seeded run:
--
--   * @seed@ (@GENG_SIMULATION_SEED@, 1): the choices not given, and entropy.
--   * @late@ (@GENG_SIMULATION_LATE@, 0): how many milliseconds late a timer
--     may fire, a choice, since exact timers hide real timing (§SM3).
--   * @start@ (@GENG_SIMULATION_START@, 2030-01-01): @Time.now@ at time 0, in
--     milliseconds. Fixed, so that a run repeats, and later than when the
--     code was written: a program that checks the clock is past a date it
--     knows (@accept/core-time@ does) passes.
--   * @choices@: a prefix of choices, taken first; after it a choice is the
--     seed's, or the first option when @search@ is set (§SM11).
--   * @driven@: the runner fires the events itself, with @step@; otherwise
--     the engine runs them as soon as the program is idle.
--   * @output@: a function the console's text goes to; otherwise the real
--     stdout and stderr, which are written to and never waited on.
--
-- A runner (@geng simulate@'s, §SM14) also finds the engine as
-- @globalThis.__gengSimulation.engine@, to step it and read its trace: each
-- event that fired, at its virtual time, with what the extern that made it
-- called it.
engine :: B.Builder
engine =
  B.byteString engineText

engineLines :: Int
engineLines =
  BSC.count '\n' engineText

engineText :: BS.ByteString
engineText =
  [r|var _GengSim = (function () {
  var config = (typeof globalThis !== "undefined" && globalThis.__gengSimulation) || {};
  var env = typeof process !== "undefined" && process.env ? process.env : {};
  var setting = function (name, variable, fallback) {
    if (config[name] !== undefined) return config[name];
    if (env[variable] !== undefined && env[variable] !== "") return Number(env[variable]);
    return fallback;
  };
  var seed = setting("seed", "GENG_SIMULATION_SEED", 1);
  var late = setting("late", "GENG_SIMULATION_LATE", 0);
  var start = setting("start", "GENG_SIMULATION_START", 1893456000000);
  var prefix = config.choices || [];
  var search = !!config.search;
  // xorshift32, each stream from the seed scrambled first: a small seed's
  // first values are small otherwise, and every run chooses the same (§SM3).
  var stream = function (salt) {
    var s = Math.imul((seed >>> 0) ^ salt, 0x85ebca6b) >>> 0 || 1;
    return function () {
      s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0;
      return s;
    };
  };
  var chooser = stream(0x9e3779b9);
  var entropic = stream(0x7f4a7c15);
  var now = 0;
  var sequence = 0;
  var pending = [];
  var taken = [];
  var scheduled = false;
  var choose = function (n) {
    if (n <= 1) return 0;
    var i = taken.length;
    var option = i < prefix.length ? prefix[i] : search ? 0 : chooser() % n;
    if (!(option >= 0 && option < n)) throw new Error("simulation: choice " + i + " is " + option + ", and there are " + n + " options");
    taken.push({ option: option, of: n });
    return option;
  };
  var wake = function () {
    if (scheduled || config.driven) return;
    scheduled = true;
    setTimeout(run, 0);
  };
  var trace = [];
  // Faults (§SM21): how many a run may still have, which a simulation sets
  // when it starts (`Simulation.withFaults`). While one is left, each
  // operation that can fail asks `fault`, a choice of two whose second option
  // is the fault, so a bounded search tries the fewest faults first. None
  // left, it asks nothing, and a run's choices are what they were without.
  var faultsLeft = 0;
  var fault = function (label) {
    if (faultsLeft <= 0) return false;
    if (choose(2) !== 1) return false;
    faultsLeft--;
    trace.push({ at: now, label: "a fault: " + label, of: 1 });
    return true;
  };
  var at = function (delay, fire, label) {
    var ev = { at: now + Math.max(0, delay), fire: fire, live: true, sequence: sequence++, label: label || "an event" };
    pending.push(ev);
    wake();
    return function () { ev.live = false; };
  };
  var step = function () {
    pending = pending.filter(function (e) { return e.live; });
    if (pending.length === 0) return false;
    var t = Infinity;
    for (var i = 0; i < pending.length; i++) if (pending[i].at < t) t = pending[i].at;
    var due = pending.filter(function (e) { return e.at === t; });
    var ev = due[choose(due.length)];
    ev.live = false;
    now = t;
    trace.push({ at: t, label: ev.label, of: due.length });
    ev.fire();
    return true;
  };
  var run = function () {
    scheduled = false;
    while (step()) {}
  };
  var output = function (stream, text) {
    if (config.output) config.output(stream, text);
    else if (typeof process !== "undefined" && process[stream]) process[stream].write(text);
    else (stream === "stderr" ? console.error : console.log)(text);
  };
  // The process's environment (§SM19): a runner's `environment` setting, or
  // a small fixed one, so that a run repeats, with what the simulation adds
  // (`Simulation.withEnvironment`). node's simulation reads it, and a child
  // inherits it (§SM23).
  var added = {};
  var environment = function () {
    return Object.assign({}, config.environment !== undefined ? config.environment : {
      HOME: "/home/simulation",
      LANG: "C.UTF-8",
      PATH: "/usr/local/bin:/usr/bin:/bin",
      PWD: "/home/simulation/work",
      SHELL: "/bin/sh",
      USER: "simulation",
    }, added);
  };
  var engine = {
    at: at,
    environment: environment,
    addEnvironment: function (variables) { added = Object.assign({}, added, variables); },
    timer: function (delay, fire, label) {
      var lateBy = choose(late + 1);
      return at(delay + lateBy, fire, (label || "a timer") + (lateBy > 0 ? " (" + lateBy + " ms late)" : ""));
    },
    choose: choose,
    fault: fault,
    allowFaults: function (n) { faultsLeft = n; },
    now: function () { return now; },
    start: start,
    entropy: function () { return [entropic(), entropic()]; },
    output: output,
    step: step,
    taken: taken,
    trace: trace,
    config: config,
  };
  config.engine = engine;
  return engine;
}());
|]

-- | A module's extern file in a simulation build: its real implementation,
-- sealed in a scope of its own, then its simulation. Each pure function the
-- program reaches is the real one; each 'Task' one must be the simulation's,
-- and one the simulation does not declare stops the program when it loads,
-- naming the file, rather than falling back to the real one: a run that mixes
-- real effects with simulated ones is not a simulation (§SM3).
combined :: Name.Name -> BS.ByteString -> BS.ByteString -> [Name.Name] -> [Name.Name] -> BS.ByteString
combined modul real simulation pures tasks =
  BL.toStrict . B.toLazyByteString $
    "var _GengSim_real = (function () {\n"
      <> B.byteString real
      <> "\n;return {"
      <> mconcat [n <> ": typeof " <> n <> " === 'undefined' ? undefined : " <> n <> ", " | f <- pures, let n = Name.toBuilder f]
      <> "};\n}());\n"
      <> B.byteString simulation
      <> "\n"
      <> mconcat ["var " <> n <> " = _GengSim_real." <> n <> ";\n" | f <- pures, let n = Name.toBuilder f]
      <> mconcat
        [ "if (typeof "
            <> n
            <> " !== 'function') throw new Error("
            <> quoted ("src/Ext/Sim/" ++ Name.toChars modul ++ ".js does not declare " ++ Name.toChars f ++ ", which a simulation build needs (geng-lang m4-simulation.md SM12)")
            <> ");\n"
        | f <- tasks,
          let n = Name.toBuilder f
        ]

quoted :: String -> B.Builder
quoted s =
  B.stringUtf8 (show s)
