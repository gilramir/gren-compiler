#!/usr/bin/env node
// Two jobs for `geng help` (geng-lang `geng-doc.md` §DC17, §DC19,
// Dgmk53–Dgmk57), whose pages are read from help/ when asked for.
//
// Every hint an error message names must have its page, help/hint/<name>.md,
// or this fails, and with it the build: a dead link cannot ship (Dgmk55). It
// reads the link calls themselves: the Haskell `D.link` (the name is its third
// string), `D.reflowLink` (its second) and `D.makeLink`, and the front end's
// `Terminal.Help.makeLink` (their first).
//
// It writes src/Help/Standard.geng: the name and summary of each standard
// package, which `geng help --llm` lists: every package in the standard
// library, the geng-lang tree's std/, with its manifest's summary.
//
// `node scripts/help-pages.js --check` writes nothing, and fails when the
// module is not what it would write.

"use strict";

const fs = require("fs");
const path = require("path");

const root = path.resolve(__dirname, "..");
const help = path.join(root, "help");
const out = path.join(root, "src", "Help", "Standard.geng");

function fail(message) {
  process.stderr.write("help-pages: " + message + "\n");
  process.exit(1);
}

function read(file) {
  return fs.readFileSync(file, "utf8");
}

// A Geng string literal: JSON's escapes, but a `\u` escape takes braces.
function literal(s) {
  return JSON.stringify(s).replace(/\\u([0-9a-fA-F]{4})/g, "\\u{$1}").replace(/\\b/g, "\\u{0008}").replace(/\\f/g, "\\u{000C}");
}

// The string literals of a source after a position: Haskell's and Geng's
// alike, with Haskell's `\` gaps across lines.
function stringsAfter(src, from, count) {
  const found = [];
  let i = from;
  while (found.length < count && i < src.length) {
    const c = src[i];
    if (c === '"' && src.slice(i, i + 3) !== '"""') {
      let j = i + 1;
      let value = "";
      while (j < src.length && src[j] !== '"') {
        if (src[j] === "\\") {
          if (/\s/.test(src[j + 1])) {
            j = src.indexOf("\\", j + 1) + 1;
            continue;
          }
          value += src[j + 1];
          j += 2;
          continue;
        }
        value += src[j];
        j += 1;
      }
      found.push(value);
      i = j + 1;
    } else if (c === ")" || c === "]") {
      // the call ended before its strings did: a name given by a variable
      return found;
    } else {
      i += 1;
    }
  }
  return found;
}

function walk(dir, ext, files) {
  if (!fs.existsSync(dir)) return files;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, entry.name);
    if (entry.isDirectory()) walk(p, ext, files);
    else if (entry.name.endsWith(ext)) files.push(p);
  }
  return files;
}

// Every hint an error message names, with where.
function linkedHints() {
  const calls = [
    { re: /\bD\.link\b/g, nth: 3 },
    { re: /\bD\.reflowLink\b/g, nth: 2 },
    { re: /\bD\.makeLink\b/g, nth: 1 },
    { re: /\bTerminal\.Help\.makeLink\b/g, nth: 1 },
  ];
  const files = [
    ...walk(path.join(root, "compiler", "src"), ".hs", []),
    ...walk(path.join(root, "builder", "src"), ".hs", []),
    ...walk(path.join(root, "terminal"), ".hs", []),
    ...walk(path.join(root, "src"), ".geng", []),
  ];
  const linked = new Map();
  for (const file of files) {
    const src = read(file);
    for (const { re, nth } of calls) {
      for (const m of src.matchAll(re)) {
        const strings = stringsAfter(src, m.index + m[0].length, nth);
        if (strings.length < nth) continue;
        const name = strings[nth - 1];
        const line = src.slice(0, m.index).split("\n").length;
        if (!linked.has(name)) linked.set(name, []);
        linked.get(name).push(`${path.relative(root, file)}:${line}`);
      }
    }
  }
  return linked;
}

// The standard packages are the geng-lang tree's std/, a link per package
// (geng-lang releasing.md §RL15): core first, then the rest by name. GENG_STD
// names another.
function standardPackages() {
  const std = process.env.GENG_STD || path.join(root, "..", "..", "..", "std");
  if (!fs.existsSync(std)) return [];
  const names = fs
    .readdirSync(std)
    .filter((n) => !n.startsWith(".") && fs.existsSync(path.join(std, n, "geng.toml")))
    .sort((a, b) => (a === "core" ? -1 : b === "core" ? 1 : a < b ? -1 : a > b ? 1 : 0));
  return names.map((n) => {
    const manifest = read(path.join(std, n, "geng.toml"));
    const field = (key) => {
      const m = manifest.match(new RegExp(`^${key}\\s*=\\s*"([^"]*)"`, "m"));
      if (!m) fail(`std/${n}/geng.toml has no ${key}`);
      return m[1];
    };
    return { name: field("name"), summary: field("summary") };
  });
}

function main() {
  const check = process.argv.includes("--check");
  const hintDir = path.join(help, "hint");
  const hintNames = new Set(
    fs.existsSync(hintDir) ? fs.readdirSync(hintDir).filter((f) => f.endsWith(".md")).map((f) => f.slice(0, -3)) : []
  );

  const missing = [...linkedHints()].filter(([name]) => !hintNames.has(name));
  if (missing.length > 0) {
    fail(
      "an error message names a hint with no page in help/hint/:\n" +
        missing.map(([name, where]) => `  ${name}: ${where.join(", ")}`).join("\n")
    );
  }

  const standard = standardPackages();
  const module = `module Help.Standard exposing (packages)

{-| The standard packages \`geng help --llm\` lists, with their summaries, made
from their manifests by \`scripts/help-pages.js\`, which the build runs: do not
edit this module, edit \`the standard library (std/)\` or a manifest. -}


packages : Array { name : String, summary : String }
packages =
    ${
      standard.length === 0
        ? "[]"
        : "[ " + standard.map((p) => `{ name = ${literal(p.name)}, summary = ${literal(p.summary)} }`).join("\n    , ") + "\n    ]"
    }
`;

  if (check) {
    const now = fs.existsSync(out) ? read(out) : "";
    if (now !== module) fail("src/Help/Standard.geng is not what the manifests make: run node scripts/help-pages.js");
    return;
  }
  fs.mkdirSync(path.dirname(out), { recursive: true });
  if (!fs.existsSync(out) || read(out) !== module) fs.writeFileSync(out, module);
  process.stdout.write(`help-pages: ${hintNames.size} hints for ${linkedHints().size} linked, ${standard.length} standard packages\n`);
}

main();
