#!/usr/bin/env node
// Makes src/Help/Pages.geng, the pages `geng help` prints, from help/
// (geng-lang `geng-doc.md` §DC17, Dgmk53–Dgmk56). The pages are built into
// the binary as string literals, so `geng help` works offline and always
// matches the compiler it came with.
//
//   help/<topic>.md        a topic: `geng help <topic>`
//   help/hint/<name>.md    a hint: `geng help hint <name>`, which an error
//                          message names where stock linked a web page
//   help/llm.md            `geng help --llm`; a line `{{index}}` is where the
//                          packages go
//   help/standard.txt      the standard packages, a checkout path per line,
//                          whose names and summaries `--llm` lists
//
// Every hint an error message names must have its page, or this fails, and
// with it the build: a dead link cannot ship (Dgmk55). It reads the link
// calls themselves: the Haskell `D.link` (the name is its third string),
// `D.reflowLink` (its second) and `D.makeLink`, and the front end's
// `Terminal.Help.makeLink` (their first).
//
// `node scripts/help-pages.js --check` writes nothing, and fails when the
// module is not what it would write.

"use strict";

const fs = require("fs");
const path = require("path");

const root = path.resolve(__dirname, "..");
const help = path.join(root, "help");
const out = path.join(root, "src", "Help", "Pages.geng");

// The topics in the order `geng help` lists them; any other page follows,
// by name.
const ORDER = [
  "language",
  "refinements",
  "ownership",
  "checks",
  "performance",
  "quadratic",
  "memory",
  "native",
  "profile",
];

function fail(message) {
  process.stderr.write("help-pages: " + message + "\n");
  process.exit(1);
}

function read(file) {
  return fs.readFileSync(file, "utf8");
}

// A page's title is its first line, `# Title`; its summary is the paragraph
// after it, which `geng help` lists beside the topic.
function page(name, file) {
  const text = read(file);
  const lines = text.split("\n");
  if (!lines[0].startsWith("# ")) {
    fail(`${path.relative(root, file)} does not start with a "# Title" line`);
  }
  const rest = lines.slice(1);
  const start = rest.findIndex((l) => l.trim() !== "");
  const end = rest.findIndex((l, i) => i > start && l.trim() === "");
  const summary = rest
    .slice(start, end === -1 ? undefined : end)
    .map((l) => l.trim())
    .join(" ");
  if (start === -1 || summary === "") {
    fail(`${path.relative(root, file)} has no summary paragraph after its title`);
  }
  return { name, summary, text };
}

function pagesIn(dir, order) {
  if (!fs.existsSync(dir)) return [];
  const names = fs
    .readdirSync(dir)
    .filter((f) => f.endsWith(".md") && f !== "llm.md")
    .map((f) => f.slice(0, -3))
    .sort((a, b) => {
      const ia = order.indexOf(a);
      const ib = order.indexOf(b);
      if (ia !== -1 || ib !== -1) {
        return (ia === -1 ? order.length : ia) - (ib === -1 ? order.length : ib);
      }
      return a < b ? -1 : a > b ? 1 : 0;
    });
  return names.map((n) => page(n, path.join(dir, n + ".md")));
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

function standardPackages() {
  const list = path.join(help, "standard.txt");
  if (!fs.existsSync(list)) return [];
  return read(list)
    .split("\n")
    .map((l) => l.trim())
    .filter((l) => l !== "" && !l.startsWith("#"))
    .map((rel) => {
      const manifest = read(path.join(root, rel, "geng.toml"));
      const field = (key) => {
        const m = manifest.match(new RegExp(`^${key}\\s*=\\s*"([^"]*)"`, "m"));
        if (!m) fail(`${rel}/geng.toml has no ${key}`);
        return m[1];
      };
      return { name: field("name"), summary: field("summary") };
    });
}

function main() {
  const check = process.argv.includes("--check");
  const topics = pagesIn(help, ORDER);
  const hints = pagesIn(path.join(help, "hint"), []);
  const hintNames = new Set(hints.map((h) => h.name));

  const missing = [...linkedHints()].filter(([name]) => !hintNames.has(name));
  if (missing.length > 0) {
    fail(
      "an error message names a hint with no page in help/hint/:\n" +
        missing.map(([name, where]) => `  ${name}: ${where.join(", ")}`).join("\n")
    );
  }

  const llmFile = path.join(help, "llm.md");
  const llm = fs.existsSync(llmFile) ? read(llmFile) : "{{index}}\n";
  if (!llm.includes("{{index}}")) fail("help/llm.md has no {{index}} line");

  const pageList = (pages) =>
    pages.length === 0
      ? "[]"
      : "[ " +
        pages
          .map((p) => `{ name = ${literal(p.name)}, summary = ${literal(p.summary)}, text = ${literal(p.text)} }`)
          .join("\n    , ") +
        "\n    ]";

  const standard = standardPackages();
  const module = `module Help.Pages exposing (Page, hints, llm, standard, topics)

{-| The pages of \`geng help\`, made from \`help/\` by \`scripts/help-pages.js\`,
which the build runs: do not edit this module, edit the pages. -}


type alias Page =
    { name : String
    , summary : String
    , text : String
    }


topics : Array Page
topics =
    ${pageList(topics)}


hints : Array Page
hints =
    ${pageList(hints)}


llm : String
llm =
    ${literal(llm)}


standard : Array { name : String, summary : String }
standard =
    ${
      standard.length === 0
        ? "[]"
        : "[ " + standard.map((p) => `{ name = ${literal(p.name)}, summary = ${literal(p.summary)} }`).join("\n    , ") + "\n    ]"
    }
`;

  if (check) {
    const now = fs.existsSync(out) ? read(out) : "";
    if (now !== module) fail("src/Help/Pages.geng is not what help/ makes: run node scripts/help-pages.js");
    return;
  }
  fs.mkdirSync(path.dirname(out), { recursive: true });
  if (!fs.existsSync(out) || read(out) !== module) fs.writeFileSync(out, module);
  process.stdout.write(`help-pages: ${topics.length} topics, ${hints.length} hints, ${standard.length} standard packages\n`);
}

main();
