const assert = require("node:assert");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");
const { moduleOf, sourceArguments, parseOutput } = require("../check");

function withFiles(names, f) {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "alumina-"));
  try {
    for (const name of names) {
      fs.mkdirSync(path.dirname(path.join(directory, name)), { recursive: true });
      fs.writeFileSync(path.join(directory, name), "");
    }
    f(directory);
  } finally {
    fs.rmSync(directory, { recursive: true });
  }
}

test("modules are named after files", () => {
  assert.equal(moduleOf("main.alu"), "main");
  assert.equal(moduleOf(path.join("net", "http.alu")), "net::http");
  assert.equal(moduleOf(path.join("net", "mod.alu")), "net");
  assert.equal(moduleOf("mod.alu"), "mod");
});

test("a program is the files of a directory, or those that are set", () => {
  withFiles(["a.alu", "b.alu", "c.txt", "src/main.alu", "src/net/mod.alu", "src/net/http.alu", "src/.x/y.alu"], (d) => {
    assert.deepEqual(sourceArguments([], d, path.join(d, "b.alu")), [path.join(d, "a.alu"), path.join(d, "b.alu")]);
    assert.deepEqual(sourceArguments(["a.alu", "x::b=b.alu", "src"], d, path.join(d, "b.alu")), [
      "a.alu",
      "x::b=b.alu",
      `main=${path.join(d, "src/main.alu")}`,
      `net::http=${path.join(d, "src/net/http.alu")}`,
      `net=${path.join(d, "src/net/mod.alu")}`,
    ]);
  });
});

test("places are converted, notes without one are part of the message", () => {
  const error = {
    level: "error", message: "m", file: "a.alu", line: 2, column: 6, end_line: 2, end_column: 8,
    related: [
      { level: "hint", message: "h" },
      { level: "note", message: "n", file: "/b.alu", line: 1, column: 1, end_line: 1, end_column: 2 },
    ],
  };
  const lines = ["", "ü😀 x"];
  const { diagnostics, other } = parseOutput(`${JSON.stringify(error)}\nld: warning\n`, "/dir", () => lines);
  assert.deepEqual(other, ["ld: warning"]);
  assert.deepEqual(diagnostics, [{
    level: "error", message: "m\nhint: h", lint: undefined, file: "/dir/a.alu",
    // (`ü` is two bytes and one unit, the emoji four and two.)
    start: { line: 1, character: 2 }, end: { line: 1, character: 4 },
    related: [{ message: "n", file: "/b.alu", start: { line: 0, character: 0 }, end: { line: 0, character: 0 } }],
  }]);
});

test("an error may have no place", () => {
  const { diagnostics } = parseOutput('{"level":"error","message":"cannot read","related":[]}\n', "/dir");
  assert.equal(diagnostics.length, 1);
  assert.equal(diagnostics[0].file, undefined);
});
