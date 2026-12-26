const assert = require("node:assert");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");
const { compilerPath, sourceArguments, parseOutput } = require("../check");

test("a program is the files of a directory, or those that are set", () => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "alumina-"));
  try {
    for (const name of ["b.alu", "a.alu", "c.txt"]) {
      fs.writeFileSync(path.join(directory, name), "");
    }
    const file = path.join(directory, "b.alu");
    assert.deepEqual(sourceArguments([], file), [path.join(directory, "a.alu"), file]);
    assert.deepEqual(sourceArguments(["src", "x::b=b.alu"], file), ["src", "x::b=b.alu"]);
  } finally {
    fs.rmSync(directory, { recursive: true });
  }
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
  const { diagnostics, other } = parseOutput(`${JSON.stringify(error)}\nld: warning\nnull\n`, "/dir", () => lines);
  assert.deepEqual(other, ["ld: warning", "null"]);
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

test("a relative path of the compiler is in the workspace folder", () => {
  assert.equal(compilerPath("aluminac", "/work"), "aluminac");
  assert.equal(compilerPath("./bin/aluminac", "/work"), path.resolve("/work", "bin/aluminac"));
  assert.equal(compilerPath("./bin/aluminac", undefined), "./bin/aluminac");
});

test("a byte order mark is not a column", () => {
  const error = { level: "error", message: "m", file: "a.alu", line: 1, column: 5, end_line: 1, end_column: 6, related: [] };
  const { diagnostics } = parseOutput(JSON.stringify(error), "/dir", () => ["\uFEFFab"]);
  assert.deepEqual([diagnostics[0].start.character, diagnostics[0].end.character], [1, 2]);
});
