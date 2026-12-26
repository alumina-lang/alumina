const assert = require("node:assert");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");
const { sourceArguments, parseOutput } = require("../check");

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
