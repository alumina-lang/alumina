// What the compiler is run with, and what its output means. (Without VS Code's
// API, for the tests.)
const fs = require("fs");
const path = require("path");

// The files of the program: those of the setting `alumina.check.files`, or all
// in the directory of `file`.
function sourceArguments(files, file) {
  if (files.length > 0) {
    return files;
  }
  const directory = path.dirname(file);
  return fs
    .readdirSync(directory)
    .filter((name) => name.endsWith(".alu"))
    .sort()
    .map((name) => path.join(directory, name));
}

// The compiler counts columns in bytes, VS Code in UTF-16 units.
function toPosition(lines, line, column) {
  const bytes = Buffer.from(lines[line - 1] || "", "utf8");
  const before = bytes.subarray(0, column - 1).toString("utf8");
  // (VS Code leaves out a byte order mark.)
  return { line: line - 1, character: before.replace(/^\uFEFF/, "").length };
}

function place(diagnostic, folder, linesOf) {
  const file = path.resolve(folder, diagnostic.file);
  const lines = linesOf(file);
  return {
    file,
    start: toPosition(lines, diagnostic.line, diagnostic.column),
    end: toPosition(lines, diagnostic.end_line, diagnostic.end_column),
  };
}

function readLines(file) {
  try {
    return fs.readFileSync(file, "utf8").split("\n");
  } catch {
    return [];
  }
}

// The diagnostics in the output of `aluminac --diagnostics json` that was run in
// `folder`, and what else is in it. Those without a place have no `file`.
function parseOutput(output, folder, linesOf = readLines) {
  const diagnostics = [];
  const other = [];
  for (const line of output.split("\n")) {
    if (line === "") {
      continue;
    }
    let parsed;
    try {
      parsed = JSON.parse(line);
    } catch {
      // (Not from the compiler.)
    }
    if (!parsed || !parsed.related) {
      other.push(line);
      continue;
    }
    const related = [];
    let message = parsed.message;
    for (const note of parsed.related) {
      if (note.file === undefined) {
        message += `\n${note.level}: ${note.message}`;
      } else {
        related.push({ message: note.message, ...place(note, folder, linesOf) });
      }
    }
    diagnostics.push({
      level: parsed.level,
      message,
      lint: parsed.lint,
      related,
      ...(parsed.file === undefined ? {} : place(parsed, folder, linesOf)),
    });
  }
  return { diagnostics, other };
}

// The path of the compiler: a relative one is in `folder`, a name is in `PATH`.
function compilerPath(compiler, folder) {
  return folder && /[\\/]/.test(compiler) ? path.resolve(folder, compiler) : compiler;
}

module.exports = { compilerPath, sourceArguments, parseOutput };
