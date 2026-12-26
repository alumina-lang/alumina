// What the compiler is run with, and what its output means. (Without VS Code's
// API, for the tests.)
const fs = require("fs");
const path = require("path");

// The module of a file in a directory of modules: `net/http.alu` is
// `net::http`, and `net/mod.alu` is `net`.
function moduleOf(relativePath) {
  const parts = relativePath.replace(/\.alu$/, "").split(path.sep);
  if (parts.length > 1 && parts[parts.length - 1] === "mod") {
    parts.pop();
  }
  return parts.join("::");
}

function sourcesIn(directory, recursive) {
  const files = [];
  for (const entry of fs.readdirSync(directory, { withFileTypes: true })) {
    const file = path.join(directory, entry.name);
    if (entry.isDirectory() && recursive && !entry.name.startsWith(".")) {
      files.push(...sourcesIn(file, true));
    } else if (entry.isFile() && entry.name.endsWith(".alu")) {
      files.push(file);
    }
  }
  return files.sort();
}

// The compiler's arguments for `files` (the setting: files, `module=file` or
// directories of modules, in `folder`). Without any, a program is all files of
// the directory that `file` is in.
function sourceArguments(files, folder, file) {
  if (files.length === 0) {
    return sourcesIn(path.dirname(file), false);
  }
  return files.flatMap((name) => {
    const full = path.resolve(folder, name);
    if (fs.existsSync(full) && fs.statSync(full).isDirectory()) {
      return sourcesIn(full, true).map((f) => `${moduleOf(path.relative(full, f))}=${f}`);
    }
    return [name];
  });
}

// The compiler counts columns in bytes, VS Code in UTF-16 units.
function toPosition(lines, line, column) {
  const bytes = Buffer.from(lines[line - 1] || "", "utf8");
  return { line: line - 1, character: bytes.subarray(0, column - 1).toString("utf8").length };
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

module.exports = { moduleOf, sourceArguments, parseOutput };
