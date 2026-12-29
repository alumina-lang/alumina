// Shows the compiler's errors and warnings in the editor: `aluminac --check` is
// run when a file is opened or saved.
const { execFile } = require("child_process");
const path = require("path");
const vscode = require("vscode");
const { compilerPath, sourceArguments, parseOutput } = require("./check");

const SEVERITIES = {
  error: vscode.DiagnosticSeverity.Error,
  warning: vscode.DiagnosticSeverity.Warning,
  note: vscode.DiagnosticSeverity.Information,
  hint: vscode.DiagnosticSeverity.Hint,
};

let collection;
let output;
// What was last reported about a compiler that does not work.
let reported;
// By what is checked (a directory, or a folder with `alumina.check.files`): the
// running compiler, and the files that have diagnostics from it.
const running = new Map();
const shown = new Map();

function toRange(place) {
  return new vscode.Range(place.start.line, place.start.character, place.end.line, place.end.character);
}

function toDiagnostic(d, file) {
  const range = d.file === undefined ? new vscode.Range(0, 0, 0, 0) : toRange(d);
  const diagnostic = new vscode.Diagnostic(range, d.message, SEVERITIES[d.level]);
  diagnostic.source = "aluminac";
  diagnostic.code = d.lint;
  diagnostic.relatedInformation = d.related.map(
    (r) => new vscode.DiagnosticRelatedInformation(new vscode.Location(vscode.Uri.file(r.file), toRange(r)), r.message),
  );
  return [d.file === undefined ? file : d.file, diagnostic];
}

function show(key, diagnostics) {
  for (const file of shown.get(key) || []) {
    collection.delete(vscode.Uri.file(file));
  }
  const byFile = new Map();
  for (const [file, diagnostic] of diagnostics) {
    byFile.set(file, [...(byFile.get(file) || []), diagnostic]);
  }
  for (const [file, list] of byFile) {
    collection.set(vscode.Uri.file(file), list);
  }
  shown.set(key, [...byFile.keys()]);
}

// The compiler gave no diagnostics but an error: it is missing, too old for
// `--check`, or crashed.
async function reportFailure(compiler, error) {
  const message =
    error.code === "ENOENT"
      ? `Could not find the Alumina compiler \`${compiler}\`. Install aluminac, or specify its path in the settings.`
      : `The Alumina compiler \`${compiler}\` failed (${error.signal || error.code}). See the "Alumina" output channel for details.`;
  // (Once, not each time that a file is saved.)
  if (reported === message) {
    return;
  }
  reported = message;
  const settings = "Open Settings";
  const choice = await vscode.window.showWarningMessage(message, settings);
  if (choice === settings) {
    vscode.commands.executeCommand("workbench.action.openSettings", "alumina.compiler");
  }
}

function check(document) {
  if (document.languageId !== "alumina" || document.uri.scheme !== "file") {
    return;
  }
  const config = vscode.workspace.getConfiguration("alumina", document.uri);
  if (!config.get("check.enabled")) {
    return;
  }
  const file = document.uri.fsPath;
  const workspaceFolder = vscode.workspace.getWorkspaceFolder(document.uri);
  const files = workspaceFolder ? config.get("check.files") : [];
  const cwd = files.length > 0 ? workspaceFolder.uri.fsPath : path.dirname(file);

  let sources;
  try {
    sources = sourceArguments(files, file);
  } catch (error) {
    output.appendLine(`${error}`);
    return;
  }

  if (running.has(cwd)) {
    running.get(cwd).kill();
  }
  const compiler = compilerPath(config.get("compiler"), workspaceFolder && workspaceFolder.uri.fsPath);
  const args = ["--check", "--diagnostics", "json", ...config.get("check.options"), ...sources];
  const child = execFile(compiler, args, { cwd, maxBuffer: 1 << 26 }, (error, _stdout, stderr) => {
    if (running.get(cwd) !== child) {
      // (Another check has started since.)
      return;
    }
    running.delete(cwd);
    const result = parseOutput(stderr, cwd);
    const failed = error && result.diagnostics.length === 0;
    if (failed || result.other.length > 0) {
      output.appendLine([compiler, ...args].join(" "));
      output.appendLine([...result.other, ...(failed ? [`${error.signal || error.code}`] : [])].join("\n"));
    }
    if (failed) {
      reportFailure(compiler, error);
    } else {
      reported = undefined;
    }
    show(cwd, result.diagnostics.map((d) => toDiagnostic(d, file)));
  });
  running.set(cwd, child);
}

// With other settings, everything is checked anew.
function reset() {
  for (const child of running.values()) {
    child.kill();
  }
  running.clear();
  shown.clear();
  collection.clear();
  reported = undefined;
  if (vscode.window.activeTextEditor) {
    check(vscode.window.activeTextEditor.document);
  }
}

function activate(context) {
  collection = vscode.languages.createDiagnosticCollection("alumina");
  output = vscode.window.createOutputChannel("Alumina");
  context.subscriptions.push(
    collection,
    output,
    vscode.workspace.onDidOpenTextDocument(check),
    vscode.workspace.onDidSaveTextDocument(check),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration("alumina")) {
        reset();
      }
    }),
  );
  if (vscode.window.activeTextEditor) {
    check(vscode.window.activeTextEditor.document);
  }
}

function deactivate() {
  for (const child of running.values()) {
    child.kill();
  }
}

module.exports = { activate, deactivate };
