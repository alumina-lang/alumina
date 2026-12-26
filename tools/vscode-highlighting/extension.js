// Shows the compiler's errors and warnings in the editor: `aluminac --check` is
// run when a file is opened or saved.
const { execFile } = require("child_process");
const path = require("path");
const vscode = require("vscode");
const { sourceArguments, parseOutput } = require("./check");

const SEVERITIES = {
  error: vscode.DiagnosticSeverity.Error,
  warning: vscode.DiagnosticSeverity.Warning,
  note: vscode.DiagnosticSeverity.Information,
  hint: vscode.DiagnosticSeverity.Hint,
};

let collection;
let output;
let missingCompiler;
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

async function reportMissing(compiler) {
  // (Once, not each time that a file is saved.)
  if (missingCompiler === compiler) {
    return;
  }
  missingCompiler = compiler;
  const settings = "Open Settings";
  const choice = await vscode.window.showWarningMessage(
    `Cannot run \`${compiler}\` to check Alumina files. Install aluminac, or set where it is.`,
    settings,
  );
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
    sources = sourceArguments(files, cwd, file);
  } catch (error) {
    output.appendLine(`${error}`);
    return;
  }

  if (running.has(cwd)) {
    running.get(cwd).kill();
  }
  const compiler = config.get("compiler");
  const args = ["--check", "--diagnostics", "json", ...config.get("check.options"), ...sources];
  const child = execFile(compiler, args, { cwd, maxBuffer: 1 << 26 }, (error, _stdout, stderr) => {
    if (running.get(cwd) !== child) {
      // (Another check has started since.)
      return;
    }
    running.delete(cwd);
    if (error && error.code === "ENOENT") {
      reportMissing(compiler);
      return;
    }
    const result = parseOutput(stderr, cwd);
    if (result.other.length > 0) {
      output.appendLine([compiler, ...args].join(" "));
      output.appendLine(result.other.join("\n"));
    }
    show(cwd, result.diagnostics.map((d) => toDiagnostic(d, file)));
  });
  running.set(cwd, child);
}

function activate(context) {
  collection = vscode.languages.createDiagnosticCollection("alumina");
  output = vscode.window.createOutputChannel("Alumina");
  context.subscriptions.push(
    collection,
    output,
    vscode.workspace.onDidOpenTextDocument(check),
    vscode.workspace.onDidSaveTextDocument(check),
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
