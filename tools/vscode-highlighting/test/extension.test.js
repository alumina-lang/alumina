// The extension with the real compiler (`ALUMINAC`), and as much of VS Code as
// it uses.
const assert = require("node:assert");
const fs = require("node:fs");
const Module = require("node:module");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");

const compiler = process.env.ALUMINAC;

class Range {
  constructor(...ends) { this.ends = ends; }
}

function fakeVscode(settings) {
  const vscode = {
    DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
    Range,
    Location: class { constructor(uri, range) { Object.assign(this, { uri, range }); } },
    Diagnostic: class { constructor(range, message, severity) { Object.assign(this, { range, message, severity }); } },
    DiagnosticRelatedInformation: class { constructor(location, message) { Object.assign(this, { location, message }); } },
    Uri: { file: (fsPath) => ({ scheme: "file", fsPath }) },
    shown: new Map(),
    warnings: [],
    commands: { executeCommand() {} },
    window: {
      createOutputChannel: () => ({ appendLine() {}, dispose() {} }),
      showWarningMessage: async (message) => { vscode.warnings.push(message); },
    },
    languages: {
      createDiagnosticCollection: () => ({
        set: (uri, list) => { vscode.shown.set(uri.fsPath, list); vscode.changed(); },
        delete: (uri) => { vscode.shown.delete(uri.fsPath); vscode.changed(); },
        clear: () => { vscode.shown.clear(); vscode.changed(); },
      }),
    },
    workspace: {
      onDidOpenTextDocument() {},
      onDidSaveTextDocument: (listener) => { vscode.save = listener; },
      onDidChangeConfiguration: (listener) => { vscode.configure = () => listener({ affectsConfiguration: () => true }); },
      getConfiguration: () => ({ get: (key) => settings[key] }),
      getWorkspaceFolder: () => settings.folder && { uri: vscode.Uri.file(settings.folder) },
    },
    changed() {},
  };
  return vscode;
}

function load(vscode) {
  const original = Module._load;
  Module._load = (request, ...rest) => (request === "vscode" ? vscode : original(request, ...rest));
  try {
    delete require.cache[require.resolve("../extension")];
    const extension = require("../extension");
    extension.activate({ subscriptions: [] });
    return extension;
  } finally {
    Module._load = original;
  }
}

async function until(condition) {
  for (let i = 0; i < 400 && !condition(); i++) {
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
  assert.ok(condition(), "nothing happened");
}

test("errors appear and go away", { skip: !compiler && "ALUMINAC is not set" }, async () => {
  const folder = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "alumina-")));
  try {
    const main = path.join(folder, "main.alu");
    const other = path.join(folder, "other.alu");
    const vscode = fakeVscode({ compiler, "check.enabled": true, "check.files": [], "check.options": ["--test"], folder });
    load(vscode);
    const document = { languageId: "alumina", uri: vscode.Uri.file(main) };

    fs.writeFileSync(main, 'use other::f;\nfn main() { println!("{}", f()); }\n');
    fs.writeFileSync(other, 'fn f() -> i32 { 1 }\nfn unused() -> i32 { "ä" }\n#[test]\nfn t() { let x = 1; }\n');
    vscode.save(document);
    await until(() => vscode.shown.size > 0);
    assert.deepEqual([...vscode.shown.keys()], [other]);
    const list = vscode.shown.get(other).sort((a, b) => a.severity - b.severity);
    assert.deepEqual(list.map((d) => [d.severity, d.code, d.range.ends]), [
      [0, undefined, [1, 21, 1, 24]],
      [1, "unused_variable", [3, 13, 3, 14]],
    ]);
    assert.match(list[0].message, /^type mismatch: expected `i32`, found `&\[u8\]`/);

    fs.writeFileSync(other, "fn f() -> i32 { 1 }\n");
    vscode.save(document);
    await until(() => vscode.shown.size === 0);
  } finally {
    fs.rmSync(folder, { recursive: true });
  }
});

test("a missing compiler is reported once", async () => {
  const vscode = fakeVscode({ compiler: "/nowhere/aluminac", "check.enabled": true, "check.files": [], "check.options": [] });
  load(vscode);
  const document = { languageId: "alumina", uri: vscode.Uri.file(path.join(__dirname, "main.alu")) };
  vscode.save(document);
  await until(() => vscode.warnings.length > 0);
  vscode.save(document);
  await new Promise((resolve) => setTimeout(resolve, 300));
  assert.equal(vscode.warnings.length, 1);
});

test("a compiler that fails is reported, settings can be changed", { skip: process.platform === "win32" }, async () => {
  const folder = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "alumina-")));
  try {
    const fake = path.join(folder, "fake");
    const main = path.join(folder, "main.alu");
    const error = { level: "error", message: "m", file: main, line: 1, column: 1, end_line: 1, end_column: 2, related: [] };
    fs.writeFileSync(main, "x\n");
    fs.writeFileSync(fake, `#!/bin/sh\necho '${JSON.stringify(error)}' >&2\nexit 1\n`, { mode: 0o755 });
    const settings = { compiler: "./fake", "check.enabled": true, "check.files": [], "check.options": [], folder };
    const vscode = fakeVscode(settings);
    load(vscode);
    const document = { languageId: "alumina", uri: vscode.Uri.file(main) };
    vscode.save(document);
    await until(() => vscode.shown.size > 0);

    // It is killed by a signal.
    fs.writeFileSync(fake, "#!/bin/sh\nkill -SEGV $$\n");
    vscode.save(document);
    await until(() => vscode.warnings.length > 0);
    assert.match(vscode.warnings[0], /SIGSEGV/);
    assert.equal(vscode.shown.size, 0);

    fs.writeFileSync(fake, `#!/bin/sh\necho '${JSON.stringify(error)}' >&2\nexit 1\n`);
    vscode.save(document);
    await until(() => vscode.shown.size > 0);
    settings["check.enabled"] = false;
    vscode.configure();
    assert.equal(vscode.shown.size, 0);
  } finally {
    fs.rmSync(folder, { recursive: true });
  }
});
