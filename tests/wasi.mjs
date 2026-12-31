#!/usr/bin/env node
// Runs the tests of a program compiled with `--test` for WebAssembly, each in an instance of its own.
//
// Usage:
//   node tests/wasi.mjs <tests.wasm> [part of the name]

import { closeSync, mkdirSync, mkdtempSync, openSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { WASI } from 'node:wasi';

const [file, filter = ''] = process.argv.slice(2);
if (!file) {
  console.error('usage: node tests/wasi.mjs <tests.wasm> [part of the name]');
  process.exit(2);
}

const module = await WebAssembly.compile(readFileSync(file));
// (For tests that need files. It is all of the file system that they see.)
const directory = mkdtempSync(join(tmpdir(), 'alumina-wasi-'));
mkdirSync(join(directory, 'tmp'));
process.on('exit', () => rmSync(directory, { recursive: true, force: true }));

async function run(...args) {
  const path = join(directory, 'output');
  const output = openSync(path, 'w');
  const wasi = new WASI({
    version: 'preview1',
    args: ['tests', ...args],
    preopens: { '/': directory },
    stdout: output,
    stderr: output,
  });
  let error = '';
  try {
    const code = wasi.start(await WebAssembly.instantiate(module, wasi.getImportObject()));
    if (code !== 0) error = `exited with code ${code}`;
  } catch (e) {
    error = `trapped: ${e.message}`;
  } finally {
    closeSync(output);
  }
  return { error, output: readFileSync(path, 'utf8') };
}

const list = await run('--list');
if (list.error) {
  console.error(`cannot list the tests: ${list.error}\n${list.output}`);
  process.exit(1);
}
const tests = list.output.split('\n').filter((name) => name && name.includes(filter));

console.log(`running ${tests.length} tests`);
const failures = [];
let ignored = 0;
for (const name of tests.sort()) {
  if (name.endsWith(' (ignored)')) {
    ignored++;
    console.log(`test ${name.replace(/ \(ignored\)$/, '')} ... ignored.`);
    continue;
  }
  const { error, output } = await run('--exact', name);
  console.log(`test ${name} ... ${error ? 'FAILED' : 'ok'}.`);
  if (error) failures.push(`${name} ${error}\n${output}`);
}

for (const failure of failures) console.log(`\n---- ${failure}`);
const passed = tests.length - ignored - failures.length;
console.log(`\ntest result: ${failures.length ? 'FAILED' : 'ok'}. ${passed} passed; ${failures.length} failed; ${ignored} ignored`);
process.exit(failures.length ? 1 : 0);
