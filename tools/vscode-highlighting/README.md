# Alumina for Visual Studio Code

- Syntax highlighting
- Compiler errors and warnings in the editor when a file is opened or saved. This requires `aluminac`; see the [installation instructions](https://github.com/alumina-lang/alumina#installation).

## Settings

| Setting | Description |
| --- | --- |
| `alumina.compiler` | Name or path of the compiler. Default: `aluminac` in `PATH`. |
| `alumina.check.enabled` | Enables or disables checking. |
| `alumina.check.files` | Source files or directories of the program, relative to the workspace folder. Default: all files in the directory of the current file. |
| `alumina.check.options` | Additional compiler options, e.g. `["--test", "--cfg", "threading"]`. The default is `["--test"]`, which also checks unit tests. |

If the source files are in multiple directories, set `alumina.check.files` to the common parent directory, e.g. `["src"]`. The file `src/net/http.alu` is then the module `net::http`. To specify module paths explicitly, use the syntax of the command line: `["main.alu", "net::http=net/http.alu"]`.

## Tasks

The `$aluminac` problem matcher detects errors and warnings in the output of a build task. Example for `.vscode/tasks.json`:

```json
{
  "version": "2.0.0",
  "tasks": [
    { "label": "build", "type": "shell", "command": "make", "group": "build", "problemMatcher": "$aluminac" }
  ]
}
```

## Development

To run the tests, use `npm test`. To build the extension, use `npx @vscode/vsce package`, and install the resulting `.vsix` file with `code --install-extension <file>`.
