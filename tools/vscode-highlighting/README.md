# Alumina for Visual Studio Code

- Syntax highlighting
- Errors and warnings of the compiler in the editor, when a file is opened or saved. This needs `aluminac` ([how to install it](https://github.com/alumina-lang/alumina#installation)).

## Settings

- `alumina.compiler`: the compiler, if it is not `aluminac` in `PATH`.
- `alumina.check.files`: the files of the program. By default, these are all files in the directory of the one that is checked. If yours are in several directories, name the one that has them all, for example `["src"]`. In it, `net/http.alu` is the module `net::http`. Files can also be listed as for the compiler: `["main.alu", "net::http=net/http.alu"]`.
- `alumina.check.options`: more options for the compiler, for example `["--test", "--cfg", "threading"]`. `--test`, the default, also checks the tests.
- `alumina.check.enabled`: whether to check at all.

## Tasks

The problem matcher `$aluminac` finds the errors in the output of a build. In `.vscode/tasks.json`:

```json
{
  "version": "2.0.0",
  "tasks": [
    { "label": "build", "type": "shell", "command": "make", "group": "build", "problemMatcher": "$aluminac" }
  ]
}
```

## Development

`npm test` runs the tests. `npx @vscode/vsce package` makes the `.vsix` file, and `code --install-extension <file>` installs it.
