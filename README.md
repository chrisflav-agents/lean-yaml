# YAML parser for Lean

A YAML 1.2 parser for Lean (mostly) following the [specification](https://yaml.org/spec/1.2.2/). Compliance
with the specification is *not* proven, but all tests of the
[YAML Test Suite](https://github.com/yaml/yaml-test-suite) pass.

## Usage

Add this dependency to your project's `lakefile.toml`:

```toml
[[require]]
name = "Yaml"
git = "https://github.com/chrisflav/lean-yaml"
rev = "master"
```

## Tests

The tests are run in CI. To run them locally, you can use:

```bash
lake test
```
