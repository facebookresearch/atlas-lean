# CSLibExtTest

Tests and diagnostics for the public API of
[`CSLibExt`](../../CSLibExt/README.md). Cover what a plausible regression would
break: boundary values, simplification, decoding failures, and code that should
fail to elaborate.

From the repository root, `lake build CSLibExtTest` builds every test here; `lake test`
builds only `MathlibExtTest`.

<a id="encoded-regex-replay"></a>

## Runtime tests

Some tests also run the code. An `#eval` compares an algorithm's results with
literal answers or an independent oracle, on fixed, exhaustive or seeded inputs,
and a mismatch fails the build. Agreement on finitely many inputs is not a theorem
or a bound on cost.

<a id="reproduce-runtime-coverage"></a>To run one again and print what it covered:

```sh
lake --wfail build CSLibExtTest.Algorithms.Lean.DynamicProgramming.KnapsackRuntimeTests
lake env lean -DwarningAsError=true \
  library/tests/CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackRuntimeTests.lean
```
