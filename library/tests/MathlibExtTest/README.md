# MathlibExtTest

Tests, benchmarks and diagnostics for the public API of
[`MathlibExt`](../../MathlibExt/README.md). Cover what a plausible regression would
break: boundary values, typeclass inference, simplification, and code that should
fail to elaborate.

`lake test` builds this library, but not the other test libraries.
