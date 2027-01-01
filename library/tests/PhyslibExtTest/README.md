# PhyslibExtTest

Tests and diagnostics for the public API of
[`PhyslibExt`](../../PhyslibExt/README.md). Give each new predicate a witness that
it isn't vacuous, and cover what a plausible regression would break: boundary
values, simplification, and code that should fail to elaborate.

From the repository root, `lake build PhyslibExtTest` builds every test here; `lake test`
builds only `MathlibExtTest`.
