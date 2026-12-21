# Detecting covers by open intervals

For points $a,b$ of a preorder, $b$ covers $a$ if and only if $a<b$ and the open interval $\{x:a<x<b\}$ is empty. Here $a<b$ means $a\le b$ but not $b\le a$.

## Sources

- Mathlib, [`covBy_iff_Ioo_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Cover.lean#L332 "covBy_iff_Ioo_eq").
