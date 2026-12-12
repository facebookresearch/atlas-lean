# Height of a root relative to a base

Let $B$ be a base of a root pairing over a commutative ring of characteristic zero. If a root has simple-root coordinates $(n_\alpha)_{\alpha\in B}$, its height relative to $B$ is the integer $\sum_{\alpha\in B}n_\alpha$.

## Sources

- Mathlib, [root height](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Base.lean#L539 "RootPairing.Base.height"), for the definition on all roots. The [coordinate-sum lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Base.lean#L543-L546 "RootPairing.Base.height_eq_sum") gives the value for any such expansion.
