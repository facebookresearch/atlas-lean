# Localizing at non-zero-divisors preserves rank

Let $R$ be a commutative ring, $S$ a multiplicative submonoid of its non-zero-divisors, and $M,N$ two $R$-modules whose underlying types lie in the same Lean universe. If an $R$-linear map $M\to N$ exhibits $N$ as the localization of $M$ at $S$, their cardinal ranks over $R$ are equal without a universe lift.

Source: Mathlib, [`IsLocalizedModule.rank_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Localization.lean#L62 "IsLocalizedModule.rank_eq").
