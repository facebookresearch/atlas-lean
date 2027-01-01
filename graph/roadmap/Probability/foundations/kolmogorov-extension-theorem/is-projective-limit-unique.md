# Uniqueness of a projective limit of finite measures

Let $T$ be any index set and let $(E_t)_{t\in T}$ be measurable spaces. Equip every product with the product $\sigma$-algebra. For each finite $J\subseteq T$, let $P_J$ be a finite measure on $\prod_{t\in J}E_t$.

Let $\mu$ and $\nu$ be measures on $\prod_{t\in T} E_t$. Write $\pi_J$ for restriction to the coordinates in $J$. If for every finite $J\subseteq T$ both pushforwards $(\pi_J)_*\mu$ and $(\pi_J)_*\nu$ equal $P_J$, then $\mu=\nu$.

The index set may be empty. The hypotheses include $J=\varnothing$, whose product is a singleton. There is no separate finiteness assumption on $\mu$ or $\nu$, or topology assumption on the factors.

## Sources

- Mathlib, [`MeasureTheory.IsProjectiveLimit.unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Projective.lean#L148-L156) and the [definition of a projective limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Projective.lean#L112-L116).
