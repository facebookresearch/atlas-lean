# A submodule basis has at most as many elements as an ambient basis

Let $R$ be a semiring satisfying the strong rank condition: an injective $R$-linear map $R^a\to R^b$, for natural numbers $a,b$, forces $a\le b$. Let $M$ be a left $R$-semimodule (a commutative monoid under addition) and $N$ a subsemimodule of $M$. If $M$ has a basis indexed by a finite set $I$ and $N$ has a basis indexed by a finite set $J$, then $|J|\le |I|$. Both bases are part of the hypotheses.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Theorem 2.2, pp. 2–3, for the rank bound over a PID. The version for semirings satisfying the strong rank condition is not stated there.
- Pinned Mathlib: [Module.Basis.card_le_card_of_submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L346 "Module.Basis.card_le_card_of_submodule").
