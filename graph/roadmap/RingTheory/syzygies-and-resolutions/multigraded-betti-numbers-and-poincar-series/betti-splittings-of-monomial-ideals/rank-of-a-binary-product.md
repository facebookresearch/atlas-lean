# Rank of a product of two finite free modules

Let $S$ be a semiring with identity satisfying the strong rank condition: for natural numbers $a,b$, an injective left $S$-linear map $S^a\to S^b$ implies $a\leq b$. If $M$ and $N$ are finitely generated free left $S$-modules, then their product has rank

$$
\operatorname{rank}_S(M\times N)=\operatorname{rank}_S M+\operatorname{rank}_S N.
$$

## Sources

- Mathlib, [`Module.finrank_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L158-L162).
- Mathlib, [`StrongRankCondition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/InvariantBasisNumber.lean#L114-L120), for the hypothesis.
