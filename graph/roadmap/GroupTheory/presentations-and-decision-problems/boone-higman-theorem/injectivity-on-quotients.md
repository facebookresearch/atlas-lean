# Injectivity of a homomorphism induced on quotient groups

Let $f:G\to H$ be a homomorphism of groups and let $N\trianglelefteq G$ and $M\trianglelefteq H$ be normal subgroups. Suppose $N\subseteq f^{-1}(M)$, so that $gN\mapsto f(g)M$ defines a homomorphism $G/N\to H/M$. This induced homomorphism is injective if and only if $f^{-1}(M)\subseteq N$. There is no injectivity or surjectivity assumption on $f$.

## Sources

- Mathlib, [`QuotientGroup.map_injective_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Defs.lean#L339 "QuotientGroup.map_injective_iff").
