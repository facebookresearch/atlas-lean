# Module support dimension is bounded by ring dimension

Let $R$ be a commutative ring with identity and $M$ any $R$-module. Then $\dim_R M\leq\dim R$, comparing the dimension of the support of $M$ with the Krull dimension of the whole prime spectrum of $R$. There is no finite-generation or finite-dimension assumption. Here dimension counts strict inclusions of prime ideals in the support; the empty support has dimension $-\infty$ and unbounded finite chain lengths give $+\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (13.26), p. 80, for the support inside the prime spectrum; (21.1), p. 124, for measuring chains for a nonzero module. The pinned inequality uses extended dimensions for arbitrary modules.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim_le_ringKrullDim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L58 "Module.supportDim_le_ringKrullDim").
