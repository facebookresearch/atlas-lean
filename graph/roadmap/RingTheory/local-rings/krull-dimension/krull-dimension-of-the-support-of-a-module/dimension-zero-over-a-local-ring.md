# Support of a zero-dimensional module over a local ring

Let $(R,\mathfrak m)$ be a commutative local ring with identity and $M$ an $R$-module of support dimension $0$. Then

$$\operatorname{Supp}_R(M)=V(\mathfrak m)=\{\mathfrak m\}.$$

Thus the primes at which $M$ has nonzero localization form exactly the closed point of the local spectrum. No finite-generation hypothesis on $M$ or Noetherian hypothesis on $R$ is required. The zero module does not satisfy the dimension hypothesis: its dimension is $-\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013: stability of support under specialization is posed as an exercise in (13.33), p. 81 (solution, p. 208). Proposition (13.35), p. 81, identifies empty support with the zero module. The dimension-zero local conclusion and the bottom-dimension convention are from Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [support_of_supportDim_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L86 "support_of_supportDim_eq_zero").
