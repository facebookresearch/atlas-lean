# Étale ring homomorphism

Let $f:R\to S$ be a unital homomorphism of commutative rings with identity. Give $S$ the $R$-algebra structure with structure map $f$, so that $r\cdot s=f(r)s$ for $r\in R$ and $s\in S$. The homomorphism $f$ is **étale** if $S$ with this structure is an [étale algebra over $R$](../etale-algebra.md).

## Sources

- Mathlib, [`RingHom.Etale`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Etale.lean#L31-L32 "RingHom.Etale").
- Mathlib, [`RingHom.smul_toAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L199-L202 "RingHom.smul_toAlgebra"), for the scalar action.
