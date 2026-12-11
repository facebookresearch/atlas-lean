# The universal factorization ring for a fixed monic polynomial

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. Let $C=R[a_0,\ldots,a_{n-1}]$ map to $R$ by $a_i\mapsto [X^i]p$. Write $B=R[b_0,\ldots,b_{m-1}]$ and $D=R[c_0,\ldots,c_{k-1}]$. Give $B\otimes_R D$ the $C$-algebra structure obtained by multiplying the generic monic factors of slots $m,k$ and reading their product coefficients. The **universal factorization ring** of $p$ for these ordered slots is

$$U=R\otimes_C(B\otimes_R D),$$

viewed as an $R$-algebra through the left factor.

## Related results

- [The coefficient map for multiplying two generic monic polynomials](multiplication-of-coefficients.md)

## Sources

- Letterio Gatto and Taíse Santiago, [*Schubert Calculus on a Grassmann Algebra*](https://doi.org/10.4153/CMB-2009-023-x), *Canadian Mathematical Bulletin* 52 (2009), 200–212, §3.1 (p. 204) and Remark 3.6 (p. 206), for the ordinary universal monic factorization in their graded setting. The remark is not a source for the coprime localization or its étaleness.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, construction by base change from the universal coefficient map. The pinned construction permits either factor slot to be zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalFactorizationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L390 "Polynomial.UniversalFactorizationRing").
