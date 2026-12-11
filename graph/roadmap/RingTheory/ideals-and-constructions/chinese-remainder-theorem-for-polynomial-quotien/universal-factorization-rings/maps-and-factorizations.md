# Maps from the universal ring classify ordered factorizations

For a commutative ring $A$ with identity, write $M_d(A)$ for the polynomials whose coefficient at $X^d$ is $1$ and whose higher coefficients are zero. Let $R$ be a commutative ring with identity, $S$ a commutative $R$-algebra, $n=m+k$ with $m,k\ge0$, and $p\in M_n(R)$. Let $U$ be its universal factorization ring with factor slots $m,k$. Then

$$\operatorname{Hom}_{R\text{-alg}}(U,S)\ \simeq\ \{(g,h)\in M_m(S)\times M_k(S):gh=p_S\}.$$

Here $p_S$ is obtained by mapping the coefficients of $p$. A homomorphism sends both universal factors to the indicated pair, in order; every such pair determines exactly one homomorphism. No coprimality is required.

## Related results

- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md)
- [The two universal factors multiply to the base-changed polynomial](product-of-universal-factors.md)
- [Base change of $K[X]/(f)$ along a factorization of $f$ over $K'$](../tensor-product-alg-equiv-pi.md)

## Sources

- Letterio Gatto and Taíse Santiago, [*Schubert Calculus on a Grassmann Algebra*](https://doi.org/10.4153/CMB-2009-023-x), *Canadian Mathematical Bulletin* 52 (2009), 200–212, §3.1 (p. 204) and Remark 3.6 (p. 206), for the ordinary universal monic factorization in their graded setting. The remark is not a source for the coprime localization or its étaleness.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), description of maps in the field fibers; The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH) uses the specialized factors. The pinned bijection is for every commutative target algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalFactorizationRing.homEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L445 "Polynomial.UniversalFactorizationRing.homEquiv").
