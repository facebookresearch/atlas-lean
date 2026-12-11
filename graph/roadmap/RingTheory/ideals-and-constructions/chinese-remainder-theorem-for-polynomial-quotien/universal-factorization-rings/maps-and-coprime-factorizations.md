# Maps from the localized ring classify coprime factor pairs

For a commutative ring $A$ with identity, write $M_d(A)$ for the polynomials whose coefficient at $X^d$ is $1$ and whose higher coefficients are zero. For a commutative ring $R$ with identity, let $p\in M_n(R)$, $n=m+k$ with $m,k\ge0$, and write $V$ for the universal coprime factorization ring. For every commutative $R$-algebra $S$, mapping the two universal factors along an $R$-algebra map gives a bijection from $\operatorname{Hom}_{R\text{-alg}}(V,S)$ to the ordered pairs $(g,h)\in M_m(S)\times M_k(S)$ satisfying

$$gh=p_S,\qquad S[X]g+S[X]h=S[X].$$

Thus the inverse takes a factorization with a Bézout identity to its unique classifying map; the choice of Bézout coefficients is not part of the pair.

## Related results

- [Maps from the universal ring classify ordered factorizations](maps-and-factorizations.md)
- [Localizing the universal factorization ring for coprime factors](coprime-factorization-ring.md)
- [The localized universal factors generate the unit ideal](coprime-universal-factors.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), coprime locus and localization, and The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, for specializing to a given coprime factorization. The pinned correspondence allows any commutative target algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalCoprimeFactorizationRing.homEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L584 "Polynomial.UniversalCoprimeFactorizationRing.homEquiv").
