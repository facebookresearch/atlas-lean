# Algebra maps classify monic polynomials with a prescribed degree slot

For a commutative ring $A$ with identity, write $M_d(A)$ for the polynomials whose coefficient at $X^d$ is $1$ and whose higher coefficients are zero. Let $S$ be a commutative $R$-algebra, where $R$ is a commutative ring with identity. For each $d\ge0$, substitution in the coefficient variables gives a bijection

$$\operatorname{Hom}_{R\text{-alg}}(R[a_0,\ldots,a_{d-1}],S)\ \simeq\ M_d(S).$$

The homomorphism $\phi$ gives $X^d+\sum_{i<d}\phi(a_i)X^i$; the polynomial gives back its lower coefficients as the images of the variables. For a nonzero ring $S$, the slot condition is exactly monicity and degree $d$. For the zero ring there is still one polynomial in each slot.

## Related results

- [A monic polynomial with independent coefficients](universal-monic-polynomial.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), description by the coefficients of monic polynomials in the universal example and over its field fibers. The formal equivalence allows any commutative target algebra, including the zero ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.mapEquivMonic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L89 "MvPolynomial.mapEquivMonic").
