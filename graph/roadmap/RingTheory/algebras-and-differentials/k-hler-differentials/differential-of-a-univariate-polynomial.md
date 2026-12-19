# The differential of a polynomial in one variable

For a commutative ring $R$ with identity, write $d:R[X]\to\Omega_{R[X]/R}$ for the universal $R$-derivation. For each $f\in R[X]$ one has

$$
df=f'(X)\,dX,
$$

where $f'$ is the formal derivative and the multiplication on the right is scalar multiplication by a polynomial.

## Sources

- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Example 2.7 and proof, p. 323, for the coordinate formula over the complex numbers; Proposition 2.8, p. 324, for the differential basis over a commutative ring; and Example 2.11, pp. 325–326, for the formal differentiation of relation generators in a quotient presentation (calculation on p. 326).
- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.14 (Tag 00RX)](https://stacks.math.columbia.edu/tag/00RX), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for the differential basis in finitely many variables, in particular the basis element $dX$ in one variable; the lemma does not state the displayed formula.
- Pinned Mathlib: [KaehlerDifferential.polynomial_D_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Polynomial.lean#L110 "KaehlerDifferential.polynomial_D_apply").
