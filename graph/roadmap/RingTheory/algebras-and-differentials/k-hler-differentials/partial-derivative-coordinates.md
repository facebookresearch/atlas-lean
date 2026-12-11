# Partial derivatives are the coordinates of a polynomial differential

Let $R$ be a commutative ring with identity and $P=R[X_i\mid i\in I]$, with no finiteness assumption on $I$. For $f\in P$ and $j\in I$, the coefficient of $dX_j$ in $df\in\Omega_{P/R}$, with respect to the basis $(dX_i)_{i\in I}$, is the formal partial derivative $\partial f/\partial X_j$. Here $d$ denotes the universal $R$-derivation of $P$.

## Sources

- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Example 2.7 and proof, p. 323, for finitely many variables over the complex numbers, and Proposition 2.8, p. 324, for the finite-variable basis over a commutative ring. The arbitrary-index identity is not stated there.
- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.14 (Tag 00RX)](https://stacks.math.columbia.edu/tag/00RX), revision 58aa52616ac4dd2abbe09658e4f090f126371076, proof using the partial derivations in finitely many variables.
- Pinned Mathlib: [KaehlerDifferential.mvPolynomialBasis_repr_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Polynomial.lean#L83 "KaehlerDifferential.mvPolynomialBasis_repr_apply").
