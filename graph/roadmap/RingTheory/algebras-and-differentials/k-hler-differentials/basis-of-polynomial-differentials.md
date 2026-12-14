# The variable differentials form a basis of a polynomial algebra’s differentials

Let $R$ be a commutative ring with identity, let $I$ be any index set, and put $P=R[X_i\mid i\in I]$. The relative differential module $\Omega_{P/R}$ has a $P$-basis indexed by $I$: its vector at $i$ is $dX_i$, where $d:P\to\Omega_{P/R}$ is the universal $R$-derivation. Thus coordinates in this basis have finite support even when $I$ is infinite. The empty index set is allowed.

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.14 (Tag 00RX)](https://stacks.math.columbia.edu/tag/00RX), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for finitely many variables; the arbitrary index set is not part of that statement.
- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Proposition 2.8, p. 324, likewise for a finite set of variables.
- Pinned Mathlib: [KaehlerDifferential.mvPolynomialBasis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Polynomial.lean#L63 "KaehlerDifferential.mvPolynomialBasis").
