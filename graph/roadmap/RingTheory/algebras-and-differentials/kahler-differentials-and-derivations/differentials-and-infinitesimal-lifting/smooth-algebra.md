# Smooth algebra

Let $R$ be a commutative ring and $A$ a commutative $R$-algebra. Then $A$ is *smooth* over $R$ if
it is formally smooth ([`Algebra.FormallySmooth`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L68 "Algebra.FormallySmooth")) and of finite presentation over $R$.

## Remarks

- The cited source defines a smooth ring map as one of finite presentation whose naive cotangent complex is
  quasi-isomorphic to a finite projective module in degree $0$, and proves that this is equivalent to being formally
  smooth and of finite presentation (Stacks Proposition 10.138.13).
- For a polynomial algebra $R[x_i : i \in \sigma]$ the module $\Omega$ is free on the $d x_i$
  ([`KaehlerDifferential.mvPolynomialBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Polynomial.lean#L63 "KaehlerDifferential.mvPolynomialBasis")); Stacks Lemma 10.131.14 states this for finitely many variables.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137 (Smooth ring maps), Definition 10.137.1, <https://stacks.math.columbia.edu/tag/00T1>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.138 (Formally smooth maps), Proposition 10.138.13,
  <https://stacks.math.columbia.edu/tag/00TN>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.131 (Differentials), Lemma 10.131.14, <https://stacks.math.columbia.edu/tag/00RM>.
