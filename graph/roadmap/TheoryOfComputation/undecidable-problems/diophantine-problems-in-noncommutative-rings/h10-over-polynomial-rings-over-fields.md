# Hilbert's tenth problem over polynomial rings over fields is undecidable

For every field $C$ and indeterminate $t$, no algorithm decides whether a finite system of polynomial equations, with coefficients built from $0$, $1$ and $t$, has a solution in $C[t]$.

Give $C[t]$ the language $\mathcal{L}_t = \{0, 1, t, +, \cdot\}$. A *Diophantine set* is defined by a finite conjunction of polynomial equations in this language, with existentially quantified auxiliary variables. Hilbert's tenth problem asks whether such a conjunction has a solution in $C[t]$.

**Theorem (Denef, as used by Eggink).** Hilbert's tenth problem over $(C[t], \mathcal{L}_t)$ has a negative answer for every field $C$. In characteristic $0$ the coefficients built from the language lie in $\mathbb{Z}[t]$, and in characteristic $p$ they lie in $\mathbb{F}_p[t]$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:[10.1016/j.apal.2026.103745](https://doi.org/10.1016/j.apal.2026.103745); read as arXiv:2410.03485v1 ([arXiv](https://arxiv.org/abs/2410.03485v1)): Definition 5.0.1 for Diophantine sets, the notation $\mathcal{L}_t$ in Section 4, and the proof of Theorem 7.1.2, which invokes Denef's characteristic-zero and positive-characteristic results for $C[t]$.
- J. Denef, "The Diophantine problem for polynomial rings and fields of rational functions", *Transactions of the American Mathematical Society* 242:391–399, 1978, doi:[10.1090/S0002-9947-1978-0491583-7](https://doi.org/10.1090/S0002-9947-1978-0491583-7), for characteristic $0$ as cited by Eggink.
- J. Denef, "The Diophantine problem for polynomial rings of positive characteristic", in *Logic Colloquium '78*, Studies in Logic and the Foundations of Mathematics 97, North-Holland, 1979, pp. 131–145, doi:[10.1016/S0049-237X(08)71623-9](https://doi.org/10.1016/S0049-237X(08)71623-9), for positive characteristic as cited by Eggink.
