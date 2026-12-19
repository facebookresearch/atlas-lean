# Coefficient signs in a quotient of power series

Let $f(x)=\sum_{n\ge0}a_nx^n$ and $g(x)=\sum_{n\ge0}b_nx^n$ be real power series converging near zero. Suppose $b_n>0$ for every $n\ge0$ and $b_n^2\le b_{n-1}b_{n+1}$ for every $n\ge1$. Write the quotient near zero as

$$\frac{f(x)}{g(x)}=\sum_{n\ge0}q_nx^n.$$

- If $(a_n/b_n)_{n\ge0}$ is nondecreasing, then $q_n\ge0$ for every $n\ge1$.
- If $(a_n/b_n)_{n\ge0}$ is nonincreasing, then $q_n\le0$ for every $n\ge1$.

## Depends on

- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md), for convergence of the real series near zero.
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md), for the hypothesis on the denominator.
- [Successor criterion for monotone sequences](../../../Order/ordered-sets/monotone-sequences/monotone-nat-iff-le-succ.md)
- [Successor criterion for antitone sequences](../../../Order/ordered-sets/monotone-sequences/antitone-nat-iff-succ-le.md)

## Proof depends on

- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), for the signs of the positive-degree coefficients of the reciprocal denominator.
- [Reciprocal-weighted formula for quotient coefficients](reciprocal-weighted-formula-for-quotient-coefficients.md)

## Expansion


Use the reciprocal-weighted formula to isolate the differences $a_k/b_k-a_n/b_n$ for $k<n$. To obtain both implications of Theorem 4.4 (p. 14), combine the sign of each difference with $b_k>0$ and Kaluza’s nonpositivity bound for the reciprocal coefficient of degree $n-k$, then sum the resulting inequalities.

## Related results

- [Reciprocal signs of a Gauss hypergeometric series](https://github.com/facebookresearch/atlas-lean/blob/db715dfd7aeb7b18300868ab8a961eb72c93d2f0/graph/roadmap/RingTheory/formal-power-series/kaluza-s-theorem-on-reciprocal-power-series/reciprocal-signs-of-gauss-hypergeometric-series.md), for parameter conditions on a reciprocal rather than on a quotient with arbitrary numerator.
- [Reciprocal signs for positive combinations and Hadamard products](https://github.com/facebookresearch/atlas-lean/blob/f59591fedf2475bbd3670ebc0a6e6f01462ab9cd/graph/roadmap/RingTheory/formal-power-series/kaluza-s-theorem-on-reciprocal-power-series/positive-combinations-and-hadamard-products.md), for operations preserving reciprocal signs.

## Sources

- Jurkat’s criterion, as recalled by Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, Theorem 4.4, p. 14.
