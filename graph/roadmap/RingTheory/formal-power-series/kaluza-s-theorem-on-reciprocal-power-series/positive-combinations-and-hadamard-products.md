# Reciprocal signs for positive combinations and Hadamard products

Let $f(x)=\sum_{n\ge0}a_nx^n$ and $g(x)=\sum_{n\ge0}b_nx^n$ be real power series, each with positive radius of convergence. Assume $a_n,b_n>0$ for every $n\ge0$. Assume also that both coefficient sequences are log-convex: for every $n\ge1$,

$$a_n^2\le a_{n-1}a_{n+1},\qquad b_n^2\le b_{n-1}b_{n+1}.$$

Each of the following choices of $h$ has the Kaluza sign property:

1. $h=\lambda f$ with $\lambda>0$;
2. $h=f+g$;
3. $h=\lambda f+\mu g$ with $\lambda,\mu>0$;
4. $h(x)=\sum_{n\ge0}a_nb_nx^n$, the **Hadamard product**.

That is, writing $1/h(x)=\sum_{n\ge0}c_nx^n$, one has $c_0>0$ and $c_n\le0$ for every $n\ge1$. In (4) only coefficients of the same degree are multiplied; the claim is not about the ordinary product $fg$.

## Depends on

- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md), for convergence of the real series at each point of an interval about zero.
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md), for positivity and the inequalities between three consecutive coefficients.
- [Hadamard product of power series](../../../Analysis/complex-analysis/geometric-function-theory/univalent-functions/classical-problems-on-univalent-functions/hadamard-product.md), for the convention of pairing coefficients of equal degree.

## Proof depends on

- [Positive scaling of a log-convex sequence](positive-scaling-of-a-log-convex-sequence.md), for the scaled coefficients in (1) and (3).
- [Sums of positive log-convex sequences](sums-of-positive-log-convex-sequences.md), for the coefficient sums in (2) and (3).
- [Pointwise products of positive log-convex sequences](pointwise-products-of-positive-log-convex-sequences.md), for the coefficient products in (4).
- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), for the signs of the reciprocal coefficients.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*][bariczVestiVuorinen2011], *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, Theorem 2.11(1)–(4), p. 9; Theorem 1.3 and the sign convention immediately following it, p. 2.

[bariczVestiVuorinen2011]: https://journals.umcs.pl/a/article/download/3944/2853
