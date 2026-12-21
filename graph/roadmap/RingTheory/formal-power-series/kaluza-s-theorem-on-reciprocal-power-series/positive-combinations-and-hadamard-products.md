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
- [Hadamard product of power series](../../../Analysis/complex-analysis/geometric-function-theory/univalent-functions/classical-problems-on-univalent-functions/hadamard-product.md), for multiplication of coefficients of the same degree.

## Proof depends on

- [Log-convexity of the coefficients](sq-coeff-succ-le.md), for the adjacent-coefficient inequalities used on the transformed sequences.
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), in two real coordinates, for the log-convexity inequality for a positive sum.
- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), applied to each transformed series.

## Expansion

Supply preservation of strict coefficient positivity and of log-convexity under the four operations in Theorem 2.11(1)–(4).

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16, Theorem 2.11, parts (1)–(4), printed p. 9.
