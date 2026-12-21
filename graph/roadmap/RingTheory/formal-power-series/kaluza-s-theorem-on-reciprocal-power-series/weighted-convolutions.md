# Reciprocal signs for two weighted convolutions

Let $\sum_{n\ge0}a_nx^n$ and $\sum_{n\ge0}b_nx^n$ be real power series with positive radii of convergence. Suppose all their coefficients, including $a_0$ and $b_0$, are strictly positive. Require both $a_n^2\le a_{n-1}a_{n+1}$ and $b_n^2\le b_{n-1}b_{n+1}$ at every $n\ge1$.

Form the binomial convolution $U(x)=\sum_{n\ge0}u_nx^n$ by setting

$$u_n=\sum_{k=0}^{n}\binom{n}{k}a_kb_{n-k}.$$

For the second convolution, take real numbers $\alpha,\beta>0$ with $\alpha+\beta=1$. Let $V(x)=\sum_{n\ge0}v_nx^n$, where

$$v_n=\sum_{k=0}^{n}\frac{(\alpha)_k(\beta)_{n-k}}{k!\,(n-k)!}\,a_kb_{n-k}.$$

Here $(t)_0=1$ and $(t)_j=t(t+1)\cdots(t+j-1)$ for $j\ge1$. The second weight is the displayed rising-factorial ratio; it has no additional binomial factor.

Both $U$ and $V$ have the Kaluza sign property: each reciprocal has a strictly positive constant coefficient and a nonpositive coefficient in every positive degree.

## Depends on

- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md), for convergence of the real series at each point of an interval about zero.
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md), for positivity and the inequalities between three consecutive coefficients.
- [Binomial (Hurwitz) product of power series](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/binomial-product.md), for the coefficients defining $U$.
- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), for the rising-factorial convention used in $V$.

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md), for the binomial weights in the first convolution.
- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), after the coefficient transformations are shown to preserve log-convexity.

## Expansion

Supply the log-convexity results for the binomial convolution and the rising-factorial convolution used in the proof of Theorem 2.11(5)–(6), retaining the normalization on the latter weights.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16, Theorem 2.11, parts (5)–(6), printed p. 9.
