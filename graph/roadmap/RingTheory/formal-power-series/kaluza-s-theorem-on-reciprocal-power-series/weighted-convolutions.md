# Reciprocal signs for two weighted convolutions

Let $\sum_{n\ge0}a_nx^n$ and $\sum_{n\ge0}b_nx^n$ be real power series with positive radii of convergence. Suppose all their coefficients, including $a_0$ and $b_0$, are strictly positive. Require both $a_n^2\le a_{n-1}a_{n+1}$ and $b_n^2\le b_{n-1}b_{n+1}$ at every $n\ge1$.

Form the binomial convolution $U(x)=\sum_{n\ge0}u_nx^n$ by setting

$$u_n=\sum_{k=0}^{n}\binom{n}{k}a_kb_{n-k}.$$

For the second convolution, take real numbers $\alpha,\beta>0$ with $\alpha+\beta=1$. Let $V(x)=\sum_{n\ge0}v_nx^n$, where

$$v_n=\sum_{k=0}^{n}\frac{(\alpha)_k(\beta)_{n-k}}{k!\,(n-k)!}\,a_kb_{n-k}.$$

Here $(t)_0=1$ and $(t)_j=t(t+1)\cdots(t+j-1)$ for $j\ge1$. The second weight is the displayed rising-factorial ratio; it has no additional binomial factor.

Both $U$ and $V$ have positive radii of convergence and the Kaluza sign property. More precisely, write their reciprocals near zero as

$$\frac{1}{U(x)}=\sum_{n\ge0}p_nx^n,\qquad \frac{1}{V(x)}=\sum_{n\ge0}q_nx^n.$$

Then

$$p_0=q_0=\frac{1}{a_0b_0}>0,\qquad p_n\le0,\quad q_n\le0\qquad(n\ge1).$$

## Depends on

- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md), for convergence of the real series at each point of an interval about zero.
- [The radius from uniform coefficient bounds](../../../Analysis/calculus-in-normed-spaces/analytic-maps/radius-of-convergence-of-multilinear-power-serie/the-radius-from-uniform-coefficient-bounds.md)
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md), for positivity and the inequalities between three consecutive coefficients.
- [Binomial (Hurwitz) product of power series](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/binomial-product.md), for the coefficients defining $U$.
- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), for the rising-factorial convention used in $V$.

## Proof depends on

- [Log-convexity of the binomial convolution](binomial-convolution-log-convex.md)
- [Log-convexity of the rising-factorial convolution](rising-factorial-convolution-log-convex.md)
- [Coefficients of a positive log-convex series are positive](coeff-pos.md), for the factors in both sums.
- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md), for the weights in $u_n$.
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md), for $u_0$.
- [Binomial theorem divided by a factorial](../../../Combinatorics/stirling-bell-eulerian/generalized-stirling-numbers/stirling-matrices/add-pow-div-factorial.md), for the sum of the binomial weights.
- [Binomial theorem for rising factorials](../../../Algebra/orthogonal-polynomials/asc-pochhammer-eval-add.md), for the sum of the weights in $v_n$.
- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md), for bounds on $u_n$ and $v_n$.
- [Norm of a term of a scalar power series](../../../Analysis/sequences-and-series/power-series/norm-of-scalar-series-term.md), for the radius bounds.
- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), for the constant terms and the signs and bounds in positive degrees.
- [The convolution sum gives the product of two sums](../../../Analysis/sequences-and-series/convergence/convergence-tests/cauchy-product-of-absolutely-summable-series/the-convolution-sum-gives-the-product-of-two-sum.md), for the reciprocal identities near zero.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16, Theorem 2.11, parts (5)–(6), printed p. 9.
- In the same [published paper](https://journals.umcs.pl/a/article/download/3944/2853), see the opening of §1, p. 1, for the convergence convention; Theorem 1.3 and (1.4), p. 2, for the reciprocal coefficients and log-convexity; and the opening of §2, p. 4, for the rising factorial.
