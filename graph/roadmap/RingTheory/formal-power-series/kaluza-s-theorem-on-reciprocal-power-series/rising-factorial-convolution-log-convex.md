# Log-convexity of the rising-factorial convolution

Let $\sum_{n\ge0}a_nx^n$ and $\sum_{n\ge0}b_nx^n$ be real power series with positive radii of convergence. Suppose $a_n,b_n>0$ for every $n\ge0$ and both coefficient sequences are log-convex:

$$a_n^2\le a_{n-1}a_{n+1},\qquad b_n^2\le b_{n-1}b_{n+1}\qquad(n\ge1).$$

Let $\alpha,\beta$ be positive real numbers with $\alpha+\beta=1$. Write $(t)_0=1$ and $(t)_j=t(t+1)\cdots(t+j-1)$ for $j\ge1$. Define

$$v_n=\sum_{k=0}^{n}\frac{(\alpha)_k(\beta)_{n-k}}{k!\,(n-k)!}\,a_k b_{n-k}\qquad(n\ge0).$$

Then $(v_n)_{n\ge0}$ is log-convex: $v_n^2\le v_{n-1}v_{n+1}$ for every $n\ge1$.

## Depends on

- [The radius from uniform coefficient bounds](../../../Analysis/calculus-in-normed-spaces/analytic-maps/radius-of-convergence-of-multilinear-power-serie/the-radius-from-uniform-coefficient-bounds.md), for the two real power series.
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md)
- [The rising factorial as a polynomial over a semiring](../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/rising-factorial-polynomial.md), evaluated at $\alpha$ and $\beta$.

## Proof depends on

- [Coefficients of a positive log-convex series are positive](coeff-pos.md)
- [Log-convexity of the coefficients](sq-coeff-succ-le.md)
- [Cauchy–Schwarz for finite sums](../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://journals.umcs.pl/a/article/download/3944/2853), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16, Theorem 2.11(6) and its proof, p. 9; see (1.4), p. 2, for log-convexity and the opening of §2, p. 4, for the rising factorial. The authors credit Davenport and Pólya for the log-convexity of $(v_n)_{n\ge0}$.
