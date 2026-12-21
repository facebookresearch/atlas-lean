# Convergent moment generating functions converge on a strip

Let $X_n$, $n \ge n_0$, be real random variables whose moment generating functions $G_n(\alpha) = \mathbb E\, e^{\alpha X_n}$ are finite for $|\alpha| < \alpha_1$, and let $0 < \alpha_2 < \alpha_1$. Suppose there is a finite-valued function $G$ on $[-\alpha_2, \alpha_2]$ with $G_n(\alpha) \to G(\alpha)$ for every $|\alpha| \le \alpha_2$. Then there is a function $\varphi^*$, analytic on the strip $-\alpha_2 < \operatorname{Re} s < \alpha_2$, such that the complex moment generating functions $\varphi_n(s) = \mathbb E\, e^{sX_n}$ converge to $\varphi^*(s)$ uniformly on each compact subset of the strip, and $\varphi^*(\alpha) = G(\alpha)$ for $-\alpha_2 < \alpha < \alpha_2$.

## Depends on

- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [The complex moment generating function is analytic on a strip](complex-mgf-analytic-on-a-strip.md)
- [Vitali's convergence theorem](../../../Analysis/complex-analysis/cauchy-theory/normal-families/vitali.md)

## Proof outline

For $s = \alpha + it$ in the strip $-\alpha_1 < \operatorname{Re} s < \alpha_1$, $|\varphi_n(s)| \le G_n(\alpha)$. Each $G_n$ has $G_n'' \ge 0$ on $|\alpha| < \alpha_1$, so on $|\alpha| \le \alpha_2$ it is largest at an endpoint, and $G_n(\pm\alpha_2)$ converge, so the $|\varphi_n|$ are uniformly bounded on the closed strip $|\operatorname{Re} s| \le \alpha_2$. They converge on the real segment $(-\alpha_2, \alpha_2)$, and Vitali's theorem gives the analytic limit.

## Sources

- J. H. Curtiss, "A note on the theory of moment generating functions", *The Annals of Mathematical Statistics* 13(4) (1942), 430–433, [doi:10.1214/aoms/1177731541](https://doi.org/10.1214/aoms/1177731541): the proof of Theorem 3, p. 432, through the application of Vitali's theorem, and "Of course, $\varphi^*(\alpha) = G(\alpha)$, $-\alpha_2 < \alpha < \alpha_2$", p. 433.
