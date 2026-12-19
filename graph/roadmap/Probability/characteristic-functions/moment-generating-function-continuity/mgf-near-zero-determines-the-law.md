# A moment generating function finite near 0 determines the law

Let $X_1$ and $X_2$ be real random variables with moment generating functions $G_i(\alpha) = \mathbb E\, e^{\alpha X_i}$, and suppose that for some $\alpha_1 > 0$ both are finite for $-\alpha_1 < \alpha < \alpha_1$. If $G_1(\alpha) = G_2(\alpha)$ for all $\alpha$ in an interval of positive length containing $0$, then $X_1$ and $X_2$ have the same distribution function.

## Depends on

- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [The complex moment generating function is analytic on a strip](complex-mgf-analytic-on-a-strip.md)
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Characteristic functions determine finite measures](../characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)

## Proof outline

The complex moment generating functions $\varphi_i(s) = \mathbb E\, e^{sX_i}$ are analytic on the strip $-\alpha_1 < \operatorname{Re} s < \alpha_1$ and agree on a real interval in it, so they agree on the whole strip, in particular on the imaginary axis. There $\varphi_i(it)$ is the characteristic function of $X_i$, so the characteristic functions agree, and so do the laws.

## Sources

- J. H. Curtiss, "A note on the theory of moment generating functions", *The Annals of Mathematical Statistics* 13(4) (1942), 430–433, [doi:10.1214/aoms/1177731541](https://doi.org/10.1214/aoms/1177731541): Theorem 1 and the argument before it, p. 431.
