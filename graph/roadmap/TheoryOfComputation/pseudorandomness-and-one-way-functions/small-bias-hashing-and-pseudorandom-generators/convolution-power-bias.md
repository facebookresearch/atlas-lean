# Amplifying small bias by convolution

Suppose a nonnegative density $\phi$ on the
Boolean cube has uniform mean one and all its nonconstant Fourier coefficients have absolute
value at most $\varepsilon$. The convolution of $d+1$ copies of $\phi$ is again a
nonnegative density of mean one and has bias at most $\varepsilon^{d+1}$. No sign condition on
$\varepsilon$ is needed: a nonconstant coefficient forces $\varepsilon \ge 0$, and on the cube of
dimension $0$ there are none, so the bias bound is vacuous there.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 6.4, p. 164, asks for the bias-power estimate for each positive convolution power; §1.5, pp. 29–30, defines density and convolution. Mean-one normalization, nonnegativity and the bias estimate for the stated iteration are proved here.
