# Quantitative noise sensitivity of critical percolation crossings

Crossing events of critical planar percolation stay noise sensitive when the noise level decays like a small power of the box size.

For a finite set of bits, a set $A$ of configurations and $\varepsilon > 0$, let $N(A, \varepsilon) = \operatorname{var} \mathbb{P}[Y \in A \mid X]$, where $X$ is a uniform random configuration and, given $X$, $Y$ is obtained by flipping each bit of $X$ independently with probability $\varepsilon$.

1. Let $A_m$ be the event of an open left-to-right crossing of an $(m + 1) \times m$ box in critical bond percolation on $\mathbb{Z}^2$. There exists $\gamma > 0$ such that $\lim_{m \to \infty} N(A_m, m^{-\gamma}) = 0$.
2. For critical site percolation on the triangular lattice, let $A'_m$ be the event of a left-right crossing of a domain approximating a square of side length $m$. Then $\lim_{m \to \infty} N(A'_m, m^{-\gamma}) = 0$ for all $\gamma < 1/8$.

## Depends on

- [Fixed-noise sensitivity of critical planar percolation crossings](fixed-noise-sensitivity-of-planar-crossings.md)

## Proof depends on

- [Bxp triangular of square](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Fixed-noise sensitivity of critical planar percolation crossings](fixed-noise-sensitivity-of-planar-crossings.md)

## Sources

- O. Schramm and J. E. Steif, *Quantitative noise sensitivity and exceptional times for percolation*, Ann. of Math. (2) 171 (2010), 619–672, arXiv:math/0504586, Theorems 1.6 and 1.7 and the definition of $N(A, \epsilon)$ before Definition 1.4, [Annals](https://doi.org/10.4007/annals.2010.171.619).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter VIII.
