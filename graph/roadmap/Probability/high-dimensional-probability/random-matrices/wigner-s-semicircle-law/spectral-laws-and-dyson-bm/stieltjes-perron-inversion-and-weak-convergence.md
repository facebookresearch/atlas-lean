# Stieltjes inversion formula

A finite positive measure on $\mathbb{R}$ is recovered from its Stieltjes transform by the Stieltjes inversion formula.

Let $\mu$ be a positive, finite measure on $\mathbb{R}$ with Stieltjes transform $S_\mu(z) = \int (x - z)^{-1}\, \mu(dx)$, $z \in \mathbb{C} \setminus \mathbb{R}$. For any open interval $I$ with neither endpoint an atom of $\mu$,

$$
\mu(I) = \lim_{\varepsilon \to 0} \frac{1}{\pi} \int_I \frac{S_\mu(\lambda + i\varepsilon) - S_\mu(\lambda - i\varepsilon)}{2i}\, d\lambda = \lim_{\varepsilon \to 0} \frac{1}{\pi} \int_I \Im S_\mu(\lambda + i\varepsilon)\, d\lambda.
$$

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.4, Theorem 2.4.3.
- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Appendix B, Theorem B.8.
