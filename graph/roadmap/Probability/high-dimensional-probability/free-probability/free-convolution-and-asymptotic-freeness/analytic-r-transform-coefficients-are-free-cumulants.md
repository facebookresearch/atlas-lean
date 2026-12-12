# The analytic $R$-transform is the generating function of the free cumulants

The Taylor coefficients of the analytic $R$-transform of a compactly supported probability measure are its free cumulants.

Let $\mu$ be a compactly supported Borel probability measure on $\mathbb{R}$ with moments $m_n = \int x^n\, d\mu(x)$, so that $G_\mu(z) = \sum_{n=0}^\infty m_n z^{-n-1}$ for $|z|$ large. Then its analytic $R$-transform is holomorphic near $0$, with

$$
R_\mu(w) = \sum_{n=1}^{\infty} \kappa_n(\mu)\, w^{n-1},
$$

where $\kappa_n(\mu)$ are the free cumulants of the moment sequence $(m_n)$.

## Depends on

- [Free cumulants of a moment sequence](../free-cumulant.md)
- [The R-transform](../r-transform.md)
- [Voiculescu's analytic $R$-transform](analytic-r-transform.md)

## Proof depends on

- [Free cumulants of a moment sequence](../free-cumulant.md)
- [The R-transform](../r-transform.md)
- [Voiculescu's analytic $R$-transform](analytic-r-transform.md)

## Sources

- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511735127), Lecture 12, Theorem 12.7.
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 3, Section 3.1, Theorem 3.1.12.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 5, Section 5.3, Lemma 5.3.24.
