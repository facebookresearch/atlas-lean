# Stieltjes transforms and weak convergence

Weak convergence of probability measures on $\mathbb{R}$ is detected by pointwise convergence of their Stieltjes transforms.

Let $\mu_n$ be probability measures on $\mathbb{R}$ with Stieltjes transforms $S_{\mu_n}$.

1. If $\mu_n$ converges weakly to a probability measure $\mu$, then $S_{\mu_n}(z)$ converges to $S_\mu(z)$ for each $z \in \mathbb{C} \setminus \mathbb{R}$.
2. If $S_{\mu_n}(z)$ converges for each $z \in \mathbb{C} \setminus \mathbb{R}$ to a limit $S(z)$, then $S(z)$ is the Stieltjes transform of a sub-probability measure $\mu$, and $\mu_n$ converges vaguely to $\mu$.
3. If the probability measures $\mu_n$ are random and, for each $z \in \mathbb{C} \setminus \mathbb{R}$, $S_{\mu_n}(z)$ converges in probability to a deterministic limit $S(z)$ that is the Stieltjes transform of a probability measure $\mu$, then $\mu_n$ converges weakly in probability to $\mu$.

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.4, Theorem 2.4.4.
- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Appendix B, Theorem B.9.
