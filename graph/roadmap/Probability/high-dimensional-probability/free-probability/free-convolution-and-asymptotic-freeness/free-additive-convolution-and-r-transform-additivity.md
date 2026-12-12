# Free additive convolution and additivity of the analytic $R$-transform

For any two compactly supported probability measures $\mu, \nu$ on $\mathbb{R}$, there is a unique compactly supported probability measure $\mu \boxplus \nu$ (the law of $a + b$ for free self-adjoint $a \sim \mu, b \sim \nu$) satisfying $R_{\mu \boxplus \nu} = R_\mu + R_\nu$.

Let $\mu$ and $\nu$ be compactly supported Borel probability measures on $\mathbb{R}$. There exists a $C^*$-probability space $(A, \varphi)$ carrying freely independent self-adjoint elements $a, b \in A$ with spectral distributions $\mu_a = \mu$ and $\mu_b = \nu$. The spectral distribution $\mu_{a + b}$, called the **free additive convolution** $\mu \boxplus \nu$, depends only on $\mu$ and $\nu$, is compactly supported, with support in the Minkowski sum of the convex hulls of $\operatorname{supp}\mu$ and $\operatorname{supp}\nu$, and is uniquely characterized on a neighborhood of $0$ by Voiculescu's linearization identity

$$
R_{\mu \boxplus \nu}(w) = R_\mu(w) + R_\nu(w).
$$

Equivalently, $\kappa_n(\mu \boxplus \nu) = \kappa_n(\mu) + \kappa_n(\nu)$ for every $n \ge 1$.

## Depends on

- [Free independence](../is-freely-independent.md)
- [Free cumulants are additive for free variables](../free-cumulant-add-of-are-free.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)
- [Voiculescu's analytic $R$-transform](analytic-r-transform.md)
- [The analytic $R$-transform is the generating function of the free cumulants](analytic-r-transform-coefficients-are-free-cumulants.md)

## Proof depends on

- [Free independence](../is-freely-independent.md)
- [Free cumulants are additive for free variables](../free-cumulant-add-of-are-free.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)
- [Voiculescu's analytic $R$-transform](analytic-r-transform.md)
- [The analytic $R$-transform is the generating function of the free cumulants](analytic-r-transform-coefficients-are-free-cumulants.md)

## Sources

- D. Voiculescu, *Addition of certain non-commuting random variables*, J. Funct. Anal. 66 (1986), 323–346, [DOI](https://doi.org/10.1016/0022-1236(86)90062-5).
- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511735127), Lecture 12, Theorem 12.8 and Definition 12.1.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 5, Section 5.3, Corollary 5.3.23 (as formal power series) and Corollary 5.3.39.
