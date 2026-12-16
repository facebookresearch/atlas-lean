# Multivariate maximum domain of attraction and exponent measure

A random vector with unit Fréchet (or standard Pareto) margins lies in the multivariate maximum domain of attraction of a max-stable distribution $G$ if and only if it is multivariate regularly varying with index $1$, in which case $G(x) = \exp(-\Lambda([0, \infty)^d \setminus [0, x]))$.

Let $d \ge 2$ and let $X^{(1)}, X^{(2)}, \dots$ be i.i.d. random vectors in $(0, \infty)^d$ whose marginal distribution functions $F_1, \dots, F_d$ satisfy $1 - F_j(t) \sim t^{-1}$ as $t \to \infty$ (standard Pareto or unit Fréchet margins, obtained from arbitrary continuous margins via the probability integral transform $1 / (1 - F_j(X_j))$). Let $M_n = (\max_{1 \le i \le n} X^{(i)}_1, \dots, \max_{1 \le i \le n} X^{(i)}_d)$ denote the componentwise sample maximum.

Then the following statements are equivalent:

1. There exists a non-degenerate distribution function $G$ on $[0, \infty)^d$ such that $n^{-1} M_n \xrightarrow{d} G$ as $n \to \infty$.
2. $X^{(1)}$ is multivariate regularly varying on $[0, \infty]^d \setminus \{0\}$ with index $\alpha = 1$, scaling $b(t) = t$, and $(-1)$-homogeneous exponent measure $\Lambda$ having unit marginal tails $\Lambda(\{y : y_j > 1\}) = 1$ for every $j \in \{1, \dots, d\}$.

Under these equivalent conditions, the limiting max-stable distribution function $G$ is given for every $x \in (0, \infty)^d$ by

$$
G(x) = \exp\!\bigl(-\Lambda([0, \infty)^d \setminus [0, x])\bigr) = \exp\!\left(-\int_{\Delta_{d-1}} \max_{1 \le j \le d} \frac{w_j}{x_j}\, d\tilde{H}(w)\right),
$$

where $\Delta_{d-1} = \{w \in [0, \infty)^d : \sum_{j=1}^d w_j = 1\}$ is the unit simplex and $\tilde{H}$ is the finite spectral measure on $\Delta_{d-1}$ satisfying the marginal moment constraints $\int_{\Delta_{d-1}} w_j\, d\tilde{H}(w) = 1$ for every $j \in \{1, \dots, d\}$.

## Depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)
- [Maximum domain of attraction](../../distributions/distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Three types of normalized maxima](../../distributions/distribution-functions/extreme-value-distributions/gev-types.md)

## Proof depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)
- [Maximum domain of attraction](../../distributions/distribution-functions/extreme-value-distributions/maxima-attraction.md)

## Sources

- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer (2006), [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3), Chapter 6, Theorem 6.1.5 and Corollary 6.1.14.
- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 6, Section 6.5.
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 2.2, Eq. (4).
