# Multivariate regular variation and exponent measure

A random vector $X$ in $\mathbb{R}^d$ is multivariate regularly varying with index $\alpha > 0$ when its normalized tail probabilities converge vaguely on $[-\infty, \infty]^d \setminus \{0\}$ to a non-null Radon measure $\nu$ that is homogeneous of order $-\alpha$.

Let $d \ge 1$, fix a norm $\|\cdot\|$ on $\mathbb{R}^d$, and let $\mathbb{E} = [-\infty, \infty]^d \setminus \{0\}$ be the extended Euclidean space (compactified at $\pm\infty$ in each coordinate) with the origin removed (or $\mathbb{E}_+ = [0, \infty]^d \setminus \{0\}$ for nonnegative vectors), where relatively compact sets are those bounded away from $0$. An $\mathbb{R}^d$-valued random vector $X$ is **multivariate regularly varying** with tail index $\alpha > 0$ (written $X \in \mathrm{MRV}(\alpha, b, \nu)$) if there exist a nondecreasing function $b : (0, \infty) \to (0, \infty)$ with $b(t) \to \infty$ and a non-null Radon measure $\nu$ on $\mathbb{E}$ charging no points with infinite coordinates ($\nu(\mathbb{E} \setminus \mathbb{R}^d) = 0$) such that, as $t \to \infty$,

$$
t\, \mathbb{P}\bigl(b(t)^{-1} X \in \cdot\bigr) \xrightarrow{v} \nu(\cdot) \qquad \text{in } M_+(\mathbb{E}),
$$

meaning that $t\, \mathbb{P}(b(t)^{-1} X \in A) \to \nu(A)$ for every Borel set $A \subseteq \mathbb{E}$ bounded away from $0$ with $\nu(\partial A) = 0$.

Under this convergence, $b$ is regularly varying of index $1/\alpha$, the radial norm $\|X\|$ has regularly varying right tail of index $-\alpha$, and the limiting **exponent measure** $\nu$ satisfies the scaling homogeneity property

$$
\nu(c A) = c^{-\alpha}\, \nu(A) \qquad \text{for all } c > 0 \text{ and every Borel } A \subseteq \mathbb{E} \text{ bounded away from } 0.
$$

Choosing $b(t)$ as the generalized inverse quantile satisfying $\mathbb{P}(\|X\| > b(t)) \sim t^{-1}$ normalizes $\nu(\{x \in \mathbb{R}^d : \|x\| > 1\}) = 1$.

## Depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Right tail of a measure](../regular-variation/right-tail.md)

## Proof depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Right tail of a measure](../regular-variation/right-tail.md)

## Sources

- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 6, Section 6.1.4 (pp. 173–179).
- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer (2006), [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3), Chapter 6, Section 6.1.
