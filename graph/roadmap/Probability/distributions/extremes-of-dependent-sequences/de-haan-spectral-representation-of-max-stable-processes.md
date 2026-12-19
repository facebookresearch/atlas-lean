# De Haan's spectral representation of max-stable processes

Every max-stable process with standard Fréchet margins can be represented as the pointwise maximum of a Poisson cloud of random functions, and every such construction is max-stable.

**Theorem (de Haan).** Let $T$ be a set and $(\eta(t))_{t\in T}$ a process with $P(\eta(t)\le x)=e^{-1/x}$ for $x>0$ and every $t$, which is max-stable: for every $n\ge1$ and independent copies $\eta_1,\dots,\eta_n$, the process $n^{-1}\max_{i\le n}\eta_i$ has the same finite-dimensional distributions as $\eta$. If $T$ is countable (or $T$ is a separable metric space and $\eta$ is continuous in probability), there are a $\sigma$-finite measure space $(S,\mathcal{S},\mu)$ and measurable $f_t:S\to[0,\infty)$ with $\int_S f_t\,d\mu=1$ for every $t$, such that $\eta$ has the same finite-dimensional distributions as

$$
\tilde\eta(t)=\max_{i\ge1}\zeta_i f_t(U_i),\qquad t\in T,
$$

where $\{(\zeta_i,U_i)\}$ are the points of a Poisson point process on $(0,\infty)\times S$ with intensity $\zeta^{-2}d\zeta\,\mu(du)$. Conversely, every process defined this way from such $(S,\mu,f_t)$ is max-stable with standard Fréchet margins; its finite-dimensional laws are $P(\tilde\eta(t_j)\le x_j,\ j\le m)=\exp\big(-\int_S\max_{j\le m}f_{t_j}(u)/x_j\,\mu(du)\big)$.

## Expansion

The converse direction is a direct Poisson computation: the void probability of the region $\{\zeta\max_jf_{t_j}(u)/x_j>1\}$ gives the stated formula, and its homogeneity in $x$ gives max-stability. The direct direction builds the exponent measure of the finite-dimensional laws, identifies it with the image of a Poisson process via the multivariate spectral measure, and passes to a projective limit over finite subsets of $T$. Pages needed: max-stability as a definition, the Poisson void-probability formula, and the multivariate exponent-measure representation.

## Depends on

- [Multivariate maximum domain of attraction and exponent measure](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/multivariate-extreme-value-domain-of-attraction.md)
- [Poisson point process with σ-finite intensity](../../infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Proof depends on

- [Multivariate maximum domain of attraction and exponent measure](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/multivariate-extreme-value-domain-of-attraction.md)
- [Poisson point process with σ-finite intensity](../../infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Sources

- L. de Haan, A spectral representation for max-stable processes, Annals of Probability 12(4) (1984), 1194-1204, representation theorem, <https://doi.org/10.1214/aop/1176993148>
- L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer (2006), Chapter 9 (Basic Theory in C[0,1]), <https://doi.org/10.1007/0-387-34471-3>
