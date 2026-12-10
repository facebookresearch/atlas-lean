# Multivariate Pareto distribution and threshold stability

A multivariate Pareto distribution is the threshold-exceedance limit law on $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$ obtained by restricting a $(-1)$-homogeneous exponent measure $\Lambda$ to $\mathcal{L}$, generalizing the univariate Pareto law with threshold stability.

Let $d \ge 2$ and set $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$. Let $\Lambda$ be a Radon measure on $[0, \infty)^d \setminus \{0\}$ that is $(-1)$-homogeneous ($\Lambda(t A) = t^{-1}\Lambda(A)$ for all $t > 0$ and Borel $A$ bounded away from $0$) and normalized to unit marginal tails $\Lambda(\{y \in [0, \infty)^d : y_j > 1\}) = 1$ for every $j \in V = \{1, \dots, d\}$. By union and inclusion bounds, $1 \le \Lambda(\mathcal{L}) \le d$, so $0 < \Lambda(\mathcal{L}) < \infty$.

A random vector $Y$ taking values in $\mathcal{L}$ has the **multivariate Pareto distribution** associated with $\Lambda$ if

$$
\mathbb{P}(Y \in A) = \frac{\Lambda(A)}{\Lambda(\mathcal{L})} \qquad \text{for every Borel set } A \subseteq \mathcal{L}.
$$

As a threshold-exceedance limit, if $X$ in $[0, \infty)^d$ has standard Pareto margins and lies in the multivariate domain of attraction of a max-stable law with exponent measure $\Lambda$, then the conditional law of $t^{-1} X$ given $\|X\|_\infty > t$ converges weakly as $t \to \infty$ to the law of $Y$. Every multivariate Pareto vector satisfies **threshold stability**: for every $t \ge 1$ and Borel $A \subseteq \mathcal{L}$,

$$
\mathbb{P}\bigl(t^{-1} Y \in A \mid \|Y\|_\infty > t\bigr) = \mathbb{P}(Y \in A).
$$

For each coordinate $k \in V$, the **single-exceedance vector** $Y^{(k)}$ is defined by conditioning $Y$ on the event $\{Y_k > 1\}$ (which has probability $1 / \Lambda(\mathcal{L}) > 0$); its $k$-th coordinate $Y^{(k)}_k$ follows a standard univariate $\mathrm{Pareto}(1)$ distribution on $(1, \infty)$.

## Depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Generalized Pareto distribution function](../../distributions/distribution-functions/extreme-value-distributions/threshold-gpd.md)
- [Exact threshold stability of a generalized Pareto law](../../distributions/distribution-functions/extreme-value-distributions/threshold-stability.md)

## Proof depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)

## Sources

- H. Rootzén and N. Tajvidi, *Multivariate generalized Pareto distributions*, Bernoulli 12 (2006), 917–930, [DOI:10.3150/bj/1161614952](https://doi.org/10.3150/bj/1161614952), Section 2, Theorem 2.2(i) (standard Pareto scale).
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 2.2.
- S. Engelke and S. Volgushev, *Structure learning for extremal tree models*, Journal of the Royal Statistical Society Series B 84 (2022), 2055–2087, [DOI:10.1111/rssb.12556](https://doi.org/10.1111/rssb.12556), Section 2.3 (text after Eq. 6).
