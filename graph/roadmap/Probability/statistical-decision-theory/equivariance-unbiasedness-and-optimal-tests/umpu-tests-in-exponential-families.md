# Uniformly most powerful unbiased tests in exponential families

In multiparameter exponential families, hypotheses about one natural parameter admit uniformly most powerful unbiased tests, obtained by conditioning on the sufficient statistics of the nuisance parameters.

**Theorem (UMPU tests in exponential families).** Let $X$ have density with respect to a $\sigma$-finite measure

$$
p_{\theta, \vartheta}(x) = C(\theta, \vartheta) \exp\Bigl( \theta U(x) + \sum_{i=1}^k \vartheta_i T_i(x) \Bigr), \qquad (\theta, \vartheta) \in \Omega,
$$

where $\Omega \subseteq \mathbb{R}^{1+k}$ is convex with nonempty interior. Write $T = (T_1, \dots, T_k)$, fix $0 < \alpha < 1$, and fix $\theta_0$ such that the boundary slice $\Omega_{\theta_0} = \{\vartheta : (\theta_0, \vartheta) \in \Omega\}$ contains a nonempty open subset of $\mathbb{R}^k$ and $\Omega$ contains points with $\theta < \theta_0$ and points with $\theta > \theta_0$ (so $\theta_0$ is interior to the range of $\theta$). Then: (i) for $H_1 : \theta \le \theta_0$ against $\theta > \theta_0$, the test rejecting when $U > c(T)$ (randomizing on $U = c(T)$) with $\mathbb{E}_{\theta_0}[\phi \mid T = t] = \alpha$ for almost every $t$ is UMP unbiased at level $\alpha$; (ii) for $H_2 : \theta = \theta_0$ against $\theta \ne \theta_0$, the test rejecting when $U < c_1(T)$ or $U > c_2(T)$ (with randomization at the endpoints), where $c_1, c_2$ are determined by

$$
\mathbb{E}_{\theta_0}[\phi \mid T = t] = \alpha, \qquad \mathbb{E}_{\theta_0}[U \phi \mid T = t] = \alpha\, \mathbb{E}_{\theta_0}[U \mid T = t],
$$

is UMP unbiased at level $\alpha$ against all alternatives $\theta \ne \theta_0$ in $\Omega$.

## Expansion

The node needs: completeness of $T$ on the boundary $\{\theta = \theta_0\}$ (full-rank exponential family), so that similar tests have Neyman structure; the conditional distribution of $U$ given $T = t$, which is a one-parameter exponential family in $\theta$ not depending on $\vartheta$; the reduction of unbiasedness to similarity on the boundary by continuity of power; and, conditionally on $T$, the one-parameter UMP (case i, via Karlin–Rubin) and generalized Neyman–Pearson (case ii) arguments, applied pointwise in $t$ with measurable selection of the constants.

## Depends on

- [Exponential family of densities on a finite set](../../statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/density-family.md)
- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)

## Proof depends on

- [Exponential family of densities on a finite set](../../statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/density-family.md)
- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)
- [Karlin–Rubin theorem on uniformly most powerful tests](karlin-rubin-theorem.md)
- [Neyman structure and bounded completeness](neyman-structure-and-bounded-completeness.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Theorem 4.4.1, <https://doi.org/10.1007/0-387-27605-X>.
- E. L. Lehmann and H. Scheffe, "Completeness, similar regions, and unbiased estimation. Part I", *Sankhya*, 1950, Section 7 (reprinted in Selected Works of E. L. Lehmann (Springer, 2012)), <https://doi.org/10.1007/978-1-4614-1412-4_23>.
