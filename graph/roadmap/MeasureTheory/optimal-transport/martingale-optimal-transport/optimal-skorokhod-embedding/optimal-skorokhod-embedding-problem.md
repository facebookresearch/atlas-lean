# The optimal Skorokhod embedding problem

Let $\mu$ be a probability measure on $\mathbb R$ with $\int x\,d\mu = 0$ and $\int x^2\,d\mu < \infty$, and let $B$ be a [Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md) started at $0$ on a filtered probability space $(\Omega, \mathcal G, (\mathcal G_t)_{t \ge 0}, P)$ that also carries a uniformly distributed $\mathcal G_0$-measurable random variable independent of $B$.

- A stopping time $\tau$ *solves the Skorokhod embedding problem* (SEP) for $\mu$ if $B_\tau$ has law $\mu$ and $E[\tau] < \infty$.
- The *stopped paths* are the pairs $(f, s)$ with $s \ge 0$ and $f : [0, s] \to \mathbb R$ continuous with $f(0) = 0$; their set $S$ carries the metric

    $$d_S((f, s), (g, t)) = \max\Big(t - s, \sup_{0 \le u \le s} |f(u) - g(u)|, \sup_{s \le u \le t} |g(u) - f(s)|\Big), \qquad s \le t,$$

    under which it is a Polish space.

- For $\gamma : S \to \mathbb R$, the *optimal Skorokhod embedding problem* is to find a solution $\tau$ of (SEP) attaining

    $$P_\gamma = \inf\big\{E[\gamma((B_t)_{t \le \tau}, \tau)] : \tau \text{ solves (SEP)}\big\}.$$

    It is *well posed* if $E[\gamma((B_t)_{t \le \tau}, \tau)]$ exists in $(-\infty, \infty]$ for every solution $\tau$ and is finite for one.

- The *concatenation* of $(f, s), (h, u) \in S$ is $(f \oplus h, s + u)$ with $(f \oplus h)(r) = f(r)$ for $r \le s$ and $f(s) + h(r - s)$ for $s < r \le s + u$; write $\gamma^{(f, s) \oplus}(h, u) = \gamma(f \oplus h, s + u)$.
- A pair $((f, s), (g, t)) \in S \times S$ is a *stop-go pair* if $f(s) = g(t)$ and

    $$E\big[\gamma^{(f, s) \oplus}((B_u)_{u \le \sigma}, \sigma)\big] + \gamma(g, t) > \gamma(f, s) + E\big[\gamma^{(g, t) \oplus}((B_u)_{u \le \sigma}, \sigma)\big]$$

    for every stopping time $\sigma$ of the natural filtration of $B$ with $0 < E[\sigma] < \infty$ for which both sides are defined and the left side is finite. Their set is $\mathrm{SG}$.

- For $\Gamma \subseteq S$, the *going paths* are the elements of

    $$\Gamma^< = \{(f, s) : \text{some } (\tilde f, \tilde s) \in \Gamma \text{ has } s < \tilde s \text{ and } \tilde f = f \text{ on } [0, s]\},$$

    and $\Gamma$ is *$\gamma$-monotone* if $\mathrm{SG} \cap (\Gamma^< \times \Gamma) = \emptyset$.

- A *barrier* is a Borel set $R \subseteq \mathbb R_+ \times \mathbb R$ such that $(s, x) \in R$ and $s < t$ imply $(t, x) \in R$; an *inverse barrier* is a set $R \subseteq \mathbb R_+ \times \mathbb R$ such that $(s, x) \in R$ and $t < s$ imply $(t, x) \in R$.

## Depends on

- [Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 1, (SEP), (1.2), (OptSEP), (1.5), Definitions 1.4 and 1.5 and (1.7); Section 2, the barrier definitions before Theorems 2.1 and 2.4; Section 3, the metric (3.1).
