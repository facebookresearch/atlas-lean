# The isotropic law for the cutoff eigenvector moment flow

The short-range dynamics started from the edge-flattened initial data still average to the semicircle law: the resolvent average of the cutoff observable is the imaginary part of the Stieltjes transform, up to the local-law error and a term from the cutoff.

**The flattened dynamics.** Fix $N \ge 2$, $\beta \in \{1, 2\}$, a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$, a small $\alpha \in (0, 1/4]$ with $\alpha N \ge 1$, so that there is at least one cut point $a \in [\![\alpha N, 2\alpha N]\!]$, and a particle number $n \ge 1$. For $a \in [\![1, N/2]\!]$ let $(\mathrm{Flat}_a f)(\boldsymbol{\zeta}) = f(\boldsymbol{\zeta})$ when $\boldsymbol{\zeta} \subset [\![a, N+1-a]\!]$ and $1$ otherwise, and let

$$
\mathrm{Av}(f) = \frac{1}{|[\![\alpha N, 2\alpha N]\!]|} \sum_{a \in [\![\alpha N, 2\alpha N]\!]} \mathrm{Flat}_a(f),
$$

so that $\mathrm{Av}(f)(\boldsymbol{\zeta}) = a_{\boldsymbol{\zeta}} f(\boldsymbol{\zeta}) + (1 - a_{\boldsymbol{\zeta}})$ for a coefficient $a_{\boldsymbol{\zeta}} \in [0, 1]$, the fraction of the cut points $a$ for which $\boldsymbol{\zeta} \subset [\![a, N+1-a]\!]$: it is $0$ when $\boldsymbol{\zeta} \not\subset [\![\alpha N, N+1-\alpha N]\!]$ and $1$ when $\boldsymbol{\zeta} \subset [\![2\alpha N, N+1-2\alpha N]\!]$. The **cutoff dynamics** is the [short-range flow](short-and-long-range-decomposition.md) started from the flattened initial data,

$$
\partial_t g_t = \mathcal{S}(t) g_t, \qquad g_0 = \mathrm{Av}(f_0),
$$

where $f_0$ is the initial data of the eigenvector moment flow.

**Lemma.** Fix $\varepsilon > 0$ and $\delta > 0$ with $\varepsilon + \delta < 1$, let $t = N^{-1+\varepsilon}$ and let the cutoff be $\ell = N^{\delta} N t$, so that $\ell = o(N)$. There are $\omega_0 > 0$, a finite-speed parameter $\theta > 0$ and a margin $\alpha' > 0$ such that the following holds for all $\xi, \omega$ with $0 < \xi < \omega < \omega_0$ and every $N$ beyond an $N_0(\varepsilon, \delta, \omega, \xi, \alpha, n)$. Assume that the pair $(H(0), \boldsymbol{\lambda})$ lies in the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ of the [resolvent control events](resolvent-control-events.md) for some $\nu > 2$, and that the eigenvalue path satisfies the [uniform finite speed estimate](uniform-finite-speed-of-propagation.md) with parameter $\theta$ and margin $\alpha'$ at the cutoff $\ell$. Let $z$ satisfy $-3 < \operatorname{Re} z < 3$ and $N^{-1+2\omega} < \eta < \min(N^{-1+\delta/2}, N^{-3/4})$, where $\eta = \operatorname{Im} z$, and write $m$ for the Stieltjes transform of the semicircle law. Then, with one particle,

$$
\left| \operatorname{Im} \sum_{k=1}^N \frac{1}{N} \frac{g_t(k)}{\lambda_k - z} - \operatorname{Im} m(z) \right|
\le C N^{\xi+\omega} \left( \sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta} \right) + C \frac{\ell N^{\omega + \max(\theta, \omega)}}{N},
$$

and, with $n$ particles, for an index $k_0$, $z = \lambda_{k_0} + i\eta$ and any configuration $\boldsymbol{\zeta}$ carrying a particle at $k_0$,

$$
\left| \operatorname{Im} \sum_{k=1}^N \frac{1}{N} \frac{g_t(\boldsymbol{\zeta}^{k_0 k})}{\lambda_k - z} - \operatorname{Im} m(z) \bigl( a_{\boldsymbol{\zeta}} f_t(\boldsymbol{\zeta} \setminus k_0) + (1 - a_{\boldsymbol{\zeta}}) \bigr) \right|
\le C N^{\xi+n\omega} \left( \sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta} \right) + C \frac{\ell N^{n\omega + \max(\theta, \omega)}}{N},
$$

where $\boldsymbol{\zeta} \setminus k_0$ is the configuration with one particle removed from $k_0$ and $\boldsymbol{\zeta}^{k_0 k}$ moves that particle to $k$, and $\eta = \operatorname{Im} z$. The constants depend on $\xi, \omega, \varepsilon, \alpha, n$ alone. The source states the lemma for independent $0 < \omega < \omega_0$ and $0 < \xi < \xi_0$, with its event defined through $A_1$ alone; this page takes $\xi < \omega$, where $A$ is defined, and its event $A$ includes the delocalization that gives $\|f_0\|_\infty \le N^{n\omega}$ for $n$ particles, and the rigidity that the source's proof uses. The source assumes (7.17), the bulk form of the uniform finite speed estimate, but its proof of term (i) also applies Lemma 6.2(ii) to configurations starting near the edge; the uniform estimate of this page has both forms, and the source's window $\ell N^{\omega}$ around each cut point becomes $\ell N^{\theta}$. Its cost, at most $C\ell N^{\theta+n\omega}/N$ with $n$ particles, since $\|f_0\|_\infty \le N^{n\omega}$ on $n$-particle configurations and the kernel sum $\frac{1}{N}\sum_k \eta/|\lambda_k - z|^2$ is bounded on the event, is carried in the last term of each display, $C\ell N^{n\omega + \max(\theta, \omega)}/N$; for one particle and $\theta \le \omega$ this is the source's $C\ell N^{2\omega}/N$. The source prints $C\ell N^{2\omega}/N$ in the $n$-particle display as well; its window argument gives $N^{n\omega}$ there in place of the first $N^{\omega}$. The source prints both displays with the kernel $1/(z - \lambda_k)$; with its own conventions $G(z) = (H - z)^{-1}$ and $m(z) = \int \varrho(s)(s - z)^{-1} ds$, which this graph shares, the sum of that kernel against a nonnegative $g_t$ has nonpositive imaginary part, so the orientation above is the one the bound holds for. The source also prints the $n$-particle display one-sided, without the absolute value; its proof bounds the difference both ways, which is what this page states.

## Depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)

## Proof depends on

- [The short-range dynamics approximate the eigenvector moment flow](short-range-approximation.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)

## Expansion

The difference between the cutoff observable and the full one splits into three terms: the first, from commuting the averaging $\mathrm{Av}$ with the short-range semigroup, is controlled by finite speed of propagation; the second, between the short-range and the full semigroup, by the short-range approximation, which costs $C N^{n\omega} N t / \ell$ for $n$ particles; the third by the isotropic local semicircle law on the event $A_1$. A good expansion links a page for the local average of the resolvent against the flow, which the third term uses, and one for the commutation estimate of the first term.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.2, the flattening and averaging operators and equation (7.4), the cutoff dynamics (7.6), Lemma 7.3 with its displays (7.8) and (7.9), and the three-term decomposition of its proof; equation (7.17) for the finite speed of propagation assumption.
