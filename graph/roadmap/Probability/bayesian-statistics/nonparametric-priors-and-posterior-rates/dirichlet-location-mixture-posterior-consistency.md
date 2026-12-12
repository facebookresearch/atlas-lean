# Posterior consistency of Dirichlet location mixtures for density estimation

Normal location mixtures with a full-support Dirichlet process mixing distribution and a bandwidth prior whose support reaches zero have every bounded density with mild tail and integrability conditions in their Kullback-Leibler support, hence give weakly consistent posteriors.

**Theorem (Ghosal–Ghosh–Ramamoorthi; Wu–Ghosal).** Let $\phi$ be the standard normal density and consider the prior on densities on $\mathbb{R}$ given by

$$
p_{F,h}(x)=\int\frac1h\phi\Bigl(\frac{x-z}{h}\Bigr)F(dz),\qquad F\sim\mathrm{DP}(aG_0),\quad h\sim\mu\ \text{independent},
$$

with $a>0$, $G_0$ a probability measure with support $\mathbb{R}$ (so the weak support of $\mathrm{DP}(aG_0)$ is the set of all probability measures on $\mathbb{R}$), and $\mu$ a probability measure on $(0,\infty)$ whose support contains $(0,\delta_0)$ for some $\delta_0>0$. Let $p_0$ be a continuous density such that $0<p_0(x)\le M_0$ for all $x$, $\int|p_0\log p_0|<\infty$, $\int p_0(x)\log\bigl(p_0(x)/\inf_{|t-x|<\delta}p_0(t)\bigr)dx<\infty$ for some $\delta>0$, and $\int|x|^{2(1+\eta)}p_0(x)dx<\infty$ for some $\eta>0$. Then $\Pi\bigl(p:\int p_0\log(p_0/p)<\varepsilon\bigr)>0$ for every $\varepsilon>0$, and consequently the posterior is weakly consistent at $p_0$: for every weak neighbourhood $\mathcal{U}$ of $p_0$, $\Pi(\mathcal{U}^c\mid X_1,\dots,X_n)\to0$ almost surely under $p_0^\infty$.

Ghosal, Ghosh and Ramamoorthi also prove strong ($L^1$) consistency under additional tail conditions on $G_0$ and on $\mu$ near zero that control the entropy of a sieve; that strengthening is not stated here.

## Expansion

Approximate $p_0$ in Kullback–Leibler divergence by mixtures $p_{F_\varepsilon,h_\varepsilon}$ with compactly supported $F_\varepsilon$ and small $h_\varepsilon$, using the integrability and local lower-bound conditions to control $\int p_0\log(p_0/p_{F_\varepsilon,h_\varepsilon})$. Show that $(F,h)\mapsto\int p_0\log(p_{F_\varepsilon,h_\varepsilon}/p_{F,h})$ is small on a weak neighbourhood of $F_\varepsilon$ times a neighbourhood of $h_\varepsilon$, using the Gaussian tail of the kernel and the moment condition. Since such neighbourhoods have positive prior probability by the full weak support of the Dirichlet process and the support of $\mu$, the Kullback–Leibler property follows; weak consistency then follows from Schwartz's theorem.

## Depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)
- [Schwartz's posterior consistency theorem](../foundations-and-posterior-asymptotics/schwartz-posterior-consistency-theorem.md)

## Proof depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)
- [Schwartz's posterior consistency theorem](../foundations-and-posterior-asymptotics/schwartz-posterior-consistency-theorem.md)

## Sources

- S. Ghosal, J. K. Ghosh and R. V. Ramamoorthi, *Posterior consistency of Dirichlet mixtures in density estimation*, Annals of Statistics 27(1) (1999), 143–158, <https://doi.org/10.1214/aos/1018031105>.
- Y. Wu and S. Ghosal, *Kullback Leibler property of kernel mixture priors in Bayesian density estimation*, Electronic Journal of Statistics 2 (2008), 298–331, Theorems 3–4 (conditions B4–B6), <https://doi.org/10.1214/07-EJS130>.
