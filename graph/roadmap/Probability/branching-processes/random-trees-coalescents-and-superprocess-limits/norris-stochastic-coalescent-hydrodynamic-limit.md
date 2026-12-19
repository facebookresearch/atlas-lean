# Norris's hydrodynamic limit of the stochastic coalescent

The Marcus–Lushnikov stochastic coalescent, suitably rescaled, converges to the maximal strong solution of Smoluchowski's coagulation equation under a sublinear kernel bound and a second-moment condition.

**Theorem (Norris).** Let $E=(0,\infty)$ and let $K:E\times E\to[0,\infty)$ be symmetric and measurable, with $K(x,y)\le\varphi(x)\varphi(y)$ for all $x,y$, where $\varphi:E\to(0,\infty)$ is continuous and sublinear in the sense that $\varphi(cx)\le c\,\varphi(x)$ for all $x\in E$ and $c\ge1$ (such $\varphi$ is subadditive). Let $\mu_0$ be a measure on $E$ with $\langle\varphi,\mu_0\rangle<\infty$ and $\langle\varphi^2,\mu_0\rangle<\infty$, and assume the discontinuity set $S(K)$ of $K$ satisfies $(\mu_0^{*n}\otimes\mu_0^{*m})(S(K))=0$ for all $n,m\ge1$. Let $(\mu_t)_{t<\zeta}$ be the maximal strong solution of Smoluchowski's equation started from $\mu_0$: a family of Radon measures on $E$ that is a local solution in the sense of Norris (measurability of $t\mapsto\mu_t(B)$ for compact $B$, local integrability of $\int_0^t\int_{B\times E}K\,d\mu_s\,d\mu_s\,ds$, and $\langle x\mathbf 1_{x\le1},\mu_0\rangle<\infty$) satisfying

$$\langle f,\mu_t\rangle=\langle f,\mu_0\rangle+\frac12\int_0^t\iint\bigl(f(x+y)-f(x)-f(y)\bigr)K(x,y)\,\mu_s(dx)\,\mu_s(dy)\,ds$$

for all bounded measurable $f$ of compact support in $E$ and also for $f(x)=x\mathbf 1_{x\le1}$ (the boundary condition that no mass enters at $0$), together with $\int_0^t\langle\varphi^2,\mu_s\rangle ds<\infty$ for $t<\zeta$; here $\zeta\ge\langle\varphi^2,\mu_0\rangle^{-1}$ (read as $\infty$ if $\langle\varphi^2,\mu_0\rangle=0$), and $\zeta=\infty$ if $\varphi^2$ is sublinear in the same sense or if $K(x,y)\le\varphi(x)+\varphi(y)$. For $N\ge1$ let $X^N$ be the Marcus–Lushnikov process, in which each unordered pair of clusters of masses $x,y$ merges into one cluster of mass $x+y$ at rate $K(x,y)/N$, and let $\mu^N_t=N^{-1}\sum_{\text{clusters}}\delta_{\text{mass}}$. If $d(\varphi\mu^N_0,\varphi\mu_0)\to0$, where $d$ metrizes weak convergence of finite measures, then for every $t<\zeta$,

$$\sup_{s\le t}d(\varphi\mu^N_s,\varphi\mu_s)\to0\quad\text{in probability as }N\to\infty.$$

## Expansion


Couple the full coalescent to processes on nested cutoffs, each with a scalar that records discarded weight. For a fixed cutoff, use the distinct-particle pair measure to compute the drift and predictable quadratic variation of rescaled linear observables. It remains to construct and prove uniqueness of the maximal strong solution, prove tightness and identify the fixed-cutoff limits using the convolution-power null conditions, and control the cutoff error uniformly on time intervals strictly before the strong solution's lifetime.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Functional law of large numbers for the unit Poisson process](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)
- [Monotone coupling of Norris's truncated coalescents](norris-truncated-coalescent-coupling.md)
- [Drift and quadratic variation of the truncated coalescent](norris-truncated-coalescent-martingale.md)

## Sources

- J. R. Norris, Smoluchowski's coagulation equation: uniqueness, nonuniqueness and a hydrodynamic limit for the stochastic coalescent, Annals of Applied Probability 9 (1999), 78-109, Theorems 2.1 and 4.4, <https://doi.org/10.1214/aoap/1029962598>.
