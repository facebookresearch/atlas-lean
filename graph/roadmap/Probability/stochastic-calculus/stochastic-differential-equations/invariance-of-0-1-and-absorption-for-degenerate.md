# Invariance of [0,1] and absorption for degenerate one-dimensional SDEs

Let $b:\mathbb R\to\mathbb R$ be Lipschitz and let $\sigma:\mathbb R\to\mathbb R$ satisfy the [Yamada–Watanabe condition](yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md): for some continuous, strictly increasing $h:[0,\infty)\to[0,\infty)$ with $h(0)=0$,

$$
|\sigma(x)-\sigma(y)|\le h(|x-y|)\quad(x,y\in\mathbb R),\qquad
\int_0^\varepsilon \frac{du}{h(u)^2}=\infty\quad(\varepsilon>0).
$$

Suppose

$$\sigma(0)=\sigma(1)=0,\qquad b(0)\ge0\ge b(1).$$

Let $(X,B)$ be a [weak solution](weak-solution-of-a-scalar-ito-equation.md) of $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ with $X_0\in[0,1]$ almost surely. Then almost surely $X_t\in[0,1]$ for all $t\ge0$.

If moreover $b(0)=b(1)=0$, then $0$ and $1$ are absorbing. Write $\tau=\inf\{t\ge0:X_t\in\{0,1\}\}$, with $\inf\varnothing=\infty$. Almost surely on $\{\tau<\infty\}$, $X_t=X_\tau$ for all $t\ge\tau$.

This applies to the Wright–Fisher diffusion with $\sigma(x)=\sqrt{x(1-x)}$ on $[0,1]$, extended by $0$, and a drift extended to a Lipschitz function on $\mathbb R$, such as one-way or two-way mutation ($b(0)\ge0\ge b(1)$) or genic selection without mutation ($b(0)=b(1)=0$).

## Depends on

- [Weak solution of a scalar Itô equation](weak-solution-of-a-scalar-ito-equation.md)
- [Hitting time from a specified starting time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/hitting-time-from-a-starting-time.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Comparison theorem for one-dimensional stochastic differential equations](pathwise-order-for-scalar-sdes.md)
- [Homogeneity of the Itô integral](../it-integral/ito-integral-smul.md)
- [Continuous modification of the Itô integral](../it-integral/ito-integral-continuous-modification.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [The coefficient $\sqrt{x(1-x)}$ is $1/2$-Hölder on the unit interval](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/abs-sqrt-mul-one-sub-sub-le.md)
- [Lipschitz bound for the selection–mutation drift on the unit interval](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/abs-genic-drift-sub-le.md)

## Sources

- N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed., North-Holland, 1989, <https://books.google.com/books?id=QZbOBQAAQBAJ>, comparison theorem (topic).
- W. Feller, *Diffusion processes in genetics* (1951), as described in E. Baake and A. Wakolbinger, *Feller's contributions to mathematical biology* (2015), <https://arxiv.org/abs/1501.05278>, Wright–Fisher boundary behaviour (motivation).
