# Slivnyak's theorem on Palm distributions of Poisson processes

The Mecke equation characterizes Poisson processes with $\sigma$-finite intensity, and shows that adding the point $x$ to the process gives a version of its Palm kernel at $x$.

**Theorem (Slivnyak–Mecke).** Let $(\mathbb X,\mathcal X)$ be a measurable space, $\lambda$ a $\sigma$-finite measure on it, and $\eta$ a Poisson process on $\mathbb X$ with intensity measure $\lambda$, viewed as a random element of the space $\mathbf N$ of $\mathbb N_0\cup\{\infty\}$-valued measures with the usual $\sigma$-field. Then for every measurable $f:\mathbb X\times\mathbf N\to[0,\infty]$,

$$\mathbb E\int_{\mathbb X}f(x,\eta)\,\eta(dx)=\int_{\mathbb X}\mathbb E\bigl[f(x,\eta+\delta_x)\bigr]\lambda(dx).$$

Equivalently, the kernel $x\mapsto K_x=\text{law of }\eta+\delta_x$ is a version of the Palm kernel of $\eta$, i.e. a disintegration with respect to $\lambda$ of the unreduced Campbell measure $C(A\times B)=\mathbb E\int_A\mathbf 1_B(\eta)\,\eta(dx)$ on $\mathbb X\times\mathbf N$: $C(A\times B)=\int_AK_x(B)\,\lambda(dx)$ for all measurable $A\subseteq\mathbb X$ and $B\subseteq\mathbf N$. For this version, the law of $\mu-\delta_x$ under $K_x$ is the law of $\eta$ for every $x$ (the reduced Palm law is the original law). If $\mathbb X$ is a Borel subset of a Polish space with its Borel $\sigma$-field, so that the configuration $\sigma$-field is countably generated, then every version of the Palm kernel agrees with $K$ for $\lambda$-almost every $x$. Conversely, a point process $\xi$ on $\mathbb X$ with $\sigma$-finite intensity measure $\lambda$ satisfying this identity for all such $f$ is a Poisson process with intensity measure $\lambda$.

## Expansion

Define the unreduced Campbell measure and specify what it means for a Palm kernel to disintegrate it with respect to the intensity. Extend the finite-intensity Mecke equation to $\sigma$-finite intensity using a countable partition into sets of finite intensity and monotone convergence. Identify the Palm kernel and the reduced Palm law, and prove the almost-everywhere uniqueness assertion. For the converse, recover the Poisson factorial moment measures and void probabilities and identify the joint laws of counts on disjoint sets.

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)
- [A probability law at every input](../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Reconstruction from a marginal and a kernel](../../kernels/disintegration-of-a-joint-measure/reconstruction-from-a-marginal-and-a-kernel.md)

## Proof depends on

- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)
- [Mixed binomial process is a Poisson process](../poisson-point-processes/map-apply-pi.md)
- [Conditional law of a Poisson restriction given the count](poisson-restriction-given-the-count.md)
- [Independence of Poisson restrictions to disjoint sets](independence-of-poisson-restrictions.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- G. Last and M. Penrose, Lectures on the Poisson Process, Cambridge University Press (2017), Theorem 4.1 and Chapter 9, <https://doi.org/10.1017/9781316104477>.
- I. M. Slivnyak, Some properties of stationary flows of homogeneous random events, Theory of Probability and Its Applications 7 (1962), 336-341, <https://doi.org/10.1137/1107034>.
