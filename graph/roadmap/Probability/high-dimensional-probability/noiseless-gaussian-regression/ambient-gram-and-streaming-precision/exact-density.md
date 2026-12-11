# Exact Gaussian projection density under ambient ball growth

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows in $\mathbb R^d$, $\nu=\gamma_m\otimes\operatorname{vol}_m$, and $\eta$ for the pushforward of $\gamma_m\otimes\mu$ by $(A,s)\mapsto(A,As)$, where $(As)_i=\langle A_i,s\rangle$. In particular, $\eta$ is a finite measure, not necessarily a probability. Define

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m},\qquad
B=(2\pi)^{-m(p-1)/(2p)}H R^{\beta-m(1-1/p)}\left(\prod_{j=0}^{p-2}J_j\right)^{1/p}.
$$

The projected support is $E_{z,R}=\{(A,y):\exists v\in\mathbb R^d,\ \|v\|\le R,\ y=Az+Av\}$.

There exists a measurable $F(A,y)\ge0$ with $\eta=F\,\nu$, $F=0$ $\nu$-almost everywhere outside $E_{z,R}$, and $\|F\|_{L^p(\nu)}\le B$. No full-rank assumption on each input array $A$ or spherical assumption on $\mu$ is part of this statement.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a finite measure](ambient-ball-growth.md)

## Proof depends on

- [Sharp smoothed Gaussian projection moment from a Gram bound](smoothed-projection-moment.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Fatou’s lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- [Projected support and exact norm scale](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiniteDensity.lean#L77-L95)
- [Proof with a real-valued Radon–Nikodym density](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiniteDensity.lean#L189-L245)
- [Selected statement and proof `finite_density`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiniteDensity.lean#L247-L275)
- [Passage from smoothed moments to the exact measure and its density](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/DensityPassage.lean#L226-L303)
- [Theorem 3.1, pp. 7–8, (8)–(11)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=7) (accompanying preprint, 27 September 2026).
