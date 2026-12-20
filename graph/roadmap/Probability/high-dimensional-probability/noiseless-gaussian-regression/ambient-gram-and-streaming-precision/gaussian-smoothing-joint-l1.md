# Joint $L^1$ convergence of Gaussian-smoothed labels

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows in $\mathbb R^d$, $\nu=\gamma_m\otimes\operatorname{vol}_m$, and $\eta$ for the pushforward of $\gamma_m\otimes\mu$ by $(A,s)\mapsto(A,As)$, where $(As)_i=\langle A_i,s\rangle$. In particular, $\eta$ is a finite measure, not necessarily a probability. Define

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m},\qquad
B=(2\pi)^{-m(p-1)/(2p)}H R^{\beta-m(1-1/p)}\left(\prod_{j=0}^{p-2}J_j\right)^{1/p}.
$$

Assume additionally $d\ge2$, $m<d$ and $\mu\ll\sigma_d$, where $\sigma_d$ is normalized surface measure on the unit sphere, regarded as an ambient measure. For $\delta>0$, let $g_\delta$ be the Lebesgue density of $N(0,\delta^2 I_m)$ on $\mathbb R^m$ and put $F_\delta(A,y)=\int g_\delta(y-As)\,d\mu(s)$.

For every nonnegative measurable real density $F$ of $\eta$ relative to $\nu$,

$$
\lim_{\delta\downarrow0}\|F_\delta-F\|_{L^1(\nu)}=0,
\qquad \|F\|_{L^p(\nu)}\le B.
$$

The limit is through all positive real bandwidths and the norms are on the joint row–label space.

## Depends on

- [Sphere Law](../sphere-law.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [$L^p$ space of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Exact Gaussian projection density under ambient ball growth](exact-density.md)
- [Nonnegative dominated convergence](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Separate continuity of translations in the joint $L^1$ norm when only labels are translated, and convergence in that norm after averaging the translations. The source prerequisites are `tendsto_eLpNorm_labelTranslate_sub` and `tendsto_eLpNorm_averageTranslate_sub`.

## Sources

- [Ambient sphere measure and Gaussian regularization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/JointL1.lean#L19-L49)
- [Joint convergence and the common moment bound for every density](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/JointL1.lean#L132-L179)
- [Translation continuity in joint $L^1$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/LabelTranslations.lean#L39-L74)
- [Approximation by averaging the label translations](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/LabelTranslations.lean#L98-L153)
- [Proposition A.4, pp. 28–29, (63); the Lean statement quantifies every nonnegative measurable density](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=28) (accompanying preprint, 27 September 2026).
