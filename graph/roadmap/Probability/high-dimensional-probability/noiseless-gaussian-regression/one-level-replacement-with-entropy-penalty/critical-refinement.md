# Critical refinement of a signal–message law

Let $d\ge1$ be a natural number, let $\mathbb S^{d-1}\subset\mathbb R^d$ be the unit sphere, and put $r_j=2(1/2)^j$ for $j\in\mathbb N$. For a measure $F$ on $\mathbb S^{d-1}$, an exponent $\ell\in\mathbb N$ and a point $s\in\mathbb S^{d-1}$, the normalized ball masses are the real numbers

$$
R^F_j(s)=\frac{F\big(\{x\in\mathbb S^{d-1}:\|x-s\|\le r_j\}\big)^{\mathrm{real}}}{r_j^{\ell}},\qquad j\in\mathbb N.
$$

Here $a^{\mathrm{real}}$ equals $a$ when the mass is finite and equals $0$ when it is infinite.

The critical index $i_F(s)\in\mathbb N$ is the least $j$ at which $j\mapsto R^F_j(s)$ attains its maximum, and $0$ if this sequence has no maximum. The critical level is the integer $\lceil\log R^F_{i_F(s)}(s)\rceil$, with the natural logarithm and the convention $\log 0=0$.

Let $\mathcal W$ be a measurable space and $P$ a finite measure on $\mathbb S^{d-1}\times\mathcal W$, the law of a signal–message pair $(S,W)$. Let $w\mapsto\nu_w$ be the conditional law of $S$ given $W$: the conditional kernel of the disintegration of the image of $P$ under $(s,w)\mapsto(w,s)$ (Mathlib's `Measure.condKernel`). The critical label of $P$ with exponent $\ell$ is

$$
e(s,w)=\Big(i_{\nu_w}(s),\ \big\lceil\log R^{\nu_w}_{i_{\nu_w}(s)}(s)\big\rceil\Big)\in\mathbb N\times\mathbb Z,
$$

and the critically refined measure is the pushforward of $P$ by $\Phi(s,w)=\big(s,(w,e(s,w))\big)$, using Mathlib's convention: for a $P$-almost-everywhere measurable $\Phi$, take the usual image measure, using a measurable version. If $\Phi$ is not $P$-almost-everywhere measurable, the value is $0$ for the zero input measure and a Dirac mass at Mathlib's chosen point of the target otherwise. In the measurable case the refined message is $(W,e(S,W))$.

## Depends on

- [The conditional distribution kernel is a regular conditional distribution](../../../foundations/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md)
- [Regular conditional distribution (kernel form)](../../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

None. This page defines the label and refined measure.

## Sources

- [`Measure.map`, Mathlib `d13f23b7`, `Map.lean`, lines 94–106](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/Map.lean#L94-L106), for the pushforward convention. In the countable singleton-measurable case used by the comparison, [`measurable_criticalRefinement`, `CriticalEntropy.lean`, lines 18–25](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L18-L25) supplies measurability.

- Lean definitions, openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`criticalRadius`, `CriticalGeometry.lean`, line 24](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L24); [`ballRatio`, lines 39–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L39-L40); [`criticalIndex`, `criticalMass` and `criticalLevel`, lines 105–113](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L105-L113); [`messagePosterior`, `Entropy.lean`, lines 270–272](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L270-L272); [`refineSignal`, lines 315–317](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L315-L317); [`criticalRefinement`, `CriticalEntropy.lean`, lines 13–16](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L13-L16); [`criticalSignal`, `Posterior.lean`, lines 13–15](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L13-L15).
