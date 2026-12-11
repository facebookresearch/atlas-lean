# Critical refinement of a signal–message law

Let $d\ge1$, let $\mathbb S^{d-1}\subset\mathbb R^d$ be the unit sphere, and put $r_j=2^{1-j}$ for $j\in\mathbb N$. For a finite measure $F$ on $\mathbb S^{d-1}$, an exponent $\ell\in\mathbb N$ and a point $s\in\mathbb S^{d-1}$, the normalized ball masses are the real numbers

$$
R^F_j(s)=\frac{F\big(\{x\in\mathbb S^{d-1}:\|x-s\|\le r_j\}\big)}{r_j^{\ell}},\qquad j\in\mathbb N.
$$

The critical index $i_F(s)\in\mathbb N$ is the least $j$ at which $j\mapsto R^F_j(s)$ attains its maximum, and $0$ if this sequence has no maximum. The critical level is the integer $\lceil\log R^F_{i_F(s)}(s)\rceil$, with the natural logarithm and the convention $\log 0=0$.

Let $\mathcal W$ be a measurable space and $P$ a finite measure on $\mathbb S^{d-1}\times\mathcal W$, the law of a signal–message pair $(S,W)$. Let $w\mapsto\nu_w$ be the conditional law of $S$ given $W$: the conditional kernel of the disintegration of the image of $P$ under $(s,w)\mapsto(w,s)$ (Mathlib's `Measure.condKernel`). The critical label of $P$ with exponent $\ell$ is

$$
e(s,w)=\Big(i_{\nu_w}(s),\ \big\lceil\log R^{\nu_w}_{i_{\nu_w}(s)}(s)\big\rceil\Big)\in\mathbb N\times\mathbb Z,
$$

and the critically refined law is the image of $P$ under $(s,w)\mapsto\big(s,(w,e(s,w))\big)$: the law of $\big(S,(W,e(S,W))\big)$, whose message is the refined message $(W,e(S,W))$.

## Sources

- Lean definitions, openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`criticalRadius`, `CriticalGeometry.lean`, line 24](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L24); [`ballRatio`, lines 39–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L39-L40); [`criticalIndex`, `criticalMass` and `criticalLevel`, lines 105–113](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalGeometry.lean#L105-L113); [`messagePosterior`, `Entropy.lean`, lines 270–272](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L270-L272); [`refineSignal`, lines 315–317](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L315-L317); [`criticalRefinement`, `CriticalEntropy.lean`, lines 13–16](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L13-L16); [`criticalSignal`, `Posterior.lean`, lines 13–15](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L13-L15).
