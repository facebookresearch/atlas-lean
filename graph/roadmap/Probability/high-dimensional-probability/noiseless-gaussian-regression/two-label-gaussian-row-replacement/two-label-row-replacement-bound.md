# Two-label Gaussian row replacement bound

There exist absolute constants $C>0$ and $d_0\in\mathbb N$ such that the following holds for every $d\in\mathbb N$ with $d\ge d_0$. Put $n=\lfloor d/8\rfloor$ and $l=\lfloor d/2\rfloor-\lfloor d/8\rfloor$, so that $n+l=\lfloor d/2\rfloor$. Let $\mathcal V$ be a finite measurable space whose singletons are measurable (so every subset is measurable), and let $P$ be a probability law of $(S,V,A)$, where $V\in\mathcal V$, $S$ lies in the unit sphere of $\mathbb R^d$, and $A$ is an array of $n$ rows in $\mathbb R^d$. Write $\sigma_d$ for the uniform probability measure on the sphere and $\gamma_k$ for the law of $k$ independent standard Gaussian vectors in $\mathbb R^d$. Assume that $(S,A)$ has law $\sigma_d\otimes\gamma_n$; the joint law may still couple the rows $A$ with $V$. Assume also $H(V)\le d^2$, where $H(V)=\sum_{v\in\mathcal V:\,p_v>0}-p_v\log p_v$ in nats for $p_v=P(V=v)$. Here $\log$ is the natural logarithm; this is the Shannon entropy in bits multiplied by $\log 2$.

Form two laws of a signal, a message and an array of $n+l$ [rows](../gaussian-projection-density-model.md):

- the actual law: draw $B\sim\gamma_l$ independently of $(S,V,A)$ and take the law of $(S,V,D)$, where $D=(A;B)$ lists the rows of $A$ followed by those of $B$;
- the fresh law: $P_{S,V}\otimes\gamma_{n+l}$, in which the array $G$ of $n+l$ independent standard Gaussian rows is independent of $(S,V)$.

For a law of $(S,V,R)$ with row array $R$, let $J$ be its exposed information $I(S;V\mid R,RS)$, where $RS=(\langle R_i,S\rangle)_i$ are the exact labels: the [conditional mutual information](../conditional-information-from-marginal-kernels.md) given $Z=(R,RS)$, that is, the extended nonnegative KL divergence of the law of $(Z,S,V)$ from the composition-product of the law of $Z$ with the product of the conditional marginal kernels of $S$ and of $V$ given $Z$. Writing $J_{\rm fresh}$ and $J_{\rm actual}$ for the exposed informations of the two laws, with the original message $V$ in both,

$$
J_{\rm fresh}\le J_{\rm actual}+Cd
$$

in $[0,\infty]$. The constants $C$ and $d_0$ depend on neither $\mathcal V$ nor $P$.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Shannon entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Shannon entropy as a p log p sum](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Unit Sphere](../unit-sphere.md)
- [Sphere Law](../sphere-law.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Regular conditional distribution (measure-valued family)](../../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Gaussian row information comparison after removing a refinement](../critical-width-gaussian-row-replacement/gaussian-row-information-after-removing-refinement.md)

## Sources

- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), September 27, 2026, §5.2, p. 21: the parameters (45) and Proposition 5.4, Eq. (46). This is the accompanying unrefereed manuscript.
- [Fixed-release statement of `TwoLabelComparisonMain`, lines 256–263](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L256-L263), and its [target theorem, lines 508–509](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L508-L509); [solution declaration `OAI.CurrentProjection.twoLabelComparisonMain`, lines 325–353](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L325-L353) ([same lines at the receipt's release](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L325-L353)), with the width facts `twoLabel_dimensions` ([lines 277–281](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L277-L281)) and the entropy estimate `critical_entropy_scalars` ([lines 156–177](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L156-L177)).
- [Comparator target list](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json#L1-L24); [GaussianReplacement kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L6776-L6810).
- [Scope of the source formalization, line 30](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md#L30).
