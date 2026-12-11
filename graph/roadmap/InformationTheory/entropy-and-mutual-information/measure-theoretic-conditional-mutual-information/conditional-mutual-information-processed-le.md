# Processing one coordinate by a kernel cannot raise conditional mutual information

Let $\mathcal Z$ be a measurable space and let $\mathcal A$, $\mathcal B$ and $\mathcal C$ be nonempty standard Borel spaces. Let $P$ be a probability measure on $\mathcal Z\times(\mathcal A\times\mathcal B)$, the joint law of $(Z,A,B)$, and let $\eta$ be a Markov kernel from $\mathcal Z\times\mathcal B$ to $\mathcal C$. Let $P_\eta$ be the law of $(Z,A,C)$ on $\mathcal Z\times(\mathcal A\times\mathcal C)$ when $(Z,A,B)\sim P$ and, given $(Z,A,B)$, the variable $C$ is drawn from $\eta(Z,B)$. Then

$$
I_{P_\eta}(A;C\mid Z)\le I_P(A;B\mid Z),
$$

where $I_Q$ denotes the [conditional mutual information](conditional-mutual-information.md) of a law $Q$ of a triple, the extended Kullback–Leibler divergence of $Q$ from the composition-product of its first marginal with the product of the two marginals of its conditional kernel. Both sides take values in $[0,\infty]$.

## Depends on

- [Conditional Mutual Information](conditional-mutual-information.md)

## Proof depends on

- [Conditional Mutual Information eq kl Div of disintegration](conditional-mutual-information-eq-kl-div-3.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Relative entropy is unchanged by a common kernel](../../information-inequalities/data-processing-inequality/kl-div-comp-prod-left.md)

## Sources

- [Named Lean lemma `OAI.CurrentProjection.conditionalMutualInformation_processed_le`, `Telescopes.lean`, lines 248–255](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L248-L255), with the [processed law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L235-L239) and the [kernel form of the inequality](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L153-L233), in the formal development in the openai/math repository at commit 3344da59. Its conditional mutual information is the [pinned definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L96-L103) that this library's `InformationTheory.conditionalMutualInformation` adapts. The lemma is used in the proof of `OAI.CurrentProjection.fiberBlockMain`, which the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json) names; it is not a separate comparator theorem. Public record (development at commit fd4aeeb2, GaussianReplacement row): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
