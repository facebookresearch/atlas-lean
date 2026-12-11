# Almost-sure termination of the first-heavy refinement

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge32$, let $Q$ be a cell with [uniform law](../uniform-cell.md) $U_Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) $D_{\rm KL}(P\|U_Q)$. Then the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$ terminates at $P$-almost every point.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Uniform Cell](../uniform-cell.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Cell](../cell.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Entropy, depth and attempt budgets after finitely many attempts](truncated-budgets.md)
- [Measurability of the refinement logs](measurable-refinement-logs.md)

## Sources

- [Claimed proof of `almost_sure_termination`, with the uniform bound on expected attempts `truncated_uniform_attempts`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Termination.lean#L93-L134)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=25), proof of Lemma 5.2, the paragraph after (37), p. 25, claimed (preprint, 27 Sep 2026)
