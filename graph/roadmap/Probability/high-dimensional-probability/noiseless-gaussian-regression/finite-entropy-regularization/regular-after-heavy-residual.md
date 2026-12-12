# Conditioning on a residual of mass at least one half gives a regular law

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge1$, let $\mu$ be a probability measure on $\mathbb R^n$ and let $C$ be a cell. Let $S$ be the residual of $C$ for $\mu$ in the [first-heavy refinement](refinement-procedure.md): the cell $C$ minus the union of the cells that are first-heavy for $\mu$ from $C$. If $\mu(S)\ge1/2$, then the conditional law $\mu(\,\cdot\mid S)$ is [regular](regular-law.md) on $C$.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Regular laws on a dyadic cell](regular-law.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Cell](../cell.md)
- [Carrier](../carrier.md)

## Proof depends on

- [First-heavy cells are disjoint and lie above every heavy cell](first-heavy-cells.md)
- [Measurable Set carrier](../measurable-set-carrier.md)

## Sources

- [Claimed proof of `stopped_regular`, with `heavy_disjoint_residual`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/FirstHeavy.lean#L131-L168)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, third paragraph, p. 24, claimed (preprint, 27 Sep 2026)
