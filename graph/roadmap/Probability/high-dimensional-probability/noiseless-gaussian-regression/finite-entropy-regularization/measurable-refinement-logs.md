# Measurability of the refinement logs

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge1$, let $P$ be a measure on the Borel sets of $\mathbb R^n$ and let $Q$ be a cell. Run the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$, and give the countable set of logs and $\mathbb N$ their discrete σ-algebras.

1. For every $N\ge0$, the log after $N$ attempts, $z\mapsto h_N(z)$, is measurable.
2. The set of points at which the procedure terminates is measurable.
3. The number of attempts $A$ is measurable.
4. The terminal log $T$ is measurable.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Cell](../cell.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [First-heavy cells are disjoint and lie above every heavy cell](first-heavy-cells.md)
- [Measurable Set carrier](../measurable-set-carrier.md)

## Sources

- [Claimed proof of the measurability of the attempt letters, `measurable_attemptLetter`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L49-L73)
- [Claimed proof of `measurable_run`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L137-L151)
- [Claimed proofs of `measurableSet_terminates`, `measurable_attempts` and `measurable_terminalLog`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L306-L347)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, second paragraph, p. 24, claimed (preprint, 27 Sep 2026)
