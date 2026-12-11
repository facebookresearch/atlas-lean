# First-heavy cells are disjoint and lie above every heavy cell

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge1$, let $\mu$ be a measure on $\mathbb R^n$ and let $C$ be a cell. Heavy and first-heavy cells for $\mu$ from $C$, descendants and attempt letters are those of the [first-heavy refinement](refinement-procedure.md).

1. Two distinct cells that are both first-heavy for $\mu$ from $C$ are disjoint.
2. Every cell that is heavy for $\mu$ from $C$ is a descendant of some cell that is first-heavy for $\mu$ from $C$.
3. For every point $z$ and every cell $R$, the attempt letter of $z$ for $\mu$ and $C$ is $R$ exactly when $R$ is first-heavy for $\mu$ from $C$ and contains $z$.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)

## Proof depends on

## Sources

- [Claimed proofs of `firstHeavy_disjoint` and `exists_firstHeavy_ancestor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/FirstHeavy.lean#L36-L57)
- [Claimed proof of `attemptLetter_some_iff`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L30-L43)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, first paragraph, p. 24, claimed (preprint, 27 Sep 2026)
