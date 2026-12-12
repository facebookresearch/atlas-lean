# Claimed all-color Ramsey lower bound from palette stages

The pinned formal development claims that for every natural number $k\ge K(3)$ there is a natural number $H\ge3$ such that $K(H)\le k<K(H+1)$ and

$$
R_k(3)\ge (H/e^{38})^k
$$

in the reals. Here $R_k(3)$ is the [multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md), $e$ is the base of the natural logarithm, and $K(H)$ is the terminal color count from the [palette stage parameters](palette-stage-parameters.md). This is a claim for all color counts from the cutoff onward, not only the counts $K(H)$.

Source status (11 December 2026): Chapter 9 of *Ten Advances* gives the all-color argument with unspecified absolute constants. It is an unrefereed preprint. The pinned formal development supplies the explicit constant and cutoff above. Checks of the indexing and interpolation steps do not verify the separate recursive palette lower bound needed for the claim.

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)
- [Palette stage parameters](palette-stage-parameters.md)

## Proof depends on

- [Ramsey lower bound from a recursive palette construction, as a statement](recursive-palette-ramsey-lower-bound.md)
- [Bracketing a color count by palette stages](palette-stage-bracketing.md)
- [Growth of adjacent palette color counts](adjacent-palette-color-count-growth.md)
- [Monotonicity of the multicolor triangle Ramsey number](multicolor-triangle-ramsey-monotonicity.md)
- [Exponential comparison between palette stages](palette-stage-exponential-comparison.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 9, proof of Theorem 1.1, pp. 234–235](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=238), an unrefereed preprint.
- OpenAI, `openai/ten-proofs` at `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, [claimed statement `allColourPaletteRamsey_exponential_bound_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2556-L2592).
