# Growth of adjacent palette color counts

For each natural number $H\ge3$, let $K(H)$ and $K(H+1)$ be the terminal color counts for alphabet sizes $H$ and $H+1$ from the [palette stage parameters](palette-stage-parameters.md), and let $a(H)=\max\{2,\lceil\log H\rceil\}$, with the natural logarithm. Then

$$
a(H)K(H+1)\le \bigl(a(H)+34\bigr)K(H).
$$

## Depends on

- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- OpenAI, `openai/ten-proofs` at `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, [`paletteColourCount_adjacent_scaled_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2483-L2529). The proof was checked on 11 December 2026 with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
