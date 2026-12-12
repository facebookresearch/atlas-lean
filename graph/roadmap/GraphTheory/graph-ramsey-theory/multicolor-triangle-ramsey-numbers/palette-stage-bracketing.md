# Bracketing a color count by palette stages

Let $K(H)=Ha(H)s(H)$ be the number of colors at the terminal stage for alphabet size $H$, with the width $a(H)$ and row count $s(H)$ of the [palette stage parameters](palette-stage-parameters.md). For every natural number $k\ge K(2)$ there is a natural number $H\ge2$ such that

$$
K(H)\le k<K(H+1).
$$

In particular the lower endpoint is included and the upper endpoint is excluded.

## Depends on

- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- OpenAI, `openai/ten-proofs` at `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, [`exists_paletteStage_bracket`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2397-L2422). The proof was checked on 11 December 2026 with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
