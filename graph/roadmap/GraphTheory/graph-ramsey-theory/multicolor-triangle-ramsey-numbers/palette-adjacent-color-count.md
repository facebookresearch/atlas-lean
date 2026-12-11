# Scaled color counts at adjacent palette stages

For an integer $H\ge 3$, let $a(H)=\max(2,\lceil\log H\rceil)$ and put $w(H)=\lceil2H\log H\rceil$, $s(H)=w(H)(w(H)+1)+1$, and $K(H)=Ha(H)s(H)$, as in the [palette stage parameters](palette-stage-parameters.md). Then

$$
a(H)K(H+1)\le (a(H)+34)K(H).
$$

The source bounds the next-stage parameters by $a(H+1)\le a(H)+1$ and $Hs(H+1)\le (H+14)s(H)$. Combining these bounds with $a(H)\le H$ and $H\ge 3$ gives the scaled comparison. The scale on the left is the logarithmic width at the **earlier** stage, not the width at $H+1$.

## Depends on

- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- OpenAI, [the checked Lean proof `paletteColourCount_adjacent_scaled_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2483-L2529), with `paletteLogWidth` as $a$ and `paletteColourCount` as $K$.
