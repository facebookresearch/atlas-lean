# Bracketing a color count by palette stages

Write $K(H)$ for the [number of colors at the terminal palette stage](palette-stage-parameters.md): for an integer $H\ge 2$, put $w=\lceil 2H\log H\rceil$, $a=\max(2,\lceil\log H\rceil)$, and $K(H)=Ha(w(w+1)+1)$, with the natural logarithm. For every integer $k\ge K(2)$ there is an integer $H\ge 2$ such that

$$
K(H)\le k<K(H+1).
$$

Take the least stage $M$ with $K(M)>k$. Such a stage exists since $K(M)\ge 2M$. The value at stage $2$ is at most $k$, and $K$ is nondecreasing for positive stages, so $M\ge 3$. The predecessor $H=M-1$ gives the claim by minimality.

## Depends on

- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- OpenAI, [the checked Lean proof `exists_paletteStage_bracket`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2397-L2420), with `paletteColourCount` as $K$.
