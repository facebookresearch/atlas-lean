# Palette stage parameters

These parameters are stated as defined in OpenAI's ten-proofs formal development at revision 94bc0feb, which is unrefereed. For an alphabet size $H\ge2$, put

$$
w=\lceil 2H\log H\rceil,\qquad s=w(w+1)+1,\qquad a=\max\{2,\lceil\log H\rceil\}.
$$

The logarithm is natural. In the saturation matrix, $w$ is the **word length** of a column index, not the number of columns; $s$ is the number of rows. Each recursive step adds $as$ available edge colors. The color set at stage $r$ has size $ras$, so its size at the terminal stage $r=H$ is

$$
K(H)=H(as).
$$

The recursive construction also takes $a$ as a free natural parameter with $a\ge2$. The choice above specializes that construction to the function $K$.

## Depends on

- [Alphabet matrix saturation](alphabet-matrix-saturation.md)

## Sources

- [Claimed statement: `paletteLogWidth` and `paletteColourCount`, with `saturatedMatrixWidth` and `saturatedMatrixRows`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1852-L2245)
