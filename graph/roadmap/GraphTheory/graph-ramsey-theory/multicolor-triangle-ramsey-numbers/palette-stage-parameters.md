# Palette stage parameters

OpenAI's unrefereed formal development defines these parameters as follows. For an alphabet size $H\ge2$, put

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

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
