# Global vertex labels for a stage color

OpenAI's unrefereed formal development defines this notion as follows. Fix a palette block certificate with excluded palettes $P_i$ and active labels $\ell_{i,c}:V\to[j]$. For each edge color $c$ the certificate's global vertex label is the map $L_c:I\times V\to[j+1]$ given by

$$
L_c(i,u)=
\begin{cases}
j & \text{if }c\in P_i,\\
\ell_{i,c}(u) & \text{if }c\notin P_i.
\end{cases}
$$

Here $[j]=\{0,\ldots,j-1\}$ is included in $[j+1]$, and $j$ is the one extra label. For $L_c$ to witness $(j+1)$-colorability, its labels must differ at the ends of every $c$-edge. There is a separate vertex labeling for each **edge** color, not one proper labeling of the complete graph for all colors at once.

## Depends on

- [Palette block certificates and disjoint color classes](palette-block-certificates.md)

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
