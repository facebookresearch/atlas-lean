# Triangle-freeness of a stage coloring

OpenAI's unrefereed formal development defines this notion as follows. Fix natural numbers $n,k$ and an edge coloring $C$ of the complete graph on $[n]=\{0,\ldots,n-1\}$ by $[k]$. For a color $c$, let $G_c$ have these same vertices and just the edges of color $c$. The triangle-freeness invariant is

$$
\forall c\in[k],\qquad G_c\text{ contains no clique of size }3.
$$

It forbids a triple of distinct vertices with all three edges of one color. It does not require the underlying complete graph to be triangle-free. For a graph built from palette blocks the quantifier includes triples in one block, in two blocks, and in three different blocks; checking only the first case is not the stage invariant.

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
