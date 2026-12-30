# Palette block certificates and disjoint color classes

OpenAI's unrefereed formal development defines this notion as follows. Let $C$ color the edges of the complete graph on $I\times V$ with colors in $K$. For each block $i\in I$, a **palette block certificate** specifies a finite palette $P_i\subseteq K$ of excluded colors. For every $c\notin P_i$ it gives a label map $\ell_{i,c}:V\to[j]$, where $[j]=\{0,\ldots,j-1\}$. The certificate requires five conditions:

1. No three vertices in one block form a monochromatic triangle.
2. If $c\in P_i$, no edge inside block $i$ has color $c$.
3. If $c\notin P_i$, the endpoints of every internal $c$-edge have different $\ell_{i,c}$ labels.
4. For a $c$-edge between distinct blocks $i,k$, exactly one of $P_i,P_k$ contains $c$.
5. Fix distinct blocks $i,k$ and a color $c\notin P_i$. If $(i,u)$ and $(i,u')$ both send a $c$-edge to the **same** vertex $(k,v)$, then $\ell_{i,c}(u)=\ell_{i,c}(u')$.

The last condition concerns two edges to a common vertex, not all edges between a pair of blocks. Conditions 2 and 4 distinguish a color missing *inside* a block from a color missing on every edge incident to it.

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
