# Rooted subtree movements rearrange a tree-like hinged figure

Let $F$ be a tree-like hinged figure. If $R$ and $S$ are disjoint hinged figures with boundary points $r\in\partial R$ and $s\in\partial S$ such that $F$ is the figure obtained by identifying $r$ and $s$ into one hinge, write $F=(R,r)\vee(S,s)$ and call $(R,r)$ and $(S,s)$ rooted subtrees of $F$. For another point $s'\in\partial S$, the **rooted subtree movement** of $(R,r)$ from $(S,s)$ to $(S,s')$ transforms $F$ into $(R,r)\vee(S,s')$.

For any two tree-like hinged figures $A$ and $B$ with the same set of $k$ pieces, some sequence of at most $2k-2$ rooted subtree movements transforms $A$ into $B$.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md).

## Remarks

The source notes that this statement "is purely combinatorial in nature; the intermediate hinged figure $\tilde A$ may not be realizable, even if $A$ and $B$ are", which is why hinged figures are defined combinatorially; only the final figure has to be realizable where the result is used.

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §3.1, the definition of a rooted subtree movement and Lemma 4 with its proof and Figure 4.
