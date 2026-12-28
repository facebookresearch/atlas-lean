# Exactness at a group homology connecting map

Let $G$ be a group and $0→A→B→C→0$ a short exact sequence of representations over a commutative ring. Write $H_j(G,M)$ for degree-$j$ group homology with coefficients in the representation $M$. For each natural number $j$, the image of $H_{j+1}(G,B)→H_{j+1}(G,C)$ is the kernel of the connecting map from $H_{j+1}(G,C)$ to $H_j(G,A)$.

## Idea

Lift a representative cycle from $C$ to a chain in $B$. Its boundary need not vanish, but it is the image of a cycle in $A$. If the class of that cycle vanishes, it is itself a boundary in $A$. Subtracting the image of a bounding chain from the original lift then gives a cycle in $B$ with the same image in $C$.

## Statements

- [Homology classes with zero connecting image](homology-classes-with-zero-connecting-image.md) — `groupHomology.mapShortComplex₃_exact`.
