# Finite Cartesian frame

Let $T\subseteq\mathbb R^n$ for an integer $n\ge 1$, with Euclidean betweenness $\beta$ restricted to $T$. Let $P\subseteq T$ be finite and let $p_0,p_x,p_y\in P$. Write $A_x=\{p\in P:\beta(p_0,p,p_x)\}$ and $A_y=\{q\in P:\beta(p_0,q,p_y)\}$, using betweenness that includes the endpoints. The tuple $(T,\beta,P,p_0,p_x,p_y)$ is a finite Cartesian frame if $p_0,p_x,p_y$ are noncollinear and, for every $p\in A_x\setminus\{p_0,p_x\}$ and $q\in A_y\setminus\{p_0,p_y\}$, the line in $T$ through $p$ and $p_y$ meets the line in $T$ through $q$ and $p_x$. Here the line in $T$ through two distinct points is the intersection of their Euclidean line with $T$. For positive integers $m,k$, the frame has size $m\times k$ if $|A_x|=m+2$ and $|A_y|=k+2$.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)
- [Line, flat and extension predicates for affine betweenness](affine-betweenness-structures-2.md)

## Proof depends on

None.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", Logical Methods in Computer Science 9(4), paper 26 (2013), doi:10.2168/LMCS-9(4:26)2013, arXiv:1310.8200v3, Definition 5.1, p. 18.
