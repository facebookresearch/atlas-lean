# A CW pair $(X, A)$, with $A$ a nonempty subcomplex of the CW complex $X$, is a good pair: $A$ is closed and is a deformation retract of a neighborhood of it in $X$

Let $X$ be a CW complex and let $A$ be a nonempty subcomplex of $X$. Then $(X, A)$ is a good pair: $A$ is a closed subspace of $X$, and there is an open neighborhood $N$ of $A$ in $X$ such that $A$ is a deformation retract of $N$.

## Proof sketch

A subcomplex is closed by definition. Build open sets $N^n \subseteq X^n$ by induction on $n$, starting with $N^0 = A^0$. $N^n$ is $N^{n-1}$, the cells of $A$, and, for each other $n$-cell, the image of the points of $D^n$ of radius $> 1/2$ whose radial projection lies in $\Phi_\alpha^{-1}(N^{n-1})$. Then $N = \bigcup_n N^n$ is open, because a subset of a CW complex is open iff its preimage under every characteristic map is open. Radial deformation retractions retract $N^n$ onto $N^{n-1} \cup A^n$. Perform the $n$-th one during $[1/2^{n+1}, 1/2^n]$. The resulting homotopy $N \times I \to N$ is continuous because a product of a quotient map with the identity of a locally compact Hausdorff space is a quotient map.

## Expansion

A good expansion of this node links each result it uses: A subset of a CW complex is open (closed) iff its preimage under the characteristic map of every cell is open (closed) in the corresponding disc; Deformation retraction of a topological space $X$ onto a subspace $A$: a homotopy $X \times [0,1] \to X$ from the identity of $X$ to a retraction onto $A$ that fixes $A$ pointwise.

## Depends on

- [CW complexes](../../../homotopy-theory/cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../../../homotopy-theory/cw-subcomplex.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](good-pair.md)

## Proof depends on

- [Prod Map left](../../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
