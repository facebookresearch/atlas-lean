# A CW pair $(X, A)$, with $A$ a nonempty subcomplex of the CW complex $X$, is a good pair: $A$ is closed and is a deformation retract of a neighborhood of it in $X$

Let $X$ be a CW complex and let $A$ be a nonempty subcomplex of $X$. Then $(X, A)$ is a good pair: $A$ is a closed subspace of $X$, and there is an open neighborhood $N$ of $A$ in $X$ such that $A$ is a deformation retract of $N$.

## Proof sketch

A subcomplex is closed by definition. Build open sets $N^n \subseteq X^n$ by induction on $n$, starting with $N^0 = A^0$. $N^n$ is $N^{n-1}$, the cells of $A$, and, for each other $n$-cell, the image of the points of $D^n$ of radius $> 1/2$ whose radial projection lies in $\Phi_\alpha^{-1}(N^{n-1})$. Then $N = \bigcup_n N^n$ is open, because a subset of a CW complex is open iff its preimage under every characteristic map is open. Radial deformation retractions retract $N^n$ onto $N^{n-1} \cup A^n$. Perform the $n$-th one during $[1/2^{n+1}, 1/2^n]$. The resulting homotopy $N \times I \to N$ is continuous because a product of a quotient map with the identity of a locally compact Hausdorff space is a quotient map.

## Expansion

- Prove that a subset of a CW complex is open (closed) if and only if its preimage under the characteristic map of every cell is open (closed) in the corresponding disc (Hatcher, 2002, Appendix, p. 520).
- Define a deformation retraction of a topological space $X$ onto a subspace $A$: a homotopy $X \times [0,1] \to X$ from the identity of $X$ to a retraction onto $A$ that fixes $A$ pointwise (Hatcher, 2002, Chapter 0, p. 2).

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../../homotopy-theory/cw-subcomplex.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](good-pair.md)

## Proof depends on

- [An outer-shell neighborhood after attaching a disk](../../../not-yet-classified/disk-attachment-neighborhood/neighborhood.md)
- [A strong deformation of the attaching neighborhood onto the old stage](../../../not-yet-classified/disk-attachment-neighborhood/exists-deformation.md)
- [The old stage is homotopy equivalent to the outer shell](../../../not-yet-classified/disk-attachment-neighborhood/old-equiv.md)
- [Prod Map left](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
