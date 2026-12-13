# Quotient $X/A$ of a CW complex $X$ by a subcomplex $A$: a CW complex whose cells are the cells of $X - A$ together with one $0$-cell, the image of $A$

Let $X$ be a CW complex and $A$ a nonempty subcomplex. The *quotient* $X/A$ is the quotient space of $X$ obtained by collapsing $A$ to a single point, with quotient map $q\colon X \to X/A$. It carries the CW complex structure described as follows.

- Its cells are the images $q(e_\alpha)$ of the cells $e_\alpha$ of $X$ not in $A$, together with one $0$-cell, the point $q(A)$.
- Its $n$-skeleton is $X^n/A^n$.
- Each $n$-cell $q(e_\alpha)$ has attaching map $q \circ \varphi_\alpha$ and characteristic map $q \circ \Phi_\alpha$, where $\varphi_\alpha$ and $\Phi_\alpha$ are the attaching and characteristic maps of $e_\alpha$ in $X$.

## Depends on

- [CW complexes](cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](cw-subcomplex.md)
- [Coinduced topology and the quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
