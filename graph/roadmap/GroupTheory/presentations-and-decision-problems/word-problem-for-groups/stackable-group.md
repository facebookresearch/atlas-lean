# Stackable group

Let $X$ be a finite generating set of a group $G$, closed under inversion and not containing the identity. The group $G$ is **stackable over $X$** if the Cayley graph of $G$ on $X$ has a spanning tree $T$ and a bounded flow function $\Phi$ for $T$. Thus edge replacements have uniformly bounded length, fix tree edges and descend in a well-founded order off the tree. A group is **stackable** if it is stackable over some such $X$.

For this choice of $T$ and $\Phi$, write $y_g$ for the word labeling the simple path in $T$ from $1$ to $g$, and $N_T=\{y_g:g\in G\}$. The **stacking map** $\phi:N_T\times X\to X^*$ sends $(y_g,a)$ to the word read along $\Phi(e_{g,a})$, where $e_{g,a}$ goes from $g$ to $ga$ and $X^*$ denotes all finite words on $X$. The first input is the tree normal form, not an arbitrary word representing $g$.

## Depends on

- [Bounded flow on a Cayley graph](bounded-cayley-flow.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

None.

## Sources

- S. Hermiller and C. Martínez-Pérez, [*HNN extensions and stackable groups*](https://shermiller.github.io/Susan_Hermiller/webppr/stackablehnn.pdf), Groups, Geometry, and Dynamics 12 (2018), 1123–1158, §1, the normal forms preceding Definition 1.1 and part (i) of that definition, and §2, opening paragraph (pp. 2 and 5 of the authors' copy).
