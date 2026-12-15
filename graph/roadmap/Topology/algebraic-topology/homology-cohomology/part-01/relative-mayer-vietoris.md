# Relative Mayer–Vietoris sequence in singular homology

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md), let $Y \subseteq X$, and let $A, B \subseteq X$ and $C, D \subseteq Y$ satisfy $C \subseteq A$, $D \subseteq B$, $X = A \cup B$ and $Y = C \cup D$. Suppose $X$ is the union of the [interiors](../../../topological-spaces/open-and-closed-sets/interior-of-subset.md) of $A$ and $B$ in $X$, and $Y$ is the union of the interiors of $C$ and $D$ in $Y$. Write $H_n(-, -)$ for [relative singular homology](../singular-homology/relative-homology-with-coefficients.md) with integer coefficients. Then there is a long exact sequence

$$\cdots \to H_n(A \cap B, C \cap D) \to H_n(A, C) \oplus H_n(B, D) \to H_n(X, Y) \to H_{n-1}(A \cap B, C \cap D) \to \cdots$$

The sets $X$, $Y$, $A$, $B$, $C$ and $D$ may be empty, and $Y$ may equal $X$.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Interior of a subset](../../../topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../singular-homology/relative-homology-with-coefficients.md)

## Proof depends on

- [The singular homology Mayer–Vietoris sequence](../mayer-vietoris.md)
- [Small singular chains for a cover](../small-singular-chains.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§2.2, pp. 152-153](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=161).
