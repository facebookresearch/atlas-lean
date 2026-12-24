# Homotopic maps of pairs induce equal pullbacks in singular cohomology

Let $A\subseteq X$ and $B\subseteq Y$ be subspaces of topological spaces. Suppose $f_0,f_1\colon X\to Y$ are joined by a continuous homotopy $H\colon X\times[0,1]\to Y$ with $H(x,j)=f_j(x)$ for $j=0,1$ and $H(A\times[0,1])\subseteq B$. For every abelian group $G$ and integer $q\ge 0$, the pullbacks in relative singular cohomology satisfy

$$
f_0^*=f_1^*\colon H^q(Y,B;G)\longrightarrow H^q(X,A;G).
$$

The track of a point of $A$ may move in $B$. Taking $A=B=\varnothing$ gives the assertion for absolute cohomology.

## Depends on

- [Pairs of spaces and their maps](../../categorical-topology/category-of-topological-pairs/pairs-of-spaces-as-embeddings.md)
- [Homotopy of continuous maps](../homotopy-theory/homotopy.md)
- [Abelian groups](../../../GroupTheory/group-basics/abelian-group.md)
- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md): pullback is induced by precomposition on cochains.

## Proof depends on

- [A homotopy of pairs induces a chain homotopy](../../not-yet-classified/eilenberg-steenrod/relative-singular-chain-map-homotopy.md): use integral relative chains.
- [Homotopic chain maps act alike on Hom cohomology](../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-homology-map-eq.md): the target of the cochains is $G$.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=91), MIT, August 27, 2021, Lecture 27, p. 85, homotopy invariance in the cohomology axioms.
