# A transverse coordinate on the quotient

Let $V$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $0\le k\le n$ be an integer. Suppose an equivalence relation $R\subseteq V\times V$ is an embedded smooth submanifold of dimension $n+k$ and $(x,y)\mapsto x$ is a submersion from $R$ to $V$. Write $q:V\to V/R$ for the class map and give $V/R$ the quotient topology.

Let $\phi:U\to\mathbb R^k\times B$ be a smooth chart onto the product, where $B=(-a,a)^{n-k}$ and $a>0$. Suppose two points of $U$ are related exactly when their second coordinates agree. Then $q(U)$ is open in $V/R$ and the following prescription defines a homeomorphism onto $B$:

$$
\bar\phi:q(U)\to B,\qquad \bar\phi(q(x))=\operatorname{pr}_2\phi(x)\quad (x\in U).
$$

Only the representatives in $U$ are used in this prescription. The chart domain $U$ need not be a union of whole classes.

## Depends on

- [One plaque per equivalence class](one-plaque-per-equivalence-class.md)
- [Equivalence relation](../../../../../Order/ordered-sets/equivalence-relation.md)
- [Manifold of smoothness class n](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Submersions](submersion/submersion.md)
- [Atlas of a charted space](../../charts-atlases-and-structure-groupoids/charted-space/atlas-of-a-charted-space.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Coinduced topology and the quotient topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Open map](../../../../../Topology/topological-spaces/open-and-closed-sets/open-map.md)
- [Is Open Map of forall is Submersion At](is-open-map-of-forall-is-submersion-at.md)

## Expansion

Check that both projections from $R$ are open and identify the saturation of each open set by means of the two projections. Verify independence of the representative, bijectivity, continuity and openness of the induced coordinate map. Do not assume a smooth structure on the quotient at this stage.

## Sources

- J. Kubarski, [*Some generalization of Godement’s theorem on division*](https://www.dml.cz/bitstream/handle/10338.dmlcz/701415/WSGP_07-1987-1_13.pdf), *Rend. Circ. Mat. Palermo*, Ser. II, Suppl. 16 (1987), pp. 119–124, Theorem 1, p. 119, and its proof, pp. 123–124, the saturation identity, diagram (*) and the two image formulas around the page break.
