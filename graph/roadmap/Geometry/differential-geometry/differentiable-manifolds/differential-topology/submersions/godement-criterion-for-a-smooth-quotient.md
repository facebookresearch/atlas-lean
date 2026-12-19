# Godement’s criterion for a smooth quotient by an equivalence relation

Let $V$ be a Hausdorff, second-countable smooth real manifold without boundary of dimension $n$, let $R\subseteq V\times V$ be an equivalence relation on $V$, and fix an integer $k$ with $0\le k\le n$. Write $V/R$ for the set of equivalence classes and $q:V\to V/R$ for the map sending each point to its class. Give $V/R$ the quotient topology induced by $q$. In condition 1 the quotient manifold $V/R$ need not be Hausdorff. The following are equivalent:

1. There is a smooth real manifold structure without boundary of dimension $n-k$ on $V/R$ for which $q$ is a submersion.
2. The relation $R$ is an embedded smooth submanifold without boundary of $V\times V$ of dimension $n+k$, and the first projection $R\to V$, sending $(x,y)$ to $x$, is a submersion.

## Depends on

- [Equivalence relation](../../../../../Order/ordered-sets/equivalence-relation.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Coinduced topology and the quotient topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Manifold of smoothness class n](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Submersions](submersion/submersion.md)

## Proof depends on

- [Atlas of a charted space](../../charts-atlases-and-structure-groupoids/charted-space/atlas-of-a-charted-space.md)
- [Groupoid of C^n coordinate changes](../../smooth-structures/smooth-manifold/groupoid-of-cn-coordinate-changes.md)
- [Transverse inverse images and the boundary restriction](../regular-level-sets/transverse-inverse-images.md), for the inverse-image argument in local Hausdorff charts
- [One plaque per equivalence class](one-plaque-per-equivalence-class.md)
- [A transverse coordinate on the quotient](transverse-coordinate-on-the-quotient.md)
- [Smooth changes of transverse quotient coordinates](transitions-between-transverse-quotient-charts.md)

## Expansion

- Specify the quotient topology by inverse images under $q$. Use local coordinates for embedded submanifolds and the submersion normal form throughout.
- From a submersive quotient, express the relation locally by equality of the quotient coordinates. Check the dimension and the first projection in these charts without assuming the diagonal of the quotient is closed.
- Conversely, assemble an atlas from the transverse coordinates and check the local projection form of $q$. Distinguish the local manifold conditions from separation of distinct classes.
- For the motivating example of points in the same orbit of a smooth Lie group action, distinguish the Hausdorff quotient problem with a closed orbit relation from the general criterion here.

## Sources

- J. Kubarski, [*Some generalization of Godement’s theorem on division*](https://www.dml.cz/bitstream/handle/10338.dmlcz/701415/WSGP_07-1987-1_13.pdf), *Rend. Circ. Mat. Palermo*, Ser. II, Suppl. 16 (1987), pp. 119–124, Theorem 1 (Godement), p. 119, and proof, pp. 122–124.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=196), ENS M1 course notes, preliminary version 2006–2007, §5.8, Theorem 5.42 and the following remark, p. 196. Context only: the closed orbit relation for a Hausdorff quotient by a Lie group action, not a proof of the general criterion.
