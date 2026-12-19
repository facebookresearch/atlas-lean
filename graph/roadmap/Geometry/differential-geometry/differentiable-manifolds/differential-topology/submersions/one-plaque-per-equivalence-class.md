# One plaque per equivalence class

Let $V$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $0\le k\le n$ be an integer. Suppose an equivalence relation $R\subseteq V\times V$ is an embedded smooth submanifold of dimension $n+k$ and $(x,y)\mapsto x$ is a submersion from $R$ to $V$.

For each $x\in V$ there are $a>0$ and a smooth chart $\phi:U\to\mathbb R^k\times(-a,a)^{n-k}$ onto the indicated product, with $\phi(x)=(0,0)$, such that for all $y,z\in U$,

$$
(y,z)\in R\quad\Longleftrightarrow\quad
\operatorname{pr}_2\phi(y)=\operatorname{pr}_2\phi(z).
$$

Thus a whole class meeting $U$ cuts out just one plaque, the inverse image of one slice $\mathbb R^k\times\{b\}$. Here and below a product of zero coordinate intervals is a point.

## Depends on

- [Equivalence relation](../../../../../Order/ordered-sets/equivalence-relation.md)
- [Manifold of smoothness class n](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Submersions](submersion/submersion.md)
- [Atlas of a charted space](../../charts-atlases-and-structure-groupoids/charted-space/atlas-of-a-charted-space.md)

## Proof depends on

- [Local first integrals of an involutive distribution](local-first-integrals.md), for the local foliation coordinates
- [Invariance Of Domain manifold](../../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-manifold.md), for openness of the equal-dimensional same-plaque relation

## Expansion

- Obtain the rank-$k$ foliation by connected components of classes. Identify the tangent distribution from the fibres of the first projection along the diagonal and verify the integrability hypotheses.
- In a foliation chart check that the pairs on the same plaque form an open subset of $R$. Control different plaques of one class as the transverse box shrinks about the chosen point.

## Sources

- J. Kubarski, [*Some generalization of Godement’s theorem on division*](https://www.dml.cz/bitstream/handle/10338.dmlcz/701415/WSGP_07-1987-1_13.pdf), *Rend. Circ. Mat. Palermo*, Ser. II, Suppl. 16 (1987), pp. 119–124, Theorem 1, p. 119, proof of Theorem 2, pp. 121–122, and proof of Theorem 1, pp. 122–123, especially conditions (i)–(iii) on p. 123.
