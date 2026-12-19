# Smooth changes of transverse quotient coordinates

Let $V$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $0\le k\le n$ be an integer. Suppose an equivalence relation $R\subseteq V\times V$ is an embedded smooth submanifold of dimension $n+k$ and $(x,y)\mapsto x$ is a submersion from $R$ to $V$. Write $q:V\to V/R$ for the class map and give $V/R$ the quotient topology.

Take charts $\phi:U\to\mathbb R^k\times B$ and $\psi:W\to\mathbb R^k\times C$ onto the products, with $B=(-a,a)^{n-k}$, $C=(-b,b)^{n-k}$ and $a,b>0$. In each chart suppose that equality of the second coordinates is equivalent to membership of the pair in $R$. Let $\bar\phi$ and $\bar\psi$ denote the induced homeomorphisms on $q(U)$ and $q(W)$, respectively, taking a class to that second coordinate.

For $O=q(U)\cap q(W)\ne\varnothing$, the map

$$
\bar\psi\circ\bar\phi^{-1}:\bar\phi(O)\longrightarrow\bar\psi(O)
$$

is smooth. The overlap is measured in the quotient, not by requiring a common representative in $U\cap W$.

## Depends on

- [A transverse coordinate on the quotient](transverse-coordinate-on-the-quotient.md)
- [Equivalence relation](../../../../../Order/ordered-sets/equivalence-relation.md)
- [Manifold of smoothness class n](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Submersions](submersion/submersion.md)
- [Atlas of a charted space](../../charts-atlases-and-structure-groupoids/charted-space/atlas-of-a-charted-space.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Coinduced topology and the quotient topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)
- [Groupoid of C^n coordinate changes](../../smooth-structures/smooth-manifold/groupoid-of-cn-coordinate-changes.md)

## Proof depends on

- [Exists cont MDiff On section](exists-cont-mdiff-on-section.md)
- [Composition of submersions](submersion-comp.md)
- [Cont MDiff iff cont MDiff comp of forall is Submersion At](cont-mdiff-iff-cont-mdiff-comp-of-forall.md)
- [Chain rule for the derivative](../../derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Surjective mfderiv of section](surjective-mfderiv-of-section.md)
- [Surjective differential gives a submersion between finite-dimensional manifolds](submersion-at-of-surjective-mfderiv.md)

## Expansion

- Set $D=q^{-1}(O)$ and $R_U=R\cap((U\cap D)\times D)$. Check the submersion properties of the restricted projections $p_1:R_U\to U\cap D$ and $p_2:R_U\to D$ and surjectivity of $p_2$.
- For $F=\bar\phi\circ q$ on $D$, descend smoothness from $F\circ p_2=(\operatorname{pr}_2\circ\phi)\circ p_1$. Use the chain rule to check surjectivity of $dF$ at each point of $D$ and the finite-dimensional criterion to obtain a submersion.
- Repeat for $\bar\psi\circ q$ using $W$. Descend smoothness of the transition along $F:D\to\bar\phi(O)$.

## Sources

- J. Kubarski, [*Some generalization of Godement’s theorem on division*](https://www.dml.cz/bitstream/handle/10338.dmlcz/701415/WSGP_07-1987-1_13.pdf), *Rend. Circ. Mat. Palermo*, Ser. II, Suppl. 16 (1987), pp. 119–124, Theorem 1, p. 119, and the end of its proof, p. 124, diagram (**) and the final transition diagram.
