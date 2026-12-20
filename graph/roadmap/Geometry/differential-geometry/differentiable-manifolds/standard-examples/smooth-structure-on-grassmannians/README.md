# Smooth structure on Grassmannians

The [graph charts](graph-chart-homeomorph.md) give local coordinates on the real Grassmannian. For unoriented $k$-planes in Euclidean $\mathbb R^n$, with $0\leq k\leq n$, these charts have a concrete convergence test: the closed unit balls in the planes approach one another in Hausdorff distance. The comparison below also identifies the topology obtained by forgetting the basis of an ordered orthonormal frame.

- [Exists is Compl is Compl of finrank eq](exists-is-compl-is-compl-of-finrank-eq.md)
- [Exists is Compl span single](exists-is-compl-span-single.md)
- [Real Grassmannian](real-grassmannian.md)
- [Ext](ext.md)
- [Finrank coe](finrank-coe.md)
- [Le of nonempty](le-of-nonempty.md)
- [Is Empty of lt](is-empty-of-lt.md)
- [Model](model.md)
- [Finrank model](finrank-model.md)

## Graph charts

- [Chart Source](chart-source.md)
- [Fst On](fst-on.md)
- [Fst On injective](fst-on-injective.md)
- [Fst Equiv](fst-equiv.md)
- [Fst Equiv apply](fst-equiv-apply.md)
- [Graph Coord](graph-coord.md)
- [Graph Coord spec](graph-coord-spec.md)
- [Graph Coord eq iff](graph-coord-eq-iff.md)
- [Graph Submodule](graph-submodule.md)
- [Mem graph Submodule](mem-graph-submodule.md)
- [Graph Submodule mem chart Source](graph-submodule-mem-chart-source.md)
- [Graph Coord graph Submodule](graph-coord-graph-submodule.md)
- [Graph Submodule graph Coord](graph-submodule-graph-coord.md)
- [Graph Chart](graph-chart.md)

## Transition maps

- [Transition Denom](transition-denom.md)
- [Transition Numer](transition-numer.md)
- [Graph Submodule mem chart Source iff](graph-submodule-mem-chart-source-iff.md)
- [Graph Chart symm trans source](graph-chart-symm-trans-source.md)
- [Graph Chart symm trans eq On](graph-chart-symm-trans-eq-on.md)
- [Cont Diff On graph Chart symm trans](cont-diff-on-graph-chart-symm-trans.md)

## Charts adapted to a complement

- [Iso With Ker Fst](iso-with-ker-fst.md)
- [Fst iso With Ker Fst eq zero iff](fst-iso-with-ker-fst-eq-zero-iff.md)
- [Mem chart Source iso With Ker Fst iff](mem-chart-source-iso-with-ker-fst-iff.md)
- [Exists mem chart Source mem chart Source](exists-mem-chart-source-mem-chart-source.md)
- [Chart Iso](chart-iso.md)
- [Mem chart Source chart Iso](mem-chart-source-chart-iso.md)

## The manifold structure

- [Charted Space Core](charted-space-core.md)
- [Graph Chart Homeomorph](graph-chart-homeomorph.md)
- [Graph Chart Homeomorph to Partial Equiv](graph-chart-homeomorph-to-partial-equiv.md)
- [Chart At eq](chart-at-eq.md)
- [Graph Chart Homeomorph mem atlas](graph-chart-homeomorph-mem-atlas.md)

## Measuring the distance between planes

Write $D_F=F\cap\overline B(0,1)$. Comparing the whole planes does not work: if $x$ in one plane has positive distance from the other, the distance of $tx$ grows without bound. Instead take $d(F,W)=d_H(D_F,D_W)$, the Hausdorff distance between the two sections. They are nonempty compact sets, even for the zero plane, and each spans its plane, so this is a metric. Equivalently, take the infimum of the positive radii for which each section lies in the open neighbourhood of that radius around the other.

The [real orthogonal projectors](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/real-projection-bundle-maps/orthogonal-projector.md) are the symmetric idempotent matrices. The ones of rank $k$ correspond to the planes here: such a matrix is the orthogonal projection onto its image. For $P=P_F$ and $Q=P_W$ the correspondence is an isometry:

$$
d(F,W)=\max\{\|(I-Q)P\|,\|(I-P)Q\|\}=\|P-Q\|.
$$

The norms in this formula are Euclidean operator norms. For $x\in D_F$ the nearest point of $W$ is $Qx$, and it **still lies in the ball** since $\|Qx\|\leq\|x\|$. Thus the greatest distance from $D_F$ to $D_W$ is the supremum of $\|(I-Q)x\|$ on $D_F$. This is $\|(I-Q)P\|$, since $P$ maps the ambient unit ball onto $D_F$. Exchanging the planes gives the other directed distance. For the last equality, split the domain into $F$ and $F^\perp$. On these summands $P-Q$ acts as $I-Q$ and $-Q$, with orthogonal images in $W^\perp$ and $W$. By Pythagoras its norm is the larger restriction norm; the second is $\|Q(I-P)\|=\|(I-P)Q\|$ by transposition.

For two lines making an acute angle $\theta$, the distance is $\sin\theta$: drop the perpendicular from a unit endpoint to the other line. The [distance between subspaces used in rational approximation](../../../../../NumberTheory/diophantine-approximation/rational-approximation-of-linear-subspaces/dist-subspaces.md) starts from this sine distance and tests lines in the smaller space against the larger one. Its unequal-rank convention is different: it vanishes for a line contained in a plane, whereas the plane's unit section then contains a unit vector at distance one from the line.

## From orthonormal frames to graph charts

Write a frame as a column matrix $U$ with $U^\top U=I_k$. Left multiplication by $O(n)$ acts continuously on these matrices. Taking the first $k$ columns maps the [compact orthogonal group](../../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md) onto the frame space, since any frame completes to an orthonormal basis. Thus the action is transitive and the frames form a compact subspace of $(\mathbb R^n)^k$. The section of the plane spanned by $U$ is exactly $U\overline B_{\mathbb R^k}(0,1)$. Matching the *same* coefficient vector in two frames bounds $d(\operatorname{im}U,\operatorname{im}V)$ by $\|U-V\|$. The span map is continuous and onto; its fibres are the right $O(k)$-orbits, since orthonormal bases of the same plane differ by an orthogonal change of basis. The left action on planes is jointly continuous: orthogonal maps preserve Hausdorff distance, and replacing $g$ by $h$ moves each point of a unit section by at most $\|g-h\|$.

An orthogonal matrix fixing the standard frame is $\operatorname{diag}(I_k,B)$. Let $V$ be the span of the standard frame. If $g\in O(n)$ preserves $V$, it also preserves $V^\perp$, since $g(V^\perp)=(gV)^\perp=V^\perp$. Thus $g$ has the form $\operatorname{diag}(A,B)$ with $A\in O(k)$ and $B\in O(n-k)$. Conversely, every such block matrix preserves $V$. Both block subgroups are closed, and reading off the blocks continuously inverts their embeddings. The two orbit maps therefore give continuous bijections from $O(n)/O(n-k)$ to frames and from $O(n)/(O(k)\times O(n-k))$ to planes: in each case the fibres are exactly the cosets $gH$ of the indicated subgroup. Both sources are compact as quotients of $O(n)$, and the respective targets are Hausdorff in their product-subspace and unit-section topologies. Hence both bijections are homeomorphisms. The same argument identifies the quotient of frames by the right $O(k)$ action with the plane space.

To return to the graph charts, choose any chart splitting $L:\mathbb R^n\cong\mathbb R^k\times\mathbb R^{n-k}$ and write $LU$ in row blocks $S,T$. The span lies in this chart precisely when $S$ is invertible, an open condition on the frame. There the graph coordinate is $TS^{-1}$, continuous in $U$. The preimages of chart-open sets are therefore open in the frame space. Composing with the first-column-block map gives continuity of the orthogonal orbit map into the Hausdorff graph-chart topology as well. The same compact coset space maps homeomorphically onto this target, taking each coset to the **same plane** as in the unit-section model. Thus it is the identity on planes that matches the two topologies. At $k=0$ and $k=n$ the plane space is a point; the frame spaces are respectively the empty frame alone and $O(n)$, with $O(0)$ trivial.

## Sources

[Paulin, *Topologie, analyse et calcul différentiel*, preliminary 2008–09 version, E.93(1)–(4d), pp. 282–283](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=282) poses the unit-ball comparison; the [schème, pp. 296–297](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=296) gives indications through (4d). For the projector orbit and both homogeneous models, see [Bendokat, Zimmermann and Absil, §§2.1–2.2, Fig. 2.1 and §2.4](https://arxiv.org/pdf/2011.13699v3). The nearest-point argument identifies the metric used here; it is not a geodesic distance.
