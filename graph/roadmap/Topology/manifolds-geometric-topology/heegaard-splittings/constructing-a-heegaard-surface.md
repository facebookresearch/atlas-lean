# Constructing a Heegaard surface

Let $M$ be a nonempty, connected, orientable three-manifold, Hausdorff and second countable, compact and without boundary. A Heegaard surface in $M$ is an embedded closed connected surface whose two complementary components have closures homeomorphic to the standard orientable handlebody $H_g$ of the same genus $g$, with the surface as their whole common boundary. Think of a thickened graph on one side. What graph could fill in the *other* side? A triangulation supplies both graphs at once.

### What a tube contributes

Make $H_g$ from one ball by adding $g$ solid tubes, each along two disjoint boundary discs, with the orientations agreeing across the attachments. In a regular neighbourhood of a tame finite graph there is instead one ball at each vertex and one tube along each edge. If the graph is connected, choose a spanning tree. Two balls joined by one tube on collared end discs make a ball: straighten the discs to the ends of a cylinder with a cap at each end. Working inwards from the leaves turns the whole tree neighbourhood into one ball. The unused feet are still disjoint discs on its boundary sphere. Match them to the standard feet by a homeomorphism of the sphere (match the punctured spheres and fill the discs), and extend over the ball by coning. Orientability fixes the relative signs of the two ends of each tube; changes of disc parametrisation of the same sign are isotopic and extend along the tube. Thus the remaining $E-V+1$ tubes give precisely $H_{E-V+1}$. Each replaces two boundary discs by an annulus, so the boundary stays connected and gains one genus. This is an argument about the neighbourhood, not just its homotopy type: even a punctured $S^1\times S^2$ has infinite cyclic fundamental group, but its boundary is a sphere rather than a torus.

### Where the two sides meet

In a finite combinatorial triangulation of $M$, let $A$ be the edge graph. Put a vertex in each tetrahedron and join neighbouring vertices across the centres of their shared triangular faces to form the dual graph $B$. The first graph is connected because all vertices of a simplex are joined by edges. For the second, a path between tetrahedron interiors can be perturbed off the edges and vertices to cross a succession of face interiors. Each face has two incident tetrahedra.

In the barycentric subdivision, colour the centres of vertices and edges low, and the centres of faces and tetrahedra high. Give them heights zero and one respectively, and interpolate affinely. The extreme level sets are exactly $A$ and $B$, with bivalent subdivision vertices. A small tetrahedron of the subdivision is a complete flag: its low edge faces its high edge across a quadrilateral at height $1/2$. At an intermediate height $t$, divide the low barycentric weights by $1-t$ and the high weights by $t$. The resulting points $u,v$ on the two edges recover the original point as $(1-t)u+tv$. Keeping $u,v$ fixed and varying $t$ gives a product of the middle level with the open unit interval. On a shared face the absent weights are zero, so these products agree there. This is a single collar on the manifold, not a separate choice of frontier for each graph.

To identify the upper half, look inside one original tetrahedron. It is a cone from its high centre over its boundary. Along each such radius the upper half is an initial segment of positive, continuously varying length, hence a ball. On each triangular face it occupies a disc about the face centre, since every point on the face perimeter is low. Across the triangulation these balls are joined on disjoint face discs. Inserting collars at the gluings exhibits one tube per dual edge. For the lower half, use the dual blocks instead: the block of an original vertex is a ball, the cone from that vertex on its subdivided sphere link. Each shared block face, dual to an edge, is a disc (the cone on the subdivided circle link of the edge). Along the vertex radii the lower half is again a ball by the same initial-segment argument. On a shared block face it is the disc about the low edge centre bounded at half height: the perimeter is all high. The gluings are now exactly those of $A$. This block description uses manifold links; an arbitrary wild embedding or an abstract graph retraction does not give it.

The balls and tubes identify *both* halves with standard handlebodies. Their common frontier is locally flat and two-sided by the collar. The boundary orientations induced by the two outward normals are opposite. If $f_i$ counts the original $i$-simplices, counting tubes on either side of this same surface gives

$$
g=f_1-f_0+1=f_2-f_3+1.
$$

Moise's triangulation theorem supplies the combinatorial triangulation in dimension three; compactness makes it finite. Thus a splitting exists before we minimise over splittings. The count bounds that minimum **from above**. For the boundary of a 4-simplex the counts are $5,10,10,5$, giving genus six. Yet this manifold is $S^3$, and its two hemispheres give a splitting of genus zero.

### The same question at a Morse cut

In the smooth case take a Morse function with all index-zero and index-one points below a regular value $a$ and all index-two and index-three points above it. Write $c_i$ for the number of points of index $i$. Compact regular bands are collars by gradient flow. On crossing a critical level, the geometric handle theorem attaches $D^i\times D^{3-i}$ along $\partial D^i\times D^{3-i}$, before any retraction to a cell. For coincident values use disjoint local handles, or separate the values by small local perturbations away from the cut.

Below $a$, a minimum starts a ball and an index-one point attaches a tube. On two different components a tube joins their handlebodies by a boundary connected sum; on one component it adds one ordinary handle. Indeed the feet can be slid in the connected boundary of each handlebody to unused discs on its ball, using a collar. Later, a two-handle attaches along a connected annulus and a three-handle along a sphere: neither joins different components. As the final manifold is connected, exactly $c_0-1$ tubes joined components below the cut. Its sublevel is therefore a handlebody of genus $1-c_0+c_1$. Looking downwards for $-f$ proves that the *other* side is a handlebody of genus $1-c_3+c_2$. The entire boundary on either side is the same regular level, so these numbers agree and the level is connected. The conclusion concerns the sublevel and superlevel, not a homeomorphism of the closed manifold to a handlebody. A Morse chart is local; lowering a minimum by a bump supported in a small chart does not order arbitrary handles. An index-separated function is data for this argument. To obtain one starting from an arbitrary Morse presentation requires a separate handle-rearrangement theorem.

### When the bound is sharp

The boundary of $H_g$ carries its free group: for each tube take a path along its side and return on the punctured boundary sphere, obtaining a loop about the corresponding graph cycle. Enlarge each half of a splitting a little into the collar. Van Kampen gives the pushout of the two handlebody groups along the surface group; the maps out of the surface group are surjections, not necessarily injections (a meridian bounds a disc in its handlebody). Either handlebody group therefore generates the pushout. After abelianisation, the free rank of $H_1(M;\mathbb Z)$ is at most the genus of *every* splitting.

On $T^3=(\mathbb R/\mathbb Z)^3$ take $f(x)=-\sum_{j=1}^3\cos(2\pi x_j)$. A critical coordinate is zero or one half; the diagonal Hessian has a negative entry precisely at a half. With $k$ halves the critical value is $-3+2k$ and the index is $k$. The counts $1,3,3,1$ give genus three at level zero. Since $H_1(T^3;\mathbb Z)$ has free rank three, this surface *does* attain the least genus. Neither example asserts general equality with group rank, or that the PL and Morse constructions give isotopic surfaces.

## Expansion

- Identify the orientable regular neighbourhood of a connected tame finite graph with the standard handlebody of genus $E-V+1$.
- For a finite combinatorial triangulation of a closed connected orientable three-manifold, construct complementary primal and dual graph neighbourhoods with bicollared common frontier of genus $f_1-f_0+1=f_2-f_3+1$.
- For a closed connected orientable smooth three-manifold with a regular cut separating Morse indices zero and one from two and three, identify the two closed sides with handlebodies of genus $1-c_0+c_1=1-c_3+c_2$.
- Deduce existence for every nonempty closed connected orientable topological three-manifold and bound its least Heegaard genus by $f_1-f_0+1$ for each finite combinatorial triangulation.

## Depends on

- [The closed three-manifold input](../linearity-of-3-manifold-groups/closed3-manifold.md), with orientability required here.
- [Triangulability](../triangulation-conjecture/triangulable.md); the construction uses a particular triangulation with manifold links.
- [The Morse condition](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/morse-theory/is-morse-function.md), with the cut hypothesis above.

## Proof depends on

- [Local quadratic form at a nondegenerate critical point](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md), used in a coordinate chart for the handle argument.

## Sources

- Martin Scharlemann, [*Heegaard splittings of compact 3-manifolds*](https://arxiv.org/pdf/math/0007144v1#page=3), §2.1, p. 3 and Fig. 1 (complementary graph neighbourhoods, invoking Moise); §§2.3–2.4, pp. 4–7 (handles and Morse levels).
- Frédéric Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26: [2024 final, I(1)–(7), pp. 375–376](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=375) and [partial solution, pp. 419–421](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=419). Part (5) counts handles of the lower side; the key does not work out general reordering in (6) or finish (7). The geometric attachment is in the [proof of Theorem 6.21, p. 243](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=243), before the homotopy conclusion.
- Tau Ceti, [Geometric topology roadmap, §9.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L7563-L7584), existence from the dual graph; [§11.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L7788-L7797), the separate triangulation input.
