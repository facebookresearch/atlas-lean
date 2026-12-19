# Which ends carry genus?

A ray of tori and two perforated planes joined by tubes look quite different. Yet as surfaces they are homeomorphic. To see why, go outside a compact piece and ask two questions: which directions to infinity remain connected, and how much genus can still be found in each direction?

For a connected orientable Hausdorff second-countable surface, its genus is the supremum of the genera of its compact connected subsurfaces. To describe its ends, choose compact cores increasing into one another’s interiors and exhausting the surface. Outside each core keep the components with **noncompact closure in the surface**. The bonding map sends a later component to the earlier one containing it. An end chooses one component at each stage, compatibly with those maps. Fixing the choice at one stage gives a clopen basic set of ends: the choice also fixes the whole earlier prefix. Every compact set lies in one of the cores, so this calculation sees all directions to infinity.

Mark an end if its every basic component contains compact subsurfaces of arbitrarily large genus. These are the ends accumulated by genus; an end with a neighbourhood that embeds in the plane is unmarked. The classification of Kerékjártó and Richards, in the form stated by Aramayona and Vlamis, applies to connected, orientable, Hausdorff, second-countable surfaces with compact, possibly empty boundary. They are homeomorphic exactly when their genera and numbers of boundary circles agree and **one homeomorphism of their end spaces carries the marked subset onto the marked subset**. We apply the criterion; all four surfaces below have empty boundary.

## Following a chain or a branch

Use a ray, a two-sided line or a rooted full binary tree as the gluing pattern. At a vertex of degree $d$ take a torus with $d$ open discs removed, one cuff per incident edge. Glue the cuffs for each edge with opposite boundary orientations. Every cuff is paired, and there is no point at infinity. Collars give surface charts at the seams; the countable gluing is locally finite. For a finite connected subtree with $v$ vertices and $q$ outgoing edges, the corresponding compact core has $q$ frontier circles and genus $v$. Indeed a vertex contributes $-d$ to the Euler characteristic, and gluing along circles subtracts zero. The sum of the degrees in the subtree, counted in the whole tree, is $2(v-1)+q$. Thus the core has Euler characteristic $2-2v-q$, the compact orientable formula for $v$ handles and $q$ cuffs.

On the ray, removing the first $n$ blocks leaves just the forward chain. On the line, removing the blocks from $-n$ through $n$ leaves two tails, and the bonding maps preserve their signs. The end spaces are therefore a point and a discrete pair. On the binary tree, remove the blocks indexed by words of length less than $n$, for $n$ positive. The remaining components are indexed by words of length $n$; going back one level erases the last bit. Coherent choices are exactly infinite binary strings. Under this correspondence the component for a word gives exactly its prefix cylinder. Since these cylinders form a basis in the product of discrete two-point spaces, the identification is a homeomorphism with Cantor space, not just a count of ends. Each tail or descendant component contains finite paths of whole blocks arbitrarily far from its incoming seam and of arbitrarily large length. The finite-core calculation marks **every** end in all three examples.

## Two sheets, one direction to infinity

In each of two planes remove the open discs of radius $1/5$ centred at the integer lattice points. Join corresponding rims by annuli, orienting the sheets oppositely. The holes are locally finite and every rim is used. Over the closed square $[-n-1/2,n+1/2]^2$ take both punctured squares and all the tubes they enclose. These compact cores exhaust the surface. With $m=(2n+1)^2$ paired holes, the core is connected, has two outer circles, and has Euler characteristic $2(1-m)$: each sheet contributes $1-m$ and the annuli contribute zero. Its genus is $m-1$; the first tube joins the sheets rather than adding a handle.

The two outer circles do **not** give two complementary components. On either exterior sheet a path can detour along the rims of the finitely many holes it meets, and a tube outside the square still connects the two sheets. Thus at every stage the whole exterior is one component with noncompact closure. Far inside this exterior take a closed rectangle with half-integer sides enclosing exactly $k$ consecutive lattice points on a distant row. Its two perforated copies and their tubes give a compact subsurface of genus $k-1$ by the same count. No matter which core was removed, $k$ can be arbitrarily large. The end space is a singleton and its point is marked.

The ray and the joined planes now have the same marked singleton, infinite total genus and no boundary. The classification gives an intrinsic homeomorphism. It does not identify the displayed exhaustions: the layer between successive square cores has four boundary circles, not the two of an interior ray block. Neither the two-ended line nor the Cantor-ended tree can be homeomorphic to this surface or to each other.

## Keeping the ends but changing the mark

In the line model keep the tori at the nonnegative indices but replace each negative block by an annulus. The two complementary tails persist, and the positive tail still has infinite genus. The negative tail is an open annulus: matching circle coordinates along successive annuli identifies it with a circle times an open ray. It is planar. This chain and the all-torus line both have two discrete ends, infinite genus and empty boundary, but a homeomorphism of the end spaces cannot take one marked point onto two. Total genus alone does not say where the handles go.

## Expansion

- For the boundaryless torus chains on a ray and a line, show that finite interval cores give respectively one and two coherent tails, each marked by unbounded compact genus.
- For the rooted full binary tree of torus blocks, identify the end space with binary sequences by a homeomorphism taking component neighbourhoods to prefix cylinders, and show the marked set is the entire space.
- For the lattice-joined planes, prove the square core with $m$ pairs of holes has genus $m-1$ and two frontier circles but one exterior of infinite genus; deduce from marked classification that the surface is homeomorphic to the torus ray.
- For the two-sided chain of annuli at negative indices and torus blocks at nonnegative indices, compute the marked subset of its two ends and rule out a homeomorphism with the all-torus line despite equal genus and boundary count.

## Depends on

- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Classification of compact surfaces](classification-of-surfaces.md) gives the compact models only. For the finite cores, use compact connected orientable triangulated surfaces with boundary: in the orientable normal form the genus and number of contours determine the Euler characteristic (Gallier–Xu, §6.2). The infinite-surface comparison instead uses the marked-pair theorem stated above.
- [Computing the end space from a compact exhaustion](ends-from-compact-exhaustion.md) justifies computing the full end space from the chosen cores.

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=39), ENS, 2006–2007, E.23, pp. 39–40; [solution sketch, pp. 49–51](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=49). The ray–plane homeomorphism is the conclusion of the printed sketch; here it follows from classification after computing both marked pairs.
- Frédéric Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=132), ENS, 2008–2009, §4.5, pp. 132–136. Proposition 4.23 concerns existence of an exhaustion; the inverse limit and its neighbourhoods are described around Proposition 4.24. E.52 concerns the ends of the binary **graph**.
- Jean Gallier and Dianna Xu, [*A Guide to the Classification Theorem for Compact Surfaces*](https://www.cis.upenn.edu/~jean/surfclassif-root.pdf#page=99), 8 January 2025, §6.2, pp. 88–90, and §6.3, Theorem 6.1, p. 96: finite orientable normal forms, contours and the compact triangulated classification.
- Javier Aramayona and Nicholas G. Vlamis, [*Big mapping class groups: an overview*](https://arxiv.org/pdf/2003.07950v2#page=3), arXiv:2003.07950v2, §§2.1–2.1.1, pp. 3–5, especially Theorem 2.2, p. 4, for the classification by genus, boundary count and the pair of end spaces.
