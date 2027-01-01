# Counting separating hyperplanes in the cubical graph metric

Let $X$ be a finite-dimensional $\mathrm{CAT}(0)$ cube complex and let $u,v$ be vertices. With each edge of the $1$-skeleton assigned length one, the graph distance is

$$
d_{X^{(1)}}(u,v)=\bigl|\{H:H\text{ is a hyperplane of }X\text{ separating }u\text{ and }v\}\bigr|.
$$

A combinatorial edge path is a geodesic if and only if it crosses no hyperplane twice. Crossings count traversals, including a second traversal of the same edge. For an infinite path the test applies to every finite subpath.

## Depends on

- [Hyperplanes and halfspaces in CAT(0) cube complexes](hyperplanes-and-halfspaces-in-cat0-cube-complexes.md): use the geometric realization of the edge class.
- [Weighted length of a walk](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-length.md): count edge traversals with multiplicity.

## Proof depends on

- [A hyperplane separates two convex halfspaces](convex-components-of-a-hyperplane-complement.md): each separating hyperplane must be crossed by every path between the vertices.
- [The convex product carrier of a hyperplane](convex-product-carrier.md): a dual edge joins the opposite sides, so a single crossing separates the endpoints.
- [Hyperplanes crossed by a shortest edge path](hyperplanes-crossed-by-a-shortest-edge-path.md): identify the hyperplanes crossed by a shortest path without repetitions.

## Sources

- G. Niblo and L. Reeves, [*Groups acting on CAT(0) cube complexes*](https://msp.org/gt/1997/1-1/gt-v1-n1-p01-p.pdf), Geometry & Topology 1 (1997), §3, p. 5, the distance formula.
- A. Genevois, [*Contracting isometries of CAT(0) cube complexes and acylindrical hyperbolicity of diagram groups*](https://msp.org/agt/2020/20-1/agt-v20-n1-p03-p.pdf), Algebraic & Geometric Topology 20 (2020), §2, p. 57, before Theorem 2.4.
- D. Farley, [*The action of Thompson’s group on a CAT(0) boundary*](https://ems.press/content/serial-article-files/29498), Groups, Geometry, and Dynamics 2 (2008), Theorem 2.5(3), p. 191, for the crossings of any geodesic segment.
- M. F. Hagen, [*The simplicial boundary of a CAT(0) cube complex*](https://msp.org/agt/2013/13-3/agt-v13-n3-p03-s.pdf), Algebraic & Geometric Topology 13 (2013), §1.1.3, pp. 1306–1307, for the path criterion in the countable setting of §1.1.1, p. 1305.
