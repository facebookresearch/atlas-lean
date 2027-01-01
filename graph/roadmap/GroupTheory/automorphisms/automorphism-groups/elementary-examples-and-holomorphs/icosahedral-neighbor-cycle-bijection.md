# Neighbor cycles classify antipodally labeled icosahedra

Fix a regular icosahedron $K$. Consider the bijective labelings of its six antipodal vertex pairs by $X=\{1,2,3,4,5,6\}$, up to the symmetries of $K$ including reflections. Put $Y=X\setminus\{6\}$. For a labeling class $I$, let $C(I)$ be the undirected cycle on $Y$ obtained by recording the labels of the five neighbors of a vertex labeled $6$ in their cyclic order around that vertex. Here a neighbor shares an edge with the vertex, and a cycle is specified by its unordered edges, with no starting point or orientation. This construction is well-defined and is a bijection from labeling classes to undirected five-cycles on $Y$.

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)

## Proof depends on

- [A cyclic vertex model of the regular icosahedron](icosahedral-cyclic-vertex-model.md)

## Proof

Identify $K$ with the coordinate model by a similarity; this conjugates symmetry groups and preserves vertex and face incidences. At a vertex $p$ labeled $6$, the cyclic vertex model identifies the five neighbors as the vertices $u_i$ in that lemma. The induced edges among them are exactly the consecutive pairs in the given cyclic order, and each of the other five antipodal pairs contributes one neighbor. Central inversion sends the cycle of neighbors of $p$ to that of $-p$ and preserves all labels. Every symmetry taking one labeling to another also preserves the edges of the neighbor cycle. Thus the cycle on labels is well-defined.

Any five-cycle on $Y$ is realized by assigning its labels successively to the five neighbors of $p$, giving each antipode the same label and labeling $p,-p$ by $6$.

For injectivity, take two labelings with the same cycle and choose one vertex labeled $6$ in each. Match these vertices to each other and match their five neighbors by label; extend this correspondence to the antipodes. The neighbor match preserves the cycle edges, so its action on the cyclic orders is a shift or a reversal followed by a shift. The inner-product table in the cyclic vertex model shows that the resulting vertex bijection preserves all inner products: it preserves consecutive and nonconsecutive pairs of neighbors and commutes with negation. The vertex vectors span $\mathbb R^3$. Choose a basis from them and send it to its three matched vectors. The equality of their inner products makes this linear map orthogonal, and the inner products with the basis force it to send every remaining vertex to its matched vertex. It is therefore a symmetry of $K$ taking one labeling to the other.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of $S_6$, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3, p. 2 of the linked 2007 preprint, obtains a pentagon from the cyclic order of neighbors of the vertex labeled $6$.

## Remarks

The linked 2007 preprint is an earlier version of the 2008 journal article. Keeping the cycle itself rather than identifying it with its complement distinguishes a single labeling class from an unordered opposite pair.
