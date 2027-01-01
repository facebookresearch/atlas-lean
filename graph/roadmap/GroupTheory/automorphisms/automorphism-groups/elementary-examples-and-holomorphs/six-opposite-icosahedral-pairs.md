# The twelve antipodally labeled icosahedra form six opposite pairs

Fix a regular icosahedron $K$ and let $X=\{1,2,3,4,5,6\}$. Let $\mathcal I$ be the set of bijective labelings of the six antipodal vertex pairs of $K$ by $X$, modulo the symmetries of $K$, allowing rotations and reflections. For $I\in\mathcal I$, write $F(I)$ for the set of unordered label triples on its faces. Two classes are opposite if their face-label triple sets are disjoint. Let $\mathcal P$ be the set of unordered pairs of distinct opposite classes.

Then $\mathcal I$ has twelve elements, every element has exactly one opposite distinct from itself, and $\mathcal P$ partitions $\mathcal I$ into six two-element sets.

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Opposite antipodally labeled icosahedra](opposite-antipodally-labeled-icosahedra.md)

## Proof depends on

- [Orbits of antipodal icosahedron labelings have size sixty](icosahedral-labeling-orbit-size.md)
- [Neighbor cycles classify antipodally labeled icosahedra](icosahedral-neighbor-cycle-bijection.md)
- [Face-label triples are determined by the neighbor cycle](icosahedral-complementary-face-triples.md)

## Proof

There are $6!=720$ labelings of the fixed solid before quotienting. Every symmetry orbit has size $60$, so $|\mathcal I|=12$.

Fix $I\in\mathcal I$ and let $C$ be its neighbor cycle on $Y=X\setminus\{6\}$. The graph on $Y$ consisting of the edges absent from $C$ is also a five-cycle: if $a_0,a_1,a_2,a_3,a_4$ is an order around $C$, the complementary cycle has order $a_0,a_2,a_4,a_1,a_3$. By the neighbor-cycle bijection, this complementary cycle is realized by exactly one class $J\in\mathcal I$. The face-triple criterion shows that replacing $C$ by its complementary cycle reverses membership in the face-label set for every three-element subset of $X$, whether or not it contains $6$. Thus $I$ and $J$ are opposite.

Each face-label set has ten elements out of twenty possible triples. If a class is opposite to $I$, its face-label set must therefore be the full complement of $F(I)$. The triples in that complement containing $6$ determine its neighbor cycle, so the class must be $J$. Since $F(I)$ is nonempty, $J\ne I$. Taking the unique opposite is a fixed-point-free involution because disjointness is symmetric. Its six orbits are exactly the pairs in $\mathcal P$.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of $S_6$, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3, p. 2 of the linked 2007 preprint, states the counts and defines opposition by disjoint face triples.

## Remarks

The linked 2007 preprint is an earlier version of the 2008 journal article. The proof above supplies the counting and uniqueness arguments for the assertions in §1.3.
