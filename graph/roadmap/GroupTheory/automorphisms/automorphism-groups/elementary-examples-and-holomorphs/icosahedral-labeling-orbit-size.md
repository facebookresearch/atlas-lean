# Orbits of antipodal icosahedron labelings have size sixty

Fix a regular icosahedron $K$, let $G$ be its group of Euclidean symmetries including reflections, and set $X=\{1,2,3,4,5,6\}$. Let $L$ be the set of bijections from the six antipodal vertex pairs of $K$ to $X$. For $g\in G$, $\ell\in L$, and an antipodal vertex pair $A$, define the induced action by $(g\cdot\ell)(A)=\ell(g^{-1}A)$. Then $|L|=720$, and every $G$-orbit in $L$ has exactly sixty elements.

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)

## Proof depends on

- [Neighbor cycles classify antipodally labeled icosahedra](icosahedral-neighbor-cycle-bijection.md)

## Proof

There are $6!=720$ bijections in $L$. By the neighbor-cycle bijection, the $G$-orbits are indexed by undirected five-cycles on $X\setminus\{6\}$. Each such cycle arises from ten lists of the five labels, since there are five choices of starting label and two directions. Thus there are $5!/10=12$ orbits.

Permutations of $X$ act transitively on $L$ by postcomposition, and this commutes with the action of $G$, which acts by precomposition with the inverse permutation on vertex pairs. A label permutation sending one labeling to another therefore induces a bijection between their $G$-orbits. All twelve orbits have equal size, namely $720/12=60$.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of $S_6$, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3, p. 2 of the linked 2007 preprint, gives the labeling count up to rotations and reflections and the neighbor-cycle construction.

## Remarks

The linked 2007 preprint is an earlier version of the 2008 journal article. The equal-orbit-size argument fills in the count without assuming that the full symmetry group acts freely.
