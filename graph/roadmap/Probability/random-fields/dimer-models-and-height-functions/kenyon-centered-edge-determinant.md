# Determinant of centered domino edge indicators

Colour the unit lattice squares as a checkerboard with the square centred at the origin white; a black square has type $B_1$ or $B_0$ according as its centre is $(0,1)$ or $(1,0)$ modulo $2$. A polyomino is a finite union of these squares bounded by disjoint simple closed lattice paths. A Temperleyan polyomino is obtained from a polyomino whose corner squares, those at its convex and concave corners containing the bisector of the interior angle, are all of type $B_1$: remove one black square adjacent to its outer boundary, and at each inner boundary component add one black square adjacent to that boundary and bordering a single square of the polyomino. Its interior dual graph has a vertex for each square and an edge for each pair of squares sharing a side, and its domino tilings correspond to the perfect matchings of that graph. Let $P$ be a Temperleyan polyomino admitting a domino tiling, and give its tilings the uniform law. Let $A$ be Kenyon’s bipartite Kasteleyn matrix on the interior dual graph of $P$. Write $a(w,b)$ for its edge weight on a white–black edge $(w,b)$. The paper uses $1,i,-1,-i$ for steps from white to black to the east, north, west and south, respectively. Write $C(w,b)=(A^{-1})_{b,w}$ for the coupling function in white–black argument order. Let $e_j=(w_j,b_j)$, $1\le j\le n$, be pairwise vertex-disjoint edges of that graph, where $n\ge1$, and let $I_j$ be the indicator of $e_j$ occurring in the tiling. Define the $n\times n$ matrix $M$ by $M_{jj}=0$ and $M_{ij}=C(w_i,b_j)$ for $i\ne j$. Then

$$
\mathbb E\!\left[\prod_{j=1}^n(I_j-\mathbb EI_j)\right]
=\left(\prod_{j=1}^n a(w_j,b_j)\right)\det M.
$$

## Depends on

- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §2.1, within pp. 762–764 (polyominos, the square types, Temperleyan polyominos and the interior dual graph); §3.3, pp. 767–768 (edge weights); §4, Theorem 7 and the convention following it, p. 768 (the coupling function and local probabilities); §6.1, Lemma 21, p. 785, for the centered formula with zero diagonal.
