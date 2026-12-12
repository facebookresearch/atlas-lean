# Savani–von Stengel: Lemke–Howson paths can be exponentially long

For every even dimension $d$ there is a nondegenerate $d \times d$ bimatrix game, built from dual cyclic polytopes, with a unique Nash equilibrium, on which the Lemke–Howson path for every choice of the missing label has length exponential in $d$; the longest paths follow every third Fibonacci number.

**Theorem (Savani and von Stengel, 2006).** For every even $d = 2n \ge 2$ there is a nondegenerate $d \times d$ bimatrix game $\Gamma(d, d)$, whose best-response polytopes are dual cyclic polytopes in dimension $d$ with $2d$ facets and whose payoff data have size polynomial in $d$, with the following properties. The game has a unique Nash equilibrium, which is completely mixed (Corollary 4), so every Lemke–Howson path, for every missing label $k \in \{1, \dots, 2d\}$, leads from the artificial equilibrium to it. Let $L(d, k)$ be the number of steps of the path with missing label $k$, and let $(f_j)$ be the Fibonacci numbers $f_0 = 1$, $f_1 = 2$, $f_{j+1} = f_j + f_{j-1}$. Then (equations (14)–(16) and Theorem 8)

$$
L(d, 1) = f_{3n} - 1, \qquad L(d, 2d) = f_{3n-2} + 2,
$$

every other path length is given by explicit recursions in Theorem 8, and (Corollary 9) for every $k$ the length $L(d, k)$ is at least a constant multiple of $\varphi^{3d/4}$, where $\varphi = (1 + \sqrt 5)/2$. In particular, along even dimensions, the Lemke–Howson algorithm needs a number of steps exponential in $d$ even for the best choice of the missing label.

## Expansion

The best-response polytopes $P$ and $Q$ of $\Gamma(d, d)$ are dual cyclic polytopes: the cyclic polytope with vertices on the moment curve $t \mapsto (t, t^2, \dots, t^d)$ is translated to contain the origin and dualized, and an affine transformation turns the first $d$ inequalities of $P$ and the last $d$ inequalities of $Q$ into nonnegativity constraints, the remaining inequalities defining the payoff matrices. Each vertex is encoded by a bit string of length $2d$ satisfying Gale's evenness condition, and the facet labels are chosen so that Lemke–Howson pivots become explicit manipulations of these bit strings (Lemma 3, Corollary 4; Section 3, which also notes that the game is nondegenerate and that its unique equilibrium is completely mixed).

The path with missing label $1$ and parts of the path with missing label $2d$ in dimension $d$ decompose into concatenations of paths in lower dimensions with constant bits inserted (Lemma 6, Theorem 7, equations (11)–(13)). This gives the linear recurrences $a_n = b_n + c_n$, $c_n = a_{n-1} + b_n$, $b_n = a_{n-1} + c_{n-1}$ for the path lengths, whose solution is every third Fibonacci number; Theorem 8 expresses every other path length through these, and the minimum over $k$ is of order $\varphi^{3d/4}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Dual cyclic polytopes and Gale's evenness condition for their vertices.
- The Lemke–Howson algorithm on a pair of labelled best-response polytopes of a nondegenerate game, as alternating pivots in $P \times Q$.
- The labelling of the facets of $P$ and $Q$ used for $\Gamma(d, d)$, and the induced bit-string description of the paths.
- The concatenation lemmas for paths in dimension $d$ (Lemma 6, Theorem 7) and the solution of the resulting linear recurrences.

## Depends on

- [Lemke–Howson graph of two labelled polyhedra](bimatrix-polyhedral-theory/lemke-howson-graph-of-two-labelled-polyhedra.md)

## Proof depends on

- [Lemke–Howson graph of two labelled polyhedra](bimatrix-polyhedral-theory/lemke-howson-graph-of-two-labelled-polyhedra.md)

## Sources

- Rahul Savani and Bernhard von Stengel, "Hard-to-solve bimatrix games", *Econometrica* 74(2), 2006, 397–429, [https://doi.org/10.1111/j.1468-0262.2006.00667.x](https://doi.org/10.1111/j.1468-0262.2006.00667.x) (Section 3: the construction of $\Gamma(d, d)$ from dual cyclic polytopes and the polynomial size of the game data; Corollary 4; Lemma 6; Theorem 7; equations (14)–(16); Theorem 8; Corollary 9).
