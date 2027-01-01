# A shortest path splits into almost straight arcs

For $\varepsilon > 0$, a curve $\gamma \colon [a, b] \to \mathbb R^3$ is *$\varepsilon$-straight* if $(1 - \varepsilon) \cdot \operatorname{length} \gamma \le |\gamma(b) - \gamma(a)|$.

**Lemma (Lebedeva and Petrunin).** Let $\varepsilon > 0$ and let $n$ be a positive integer with $n \varepsilon > 2$. Then every minimizing geodesic $\gamma \colon [0, \ell] \to \Sigma$ of a [convex surface](convex-surfaces-and-their-convergence.md) $\Sigma \subset \mathbb R^3$ can be cut into $n$ arcs that are $\varepsilon$-straight: there are $0 = t_0 \le t_1 \le \dots \le t_n = \ell$ such that $\gamma|_{[t_{i-1}, t_i]}$ is $\varepsilon$-straight for $i = 1, \dots, n$.

The page assumes that an arc of the subdivision may reduce to a point.

## Remarks

The source's claims beyond the statement above. With $\varepsilon = 1/2$ the lemma gives $\operatorname{diam} \gamma \ge \ell/10$ for a unit-speed minimizing geodesic $\gamma \colon [0, \ell] \to \Sigma$ (Corollary 5.2, p. 8).

## Expansion

Pages needed: that a minimizing geodesic of a convex surface between two points at which outer unit normals make an angle at most $2\vartheta$, where $1 - \cos\vartheta = \varepsilon$, is $\varepsilon$-straight, which the proof states without argument; the choice of outer unit normals at the subdivision points with pairwise angles at least $2\vartheta$; and the area $2\pi\varepsilon$ of a spherical cap of angular radius $\vartheta$ on the unit sphere.

## Depends on

- [Convex surfaces and their convergence](convex-surfaces-and-their-convergence.md)

## Proof depends on

None.

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. 29 (2018), no. 1, 139–153, doi:[10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485) (not read; unverified); read in arXiv:1511.07911v3, whose numbering and pages are used, <https://arxiv.org/abs/1511.07911v3>: §5, the definition of $\varepsilon$-straight curves and Lemma 5.1, p. 7, with its proof, pp. 7–8; Corollary 5.2, p. 8.
