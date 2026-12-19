# Balanced Forman curvature of a graph edge

Balanced Forman curvature refines combinatorial Forman curvature on a simple graph by accounting for triangles and $4$-cycles with degree-balanced normalization, staying strictly above $-2$ and providing a lower bound on Lin–Lu–Yau curvature.

Let $G = (V, E)$ be a finite connected simple graph and let $\{i, j\} \in E$ be an edge with degrees $d_i = \deg(i) \ge 1$ and $d_j = \deg(j) \ge 1$. Define:

- $\#_\triangle(i, j) = |N(i) \cap N(j)|$, the number of triangles containing $\{i, j\}$;
- $S_1(i) = N(i) \setminus (N(j) \cup \{j\})$ and $S_1(j) = N(j) \setminus (N(i) \cup \{i\})$;
- $\#_\square^i(i, j) = |\{k \in S_1(i) : \exists w \in S_1(j),\; k \sim w\}|$, counting the neighbors $k$ of $i$ outside $N(j) \cup \{j\}$ adjacent to some $w \in S_1(j)$ so that $i - k - w - j - i$ is a $4$-cycle with neither diagonal $\{i, w\}$ nor $\{j, k\}$ present, and symmetrically $\#_\square^j(i, j)$;
- $\gamma_{\max}(i, j)$, the largest number of such $4$-cycles passing through any single vertex $k \in S_1(i)$ or $w \in S_1(j)$ (Topping et al., 2022, Definition 4 and Remark 10).

The *balanced Forman curvature* $\mathrm{Ric}(i, j)$ is defined to be $0$ if $\min(d_i, d_j) = 1$, and otherwise ($\min(d_i, d_j) \ge 2$):

$$\mathrm{Ric}(i, j) = \frac{2}{d_i} + \frac{2}{d_j} - 2 + 2\frac{\#_\triangle(i, j)}{\max(d_i, d_j)} + \frac{\#_\triangle(i, j)}{\min(d_i, d_j)} + \frac{(\gamma_{\max}(i, j))^{-1}}{\max(d_i, d_j)}\bigl(\#_\square^i(i, j) + \#_\square^j(i, j)\bigr),$$

where the final $4$-cycle term is taken to be $0$ whenever $\#_\square^i(i, j) + \#_\square^j(i, j) = 0$ (so $\gamma_{\max}(i, j) > 0$ whenever the fraction is evaluated). Unlike unweighted Forman curvature $4 - d_i - d_j$, balanced Forman curvature satisfies $-2 < \mathrm{Ric}(i, j) \le \kappa_{\mathrm{LLY}}(i, j)$ for every edge (Topping et al., 2022, Definition 1 and Theorem 2).

## Depends on

- [Forman–Ricci combinatorial curvature of graphs](forman-ricci-combinatorial-curvature.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Proof depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Sources

- J. Topping, F. Di Giovanni, B. P. Chamberlain, X. Dong, and M. M. Bronstein, [Understanding over-squashing and bottlenecks on graphs via curvature](https://openreview.net/forum?id=7UmjRGzp-A), *International Conference on Learning Representations (ICLR 2022)*, 2022, §2.1, Definition 1, Definition 4, Remark 10, and Theorem 2.
- R. Forman, [Bochner's method for cell complexes and combinatorial Ricci curvature](https://doi.org/10.1007/s00454-002-0743-x), *Discrete & Computational Geometry* 29 (2003), 323–374, §3.
