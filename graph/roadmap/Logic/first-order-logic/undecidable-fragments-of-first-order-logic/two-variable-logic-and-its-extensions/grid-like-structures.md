# Grid-like structures

A structure with two binary relations $H$ and $V$ is grid-like when the grid of horizontal and vertical successors on $\mathbb N \times \mathbb N$ maps homomorphically into it, if the structure is infinite, or some square torus grid does, if it is finite.

Structures have nonempty domains, as usual in first-order logic. Consider structures $\mathcal G = (G, H, V)$ with two binary relations $H$ and $V$ on a set $G$. The *canonical grid* on $\mathbb Z \times \mathbb Z$ is $\mathcal G_{\mathbb Z} = (\mathbb Z^2, H, V)$ with

$$
H = \{((p, q), (p + 1, q)) : p, q \in \mathbb Z\}, \qquad V = \{((p, q), (p, q + 1)) : p, q \in \mathbb Z\},
$$

$\mathcal G_{\mathbb N}$ is its restriction to $\mathbb N \times \mathbb N$, where $\mathbb N = \{0, 1, 2, \dots\}$, and for an integer $m \ge 1$, $\mathcal G_m$ is the $m \times m$ [torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md). For structures $\mathcal A = (A, H_{\mathcal A}, V_{\mathcal A})$ and $\mathcal B = (B, H_{\mathcal B}, V_{\mathcal B})$ of this kind, $\mathcal A$ is *homomorphically embeddable* into $\mathcal B$ if there is a map $\pi \colon A \to B$, not necessarily injective, such that for all $v, v' \in A$, $(v, v') \in H_{\mathcal A}$ implies $(\pi(v), \pi(v')) \in H_{\mathcal B}$ and $(v, v') \in V_{\mathcal A}$ implies $(\pi(v), \pi(v')) \in V_{\mathcal B}$.

A structure $\mathcal G = (G, H, V)$ is *grid-like* if either $G$ is infinite and $\mathcal G_{\mathbb N}$ is homomorphically embeddable into $\mathcal G$, or $G$ is finite and $\mathcal G_m$ is homomorphically embeddable into $\mathcal G$ for some integer $m \ge 1$, which is the notion of [grid-like finite structures](../local-first-order-logic-with-data/undecidability-with-two-data-values/grid-like-bi-binary-structures.md). A structure with further symbols is grid-like when the structure formed by its domain and its relations $H$ and $V$ is.

## Depends on

- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)

## Proof depends on

None.

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Section 2.1, the grids $\mathcal G_{\mathbb Z}$, $\mathcal G_{\mathbb N}$ and $\mathcal G_m$, homomorphic embeddability and Definition 1 (p. 339).
- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, doi:[10.2307/2695037](https://doi.org/10.2307/2695037); read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), whose numbering and pages are used here: Section 2.2 and Definition 2.2(a) (p. 8 of the copy).
