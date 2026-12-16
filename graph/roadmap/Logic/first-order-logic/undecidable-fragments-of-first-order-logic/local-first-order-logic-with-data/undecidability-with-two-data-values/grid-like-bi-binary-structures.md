# Grid-like bi-binary structures

Let $\mathcal G = (G, H, V)$ and $\mathcal G' = (G', H', V')$ be [bi-binary structures](torus-grid.md). Then $\mathcal G$ is *homomorphically embeddable* into $\mathcal G'$ if there is a map $\pi : G \to G'$, not necessarily injective, such that for all $a, a' \in G$, $(a, a') \in H$ implies $(\pi(a), \pi(a')) \in H'$ and $(a, a') \in V$ implies $(\pi(a), \pi(a')) \in V'$. A bi-binary structure $\mathcal G$ is *grid-like* if the [torus grid](torus-grid.md) $\mathcal G_m$ is homomorphically embeddable into $\mathcal G$ for some $m \ge 1$.

## Remarks

The source's claims beyond the statement above. Reducing both coordinates modulo $m$ gives a homomorphic embedding of $\mathcal G_{k \cdot m}$ into $\mathcal G_m$ (Section 3.2.1, p. 1:23).

## Depends on

- [The torus grid](torus-grid.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1 (p. 1:23).
- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, <https://doi.org/10.2307/2695037>; read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), which does not carry the journal's page numbers; numbering and pages are those of the copy read: Section 2.2 and Definition 2.2 (p. 8 of the copy).
