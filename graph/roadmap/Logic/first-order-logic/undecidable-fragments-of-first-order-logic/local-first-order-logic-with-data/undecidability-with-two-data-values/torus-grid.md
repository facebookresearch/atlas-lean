# The torus grid

A *bi-binary structure* $\mathcal G = (A, H, V)$ consists of a finite set $A$ and two relations $H, V \subseteq A \times A$. For an integer $m \ge 1$, write $\mathbb Z_m = \{0, \ldots, m-1\}$ with arithmetic modulo $m$. The *$m \times m$ torus grid* is the bi-binary structure $\mathcal G_m = (G_m, H_m, V_m)$ with $G_m = \mathbb Z_m \times \mathbb Z_m$ and

$$
H_m = \{((i, j), (i', j)) : i' - i \equiv 1 \pmod m\}, \qquad V_m = \{((i, j), (i, j')) : j' - j \equiv 1 \pmod m\}.
$$

## Remarks

The source defines: "Let $\mathcal G_m$ denote the standard grid on an $m \times m$ torus" and "A bi-binary structure is a triple $(A, R_1, R_2)$ where $A$ is a finite set and $R_1, R_2$ are subsets of $A \times A$." (p. 1:23). It prints the vertical relation as "$V_m = \{((i, j), (i, j')) \mid i' - i \equiv 1 \bmod m\}$" (p. 1:23); the page uses $j' - j$, as Otto does: "$V = \{((p, q), (p, q')) \mid q' - q \equiv 1 \bmod m\}$" (Section 2.2, p. 8 of the copy).

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1 (p. 1:23).
- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, <https://doi.org/10.2307/2695037>; read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), which does not carry the journal's page numbers; numbering and pages are those of the copy read: Section 2.2 (p. 8 of the copy).
