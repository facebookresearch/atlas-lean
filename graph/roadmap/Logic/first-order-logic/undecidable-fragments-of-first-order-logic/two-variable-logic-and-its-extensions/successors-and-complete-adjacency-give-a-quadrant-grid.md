# Successors and complete horizontal adjacency give a homomorphism from the quadrant grid

If every element of a structure has a horizontal and a vertical successor, and horizontal adjacency is preserved when both of its ends move up vertically, then the grid on $\mathbb N \times \mathbb N$ maps homomorphically into the structure.

Let $\mathcal G = (G, H, V)$ be a structure with nonempty domain $G$ and binary relations $H$ and $V$ such that every element has an $H$-successor and a $V$-successor,

$$
\mathcal G \models \forall x\, (\exists y\, Hxy \wedge \exists y\, Vxy),
$$

and $H$ is *complete over* $V$: for all $x, y, x', y' \in G$, if $Hxy$, $Vxx'$ and $Vyy'$ hold, then $Hx'y'$ holds. Then the grid $\mathcal G_{\mathbb N}$ on $\mathbb N \times \mathbb N$, where $\mathbb N = \{0, 1, 2, \dots\}$, is homomorphically embeddable into $\mathcal G$: there is a map $h \colon \mathbb N^2 \to G$, not necessarily injective, such that for all $i, j \in \mathbb N$,

$$
H(h(i, j), h(i + 1, j)) \quad\text{and}\quad V(h(i, j), h(i, j + 1)).
$$

In particular, an infinite structure with these two properties is [grid-like](grid-like-structures.md).

## Remarks

The source's claims beyond the statement above. Otto's Lemma 2.4 also concludes that a finite structure with the same two properties is grid-like, that is, some square torus grid is homomorphically embeddable into it, which is [the finite case of the criterion](../local-first-order-logic-with-data/undecidability-with-two-data-values/completeness-and-progress-imply-grid-like.md) (Section 2.2, p. 9 of the copy).

## Depends on

- [Grid-like structures](grid-like-structures.md)

## Proof depends on

None.

## Sources

- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, doi:[10.2307/2695037](https://doi.org/10.2307/2695037); read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), whose numbering and pages are used here: Section 2.2, the definition of completeness of $H$ over $V$, Lemma 2.4 and the first paragraph of its proof (p. 9 of the copy).
- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Section 2.1, completeness of $H$ over $V$ and Lemma 2 (p. 339), stated without proof after Otto.
