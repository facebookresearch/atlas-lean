# A bi-binary structure with successors and complete horizontal adjacency is grid-like

Let $\mathcal G = (A, H, V)$ be a [bi-binary structure](torus-grid.md), so that $A$ is finite. Suppose that every element has an $H$-successor and a $V$-successor,

$$
\varphi_{\mathrm{progress}} = \forall x.\,(\exists y.\, Hxy \wedge \exists y.\, Vxy),
$$

and that $H$ is complete over $V$,

$$
\varphi_{\mathrm{complete}} = \forall x.\,\forall y.\,\forall x'.\,\forall y'.\,((Hxy \wedge Vxx' \wedge Vyy') \to Hx'y').
$$

Then $\mathcal G$ is [grid-like](grid-like-bi-binary-structures.md): for some $m \ge 1$ the [torus grid](torus-grid.md) $\mathcal G_m$ is homomorphically embeddable into $\mathcal G$.

## Remarks

The source states: "Lemma 3.21 [Ott01]. Let $\mathcal G = (A, H, V)$ be a bi-binary structure. If $\mathcal G$ satisfies $\varphi_{\mathrm{complete}}$ and $\varphi_{\mathrm{progress}}$, then $\mathcal G$ is grid-like." (p. 1:23), with "the two following FO formulas over bi-binary structures: $\varphi_{\mathrm{complete}} = \forall x.\forall y.\forall x'.\forall y'.((Hxy \wedge Vxx' \wedge Vyy') \to Hx'y')$ and $\varphi_{\mathrm{progress}} = \forall x.(\exists y.Hxy \wedge \exists y.Vxy)$" (p. 1:23). It gives no proof. Otto states: "Lemma 2.4 Assume that $\mathcal G = (G, H, V)$ satisfies the $\mathrm{FO}^2$-axiom $\forall x(\exists y Hxy \wedge \exists y Vxy)$. If $H$ is complete over $V$, then $\mathcal G$ is grid-like." (Section 2.2, p. 9 of the copy), and proves it there.

The source's claims beyond the statement above. Otto's lemma also covers infinite structures, with "An infinite structure $\mathcal G = (G, H, V)$ is called grid-like if $\mathcal G_{\mathbb N}$ is homomorphically embeddable into $\mathcal G$; a finite $\mathcal G$ is grid-like if some $\mathcal G_m$ is homomorphically embeddable into $\mathcal G$." (Definition 2.2(a), p. 8 of the copy), where $\mathcal G_{\mathbb N}$ is the grid on $\mathbb N \times \mathbb N$.

## Depends on

- [The torus grid](torus-grid.md)
- [Grid-like bi-binary structures](grid-like-bi-binary-structures.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1, Lemma 3.21 (p. 1:23).
- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, <https://doi.org/10.2307/2695037>; read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), which does not carry the journal's page numbers; numbering and pages are those of the copy read: Section 2.2, Definition 2.2 and Lemma 2.4 with its proof (pp. 8–9 of the copy).
