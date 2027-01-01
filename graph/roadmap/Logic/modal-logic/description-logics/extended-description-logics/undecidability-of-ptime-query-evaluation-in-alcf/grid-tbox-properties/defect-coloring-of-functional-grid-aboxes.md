# Defect-avoiding coloring of functional $\Sigma_g$-ABoxes

Let $\mathfrak P = (\mathfrak T, H, V)$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\Sigma_g$ the signature of its [grid TBox](../grid-tbox-of-a-tiling-problem.md), and $\mathcal A$ a $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) whose asserted roles $x, y, \hat x, \hat y$ are functional (for each $a \in \mathsf{Ind}(\mathcal A)$ and $r \in \{x, y, \hat x, \hat y\}$, there is at most one $b \in \mathsf{Ind}(\mathcal A)$ with $r(a, b) \in \mathcal A$). Let $\mathcal I$ be an [interpretation](../tboxes-of-alc-alci-alcf-and-alcfi.md) on $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$ interpreting every role name $r \in \mathsf{N_R}$ by $r^{\mathcal I} = \{(a, b) \mid r(a, b) \in \mathcal A\}$.

Then the six concept names $Z_{e, 1}, Z_{e, 2}$ ($e \in \{x, y, c\}$) can be interpreted as subsets of $\mathsf{Ind}(\mathcal A)$ so that, with $B_e$ ranging over the four conjunctions $L_1 \sqcap L_2$ ($L_i \in \{Z_{e,i}, \neg Z_{e,i}\}$), and setting $I_r^{\mathcal I} := \bigcup_{B_r} (B_r \sqcap \exists r.\exists \hat r.B_r)^{\mathcal I}$ ($r \in \{x, y\}$) and $C^{\mathcal I} := \bigcup_{B_c} (\exists x.\exists y.B_c \sqcap \exists y.\exists x.B_c)^{\mathcal I}$:

- (d1) for each $r \in \{x, y\}$ and every [$r$-defect](bblw-grid-tbox-and-defects.md) $a \in \mathsf{Ind}(\mathcal A)$, $a \notin (B_r \sqcap \exists r.\exists \hat r.B_r)^{\mathcal I}$ for every choice of $B_r$ (so $a \notin I_r^{\mathcal I}$);
- (d2) for every [cl-defect](bblw-grid-tbox-and-defects.md) $a \in \mathsf{Ind}(\mathcal A)$, $a \notin (\exists x.\exists y.B_c \sqcap \exists y.\exists x.B_c)^{\mathcal I}$ for every choice of $B_c$ (so $a \notin C^{\mathcal I}$).

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md)

## Proof depends on

None.

## Sources

- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Appendix B, proof of Claim 1 in the proof of Lemma 20, p. 45 (3-coloring of the $r$-defect witness graph and the cl-defect witness graph under functional $x, y, x^-, y^-$).
- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (use of the $B_e$ analysis in the proof of Lemma 7.1 (2)).
