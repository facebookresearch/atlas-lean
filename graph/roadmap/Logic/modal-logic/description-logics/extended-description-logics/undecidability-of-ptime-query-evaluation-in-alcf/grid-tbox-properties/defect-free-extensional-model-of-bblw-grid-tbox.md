# Defect-free extensional model of the grid TBox without lower- and left-border axioms

Let $\mathfrak P = (\mathfrak T, H, V)$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance with $\mathfrak T = \{T_1, \dots, T_p\}$, $\mathcal T_{\mathfrak P}^-$ its [grid TBox without lower- and left-border axioms](bblw-grid-tbox-and-defects.md), $\Sigma_g$ the signature of its [grid TBox](../grid-tbox-of-a-tiling-problem.md), and $\mathcal A$ a $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) that is consistent w.r.t. $\mathcal T_{\mathfrak P}^-$ and satisfies $\mathcal T_{\mathfrak P}^-, \mathcal A \models \exists v\, A(v)$ (for the Boolean [conjunctive query](../positive-existential-and-conjunctive-queries.md) $\exists v\, A(v)$ under [certain-answer semantics](../certain-answers-over-a-tbox-and-an-abox.md)). Then there exists a [model](../tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal I$ of $\mathcal T_{\mathfrak P}^-$ and $\mathcal A$ such that:

- for each $r \in \{x, y\}$ and every $r$-defect $a \in \mathsf{Ind}(\mathcal A)$, $a \notin I_r^{\mathcal I}$;
- for every cl-defect $a \in \mathsf{Ind}(\mathcal A)$, $a \notin C^{\mathcal I}$;
- $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$;
- for all $a, a' \in \mathsf{Ind}(\mathcal A)$ and every role name $r \in \mathsf{N_R}$, $(a, a') \in r^{\mathcal I}$ implies $r(a, a') \in \mathcal A$;
- for all $a \in \mathsf{Ind}(\mathcal A)$ and every $h \in \{1, \dots, p\}$, $a \in T_h^{\mathcal I}$ implies $T_h(a) \in \mathcal A$.

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Positive existential and conjunctive queries over concept and role names](../positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](../certain-answers-over-a-tbox-and-an-abox.md)
- [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md)

## Proof depends on

- [Defect-avoiding coloring of functional $\Sigma_g$-ABoxes](defect-coloring-of-functional-grid-aboxes.md)

## Sources

- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Appendix B, Claim 1 in the proof of Lemma 20, p. 45.
