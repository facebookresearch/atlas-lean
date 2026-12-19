# Consistency of a $\Sigma_g$-ABox w.r.t. the grid TBox and its Horn reduction

Let $\mathfrak P$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](../grid-tbox-of-a-tiling-problem.md), $\Sigma_g$ the signature defined there, and $\mathcal T_{\mathfrak P}^\dagger$ its [Horn reduction](horn-reduction-of-the-grid-tbox.md). For every $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) $\mathcal A$, $\mathcal A$ is consistent w.r.t. $\mathcal T_{\mathfrak P}$ if and only if $\mathcal A^\dagger$ is consistent w.r.t. $\mathcal T_{\mathfrak P}^\dagger$.

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [The Horn reduction of the grid TBox and its ABox closure](horn-reduction-of-the-grid-tbox.md)

## Proof depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md)

## Informally uses

- [Defect-free extensional model of the grid TBox without lower- and left-border axioms](defect-free-extensional-model-of-bblw-grid-tbox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (consistency equivalence of $(\mathcal T_{\mathfrak P}, \mathcal A)$ and $(\mathcal T_{\mathfrak P}^\dagger, \mathcal A^\dagger)$ in the proof of Lemma 7.1 (2)).
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Appendix B, Claim 1 and its proof, p. 45 (analysis of the concept inclusions involving $B_x$, $B_y$ and $B_c$).
