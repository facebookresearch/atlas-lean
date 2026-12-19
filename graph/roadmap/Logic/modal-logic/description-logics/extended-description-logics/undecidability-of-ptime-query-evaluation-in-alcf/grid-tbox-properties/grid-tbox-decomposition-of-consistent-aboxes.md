# Decomposition of consistent $\Sigma_g$-ABoxes w.r.t. the grid TBox into closed grid ABoxes

Let $\mathfrak P$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](../grid-tbox-of-a-tiling-problem.md) and $\Sigma_g$ the signature defined there. An [ABox](../aboxes-under-the-standard-name-assumption.md) $\mathcal A$ *contains* a set $\mathcal A'$ of assertions if $\mathcal A' \subseteq \mathcal A$, and contains it *closed* if moreover $r(a, b) \in \mathcal A$ and $a \in \mathsf{Ind}(\mathcal A')$ imply $r(a, b) \in \mathcal A'$ for every $r \in \{x, y, \hat x, \hat y\}$.

If a $\Sigma_g$-ABox $\mathcal A$ is consistent w.r.t. $\mathcal T_{\mathfrak P}$, then $\mathcal A$ contains closed [grid ABoxes](../grid-aboxes.md) $\mathcal A_1, \dots, \mathcal A_n$, for some $n \ge 0$, with pairwise disjoint sets $\mathsf{Ind}(\mathcal A_i)$, and a possibly empty set $\mathcal A'$ of assertions over $\Sigma_g$, disjoint from $\mathcal A_1 \cup \dots \cup \mathcal A_n$, such that $\mathcal A = \mathcal A_1 \cup \dots \cup \mathcal A_n \cup \mathcal A'$ and, for every $a \in \mathsf{Ind}(\mathcal A)$, $\mathcal T_{\mathfrak P}, \mathcal A \models A(a)$ ($a$ is a [certain answer](../certain-answers-over-a-tbox-and-an-abox.md) to $A(x)$) if and only if $a$ is the initial individual of some $\mathcal A_i$. Moreover, there is a [model](../tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal I$ of $\mathcal T_{\mathfrak P}$ and $\mathcal A$ with $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$, $T^{\mathcal I} = \{b \mid T(b) \in \mathcal A\}$ for every tile type $T$ and $r^{\mathcal I} = \{(b, c) \mid r(b, c) \in \mathcal A\}$ for every $r \in \{x, y, \hat x, \hat y\}$, such that $a \in A^{\mathcal I}$ if and only if $a$ is the initial individual of some $\mathcal A_i$.

## Remarks

The source's claims beyond the statement above. The source remarks that the decomposition $\mathcal A = \mathcal A_1 \cup \dots \cup \mathcal A_n \cup \mathcal A'$ is unique, and that when $\mathcal A$ is consistent w.r.t. $\mathcal T_{\mathfrak P}$, the sequence $\mathcal A_1, \dots, \mathcal A_n$ is empty if and only if $\mathcal T_{\mathfrak P}, \mathcal A \not\models \exists x\, A(x)$ (Section 7, p. 39). Where the source's definition of closed containment names the contained ABox $\mathcal A$, the page reads $\mathcal A'$; it takes $\mathcal A'$ to be a set of assertions (an ABox is nonempty, p. 6) disjoint as a set from the grid ABoxes, the source's initial node to be the initial individual, and the model witnessing $\Sigma_g$-extensionality to be a model of $\mathcal T_{\mathfrak P}$ and $\mathcal A$ as written out above.

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [Grid ABoxes of a finite rectangle tiling problem](../grid-aboxes.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [Certain answers to a query over a TBox and an ABox](../certain-answers-over-a-tbox-and-an-abox.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)

## Proof depends on

- [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md)
- [The Horn reduction of the grid TBox and its ABox closure](horn-reduction-of-the-grid-tbox.md)
- [Defect-avoiding coloring of functional $\Sigma_g$-ABoxes](defect-coloring-of-functional-grid-aboxes.md)
- [Consistency of a $\Sigma_g$-ABox w.r.t. the grid TBox and its Horn reduction](consistency-equivalence-of-grid-tbox-and-horn-reduction.md)
- [Defect-free extensional model of the grid TBox without lower- and left-border axioms](defect-free-extensional-model-of-bblw-grid-tbox.md)
- [An $A,Y$-minimal admissible model of $\mathcal T_{\mathfrak P}^-$ yields a tiled grid](minimal-model-of-bblw-grid-tbox-extracts-grid.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, Lemma 7.1 (3), its proof and the remark after it, pp. 38–39.
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Appendix B, pp. 44–48 (proof of Lemma 20).
