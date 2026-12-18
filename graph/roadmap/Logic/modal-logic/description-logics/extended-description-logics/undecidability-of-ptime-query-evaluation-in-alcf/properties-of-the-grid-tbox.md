# Properties of the grid TBox

Let $\mathfrak P$ be a [finite rectangle tiling](finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](grid-tbox-of-a-tiling-problem.md) and $\Sigma_g$ the signature defined there. An ABox $\mathcal A$ *contains* a set $\mathcal A'$ of assertions if $\mathcal A' \subseteq \mathcal A$, and contains it *closed* if moreover $r(a, b) \in \mathcal A$ and $a \in \mathsf{Ind}(\mathcal A')$ imply $r(a, b) \in \mathcal A'$ for every $r \in \{x, y, \hat x, \hat y\}$. Then:

1. $\mathcal T_{\mathfrak P}$ is [$\Sigma_g$-extensional](sigma-extensional-tboxes.md) and [admits trivial models](tboxes-admitting-trivial-models.md).
2. The inconsistency of $\Sigma_g$-ABoxes w.r.t. $\mathcal T_{\mathfrak P}$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable: some Boolean monadic [$\mathrm{Datalog}^{\neq}$ program](datalog-programs-with-inequalities.md) $\Pi$ satisfies, for every $\Sigma_g$-ABox $\mathcal A$, $\mathcal A \models \Pi()$ if and only if $\mathcal A$ is not [consistent](aboxes-under-the-standard-name-assumption.md) w.r.t. $\mathcal T_{\mathfrak P}$.
3. If a $\Sigma_g$-ABox $\mathcal A$ is consistent w.r.t. $\mathcal T_{\mathfrak P}$, then $\mathcal A$ contains closed [grid ABoxes](grid-aboxes.md) $\mathcal A_1, \dots, \mathcal A_n$, for some $n \geq 0$, with pairwise disjoint sets $\mathsf{Ind}(\mathcal A_i)$, and a possibly empty set $\mathcal A'$ of assertions over $\Sigma_g$, disjoint from $\mathcal A_1 \cup \dots \cup \mathcal A_n$, such that $\mathcal A = \mathcal A_1 \cup \dots \cup \mathcal A_n \cup \mathcal A'$ and, for every $a \in \mathsf{Ind}(\mathcal A)$, $\mathcal T_{\mathfrak P}, \mathcal A \models A(a)$ ($a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md) to $A(x)$) if and only if $a$ is the initial individual of some $\mathcal A_i$. Moreover, there is a model $\mathcal I$ of $\mathcal T_{\mathfrak P}$ and $\mathcal A$ with $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$, $T^{\mathcal I} = \{b \mid T(b) \in \mathcal A\}$ for every tile type $T$ and $r^{\mathcal I} = \{(b, c) \mid r(b, c) \in \mathcal A\}$ for every $r \in \{x, y, \hat x, \hat y\}$, such that $a \in A^{\mathcal I}$ if and only if $a$ is the initial individual of some $\mathcal A_i$.

## Remarks

The source's claims beyond the statement above. The proof of Point (3) derives it almost directly from properties of the TBox shown by Baader, Bienvenu, Lutz and Wolter, the second source below (p. 39), and the source adds that the decomposition of $\mathcal A$ in Point (3) is unique (p. 39). Where the source's definition of closed containment names the contained ABox $\mathcal A$, the page reads $\mathcal A'$; it takes $\mathcal A'$ to be a set of assertions (an ABox is nonempty, p. 6) disjoint as a set from the grid ABoxes, the source's initial node to be the initial individual, and the model witnessing $\Sigma_g$-extensionality to be a model of $\mathcal T_{\mathfrak P}$ and $\mathcal A$ as written out above.

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [Grid ABoxes of a finite rectangle tiling problem](grid-aboxes.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)

## Proof depends on

None.

## Expansion

The source proves the lemma by a sketch (pp. 38–39) that rests on the analysis of $\mathcal T_{\mathfrak P}$ by Baader, Bienvenu, Lutz and Wolter, the second source below. That analysis is their Lemma 20 (p. 20) with its proof in Appendix B (pp. 44–48); it concerns their TBox, which lacks the CIs of the last line of $\mathcal T_{\mathfrak P}$, and its statement gives neither Point (2) nor Point (3). The proof of Point (2) also uses that Horn-$\mathcal{ALCF}$-TBoxes are unraveling tolerant (a case of the source's Theorem 4.3 on Horn-$\mathcal{ALCFI}$-TBoxes, p. 23) and obtains the rewriting by adapting the construction in the proof of the source's Theorem 4.6 (p. 26), after three rules that add $I_x$, $I_y$ and $C$ to the ABox (p. 38). A good expansion links pages for the properties of $\mathcal T_{\mathfrak P}$ that the proof takes from the earlier paper, for Horn-$\mathcal{ALCF}$-TBoxes and their unraveling tolerance, and for the monadic $\mathrm{Datalog}^{\neq}$-rewriting of inconsistency w.r.t. such TBoxes.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, pp. 38–39 (containment, Lemma 7.1, its proof and the remark after it), and Section 4, pp. 23 and 26 (Theorems 4.3 and 4.6).
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866: Lemma 20, p. 20, with its proof in Appendix B, pp. 44–48, the analysis of the TBox on which the proof of Lemma 7.1 relies.
