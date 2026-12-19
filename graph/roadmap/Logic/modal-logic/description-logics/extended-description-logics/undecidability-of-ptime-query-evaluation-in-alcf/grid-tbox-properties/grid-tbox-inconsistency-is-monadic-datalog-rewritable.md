# Inconsistency of $\Sigma_g$-ABoxes w.r.t. the grid TBox is monadic Datalog≠-rewritable

Let $\mathfrak P$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](../grid-tbox-of-a-tiling-problem.md) and $\Sigma_g$ the finite signature defined there. Then the [inconsistency of $\Sigma_g$-ABoxes w.r.t. $\mathcal T_{\mathfrak P}$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable](monadic-datalog-inconsistency-rewritability.md): some Boolean monadic [$\mathrm{Datalog}^{\neq}$ program](../datalog-programs-with-inequalities.md) $\Pi$ satisfies, for every $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) $\mathcal A$, $\mathcal A \models \Pi()$ if and only if $\mathcal A$ is not consistent w.r.t. $\mathcal T_{\mathfrak P}$.

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [Monadic Datalog≠-rewritability of ABox inconsistency](monadic-datalog-inconsistency-rewritability.md)
- [Datalog programs with inequalities over ABoxes](../datalog-programs-with-inequalities.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)

## Proof depends on

- [The Horn reduction of the grid TBox and its ABox closure](horn-reduction-of-the-grid-tbox.md)
- [Consistency of a $\Sigma_g$-ABox w.r.t. the grid TBox and its Horn reduction](consistency-equivalence-of-grid-tbox-and-horn-reduction.md)
- [Horn-ALCFI-TBoxes](horn-alcfi-tboxes.md)
- [Every Horn-ALCFI-TBox is unraveling tolerant](horn-alcfi-tboxes-are-unraveling-tolerant.md)
- [Every unraveling-tolerant ALCFI-TBox is monadic Datalog≠-rewritable for PEQ over a fixed finite ABox signature](unraveling-tolerant-tboxes-are-monadic-datalog-rewritable.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, Lemma 7.1 (2) and its proof, pp. 38–39.
