# Completeness for completely additive algebras is undecidable

Fix an integer $m\ge 3$ and a signature $I=\{1,\ldots,m\}$ of unary modalities. Given a finite set $\Sigma$ of modal formulas over $I$, let $L=\mathbf K_I\oplus\Sigma$ be the least normal logic containing $\Sigma$.

No algorithm decides from $\Sigma$ whether $L$ is $\mathcal V$-complete. This asks whether every formula valid in all $\mathcal V$-algebras that validate $L$ belongs to $L$. Here a $\mathcal V$-algebra is a Boolean algebra in which all $m$ modal diamond operators preserve every join that exists, even for modalities not occurring in $\Sigma$. The input is an axiomatization, not a formula to test for membership in $L$.

Use the usual primitive recursive coding of syntax trees with natural numbers for variable indices. Present a finite set by a list of formulas, ignoring order and repetitions. The empty list denotes no extra axioms. Decidability means decidability by a multi-stack machine on these codes.

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Consistency of finitely axiomatized polymodal logics is undecidable](consistency-of-finitely-axiomatized-logics.md)
- [Van Benthem’s logic](van-benthem-logic.md)
- [Complete-additivity completeness is finitely nontrivial](v-completeness-finitely-nontrivial.md)
- [An inconsistent factor makes the fusion inconsistent](fusion-with-an-inconsistent-factor.md)
- [Fusion with a consistent factor preserves 𝒱-incompleteness](v-incompleteness-with-a-consistent-factor.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- W. H. Holliday and T. Litak, [*Complete Additivity and Modal Incompleteness*](https://arxiv.org/abs/1809.07542v2), *The Review of Symbolic Logic* 12 (2019), 487–535, authors’ version of June 15, 2019, Definition 3.1, p. 11; Remark 3.4, p. 13; §6.2, pp. 26–27 (decision problem, Theorem 6.4 and Corollaries 6.5–6.6, in particular Corollary 6.6).
- S. K. Thomason, [*Undecidability of the Completeness Problem of Modal Logic*](https://www.impan.pl/en/publishing-house/banach-center-publications/all/9/0/103528/undecidability-of-the-completeness-problem-of-modal-logic), *Banach Center Publications* 9 (1982), 341–345, pp. 342–344 (effective coding, Theorem (a) and the reduction in the proof of Theorem (b) for Kripke completeness). The tree and list representation and the machine model specify the coding convention here.
