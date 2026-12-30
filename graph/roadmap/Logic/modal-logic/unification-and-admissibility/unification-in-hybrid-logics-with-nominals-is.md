# Unification in hybrid logics with two boxes and nominals between K_H2 and K_H2 ⊕ 45 is undecidable

For every logic $L$ with $\mathbf{K}_{\mathcal{H}_2} \subseteq L \subseteq \mathbf{K}_{\mathcal{H}_2} \oplus 45$, in the language with two boxes and nominals, both the unification problem and the admissibility problem for inference rules are undecidable.

**Theorem (Wolter and Zakharyaschev).** Let $L$ be a logic in the language $\mathcal{H}_2$ of [hybrid logic with two boxes and nominals](hybrid-formulas-with-two-boxes.md) such that $\mathbf{K}_{\mathcal{H}_2} \subseteq L \subseteq \mathbf{K}_{\mathcal{H}_2} \oplus 45$. Then the [unification problem](unification-problem-for-a-modal-logic.md) for $L$ is undecidable and, therefore, so is the [admissibility problem](admissibility-problem-for-inference-rules.md) for $L$. Substitutions replace propositional variables by $\mathcal{H}_2$-formulas and leave nominals unchanged; the source notes that allowing nominals to be replaced by nominals does not affect the result.

The proof uses the second box $\Box_h$; the source does not discuss the case of one box with nominals. With the universal modality available instead of nominals, the corresponding result holds already for one relational box.

## Depends on

- [Hybrid formulas with two boxes and nominals](hybrid-formulas-with-two-boxes.md)
- [The minimal hybrid logic with two boxes](minimal-hybrid-logic-with-two-boxes.md)
- [The hybrid logic of transitive frames with a universal second box](hybrid-logic-of-transitive-frames-with-the-universal-box.md)
- [Unification problem for a modal logic](unification-problem-for-a-modal-logic.md)
- [Admissibility problem for inference rules](admissibility-problem-for-inference-rules.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../TheoryOfComputation/equivalence-of-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [The modal formula encoding a Minsky reachability query](minsky-reachability-modal-formula.md)
- [The markers and selectors in Chagrov's frame](chagrov-frame-markers-and-selectors.md)
- [The Minsky instruction formula is valid in Chagrov's frame](minsky-program-formula-valid-in-chagrov-frame.md)
- [Satisfies box H iff of total](satisfies-box-h-iff-of-total.md)
- [Satisfies of Modal](satisfies-of-modal.md)
- [Satisfies subst](satisfies-subst.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

For a hybrid formula $A$ of modal depth $d$, let $G$ say that a fixed nominal names the current world and is accessible via the second relation from every world reachable in at most $d$ steps along either relation; the missing closure lemma equates every nonempty finite disjunction of substitution instances of $G\to A$ with a single such instance on all frames.

A second prerequisite is a computable encoding of target configurations by nominally guarded hybrid formulas. For each reachable target, some nonempty finite disjunction of substitution instances must be valid on all frames. For each unreachable target, every instance must have a countermodel with a transitive first relation and a total second relation.

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: Theorem 4.2 of arXiv:cs/0609052v1 and its proof in Section 4.
