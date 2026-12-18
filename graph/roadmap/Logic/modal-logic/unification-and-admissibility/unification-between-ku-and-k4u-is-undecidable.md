# Unification in modal logics between K_u and K4_u is undecidable

**Theorem (Wolter and Zakharyaschev).** Let $L$ be a [normal modal logic with the universal modality](normal-modal-logics-with-the-universal-modality.md) such that $\mathbf K_u\subseteq L\subseteq\mathbf{K4}_u$. The [unification problem](unification-problem-for-a-modal-logic.md) for $L$ is undecidable. The input is one formula $\varphi$ in the language with the relational box $\Box$ and the universal box $\forall$. The question is whether there is a uniform substitution $\sigma$ of formulas of that same language for propositional variables such that $\sigma(\varphi)\in L$.

## Depends on

- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)
- [Unification problem for a modal logic](unification-problem-for-a-modal-logic.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [Modal unification encodes Minsky configuration reachability](modal-unification-encodes-minsky-reachability.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

The source fixes a Minsky program and starting configuration with undecidable reachability of the target configuration. It maps the input triple $\mathfrak b$ to the formula $\psi(\mathfrak b)$, built from the fixed program and the input triple. By Lemma 2.6, this formula is unifiable in $L$ exactly when the triple is reachable, so deciding unification would decide reachability.

## Remarks

The source notes that the proof works for the multimodal versions of $\mathbf K_u$ and $\mathbf{K4}_u$ by interpreting extra boxes with the empty relation. It also remarks that a modified frame gives a proof for some logics above $\mathbf{K4}_u$, such as $\mathbf{GL}_u$, and discusses propositional dynamic logic with converse, where a universal modality is definable from an atomic program and its converse. By contrast, satisfiability for $\mathbf K_u$ is EXPTIME-complete and satisfiability for $\mathbf{K4}_u$ is PSPACE-complete.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, pp. 3–4, the language, Fact 2.1, Definition 2.2 and Theorem 2.3; p. 11, conclusion of the proof and the remarks on multimodal logics, $\mathbf{GL}_u$, and PDL with converse.
