# Finite conjunctive query entailment over ALC with role cover axioms is undecidable

Whether every finite model of an $\mathcal{ALC}$ TBox extended with role cover axioms satisfies a given Boolean conjunctive query is undecidable; consequently conjunctive query entailment for $\mathcal{ALCSCC}^{++}$ is undecidable.

**Role cover axioms.** $\mathcal{ALC}^{\mathrm{cov}}$ extends $\mathcal{ALC}$ TBoxes by axioms $\mathrm{cov}(r,s)$ for role names $r, s$; an interpretation $\mathcal{I}$ satisfies $\mathrm{cov}(r,s)$ iff $r^{\mathcal{I}} \cup s^{\mathcal{I}} = \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$.

**Theorem (Baader, Bednarczyk and Rudolph).**

1. Finite conjunctive query entailment over $\mathcal{ALC}^{\mathrm{cov}}$ TBoxes is undecidable: there is no algorithm that decides, for an $\mathcal{ALC}^{\mathrm{cov}}$ TBox $\mathcal{T}$ and a Boolean conjunctive query $q$, whether every finite model of $\mathcal{T}$ satisfies $q$ (Theorem 25).
2. Conjunctive query entailment for [$\mathcal{ALCSCC}^{++}$](description-logics-with-cardinality-constraints/alcscc-with-global-and-local-cardinality.md) is undecidable (Corollary 26).

Clause 1 gives a very restricted fragment of constant-free, equality-free two-variable first-order logic, extended by conjunctive queries, in which finite query entailment is undecidable. In contrast, conjunctive query entailment for $\mathcal{ALCSCC}$ ABoxes with respect to $\mathcal{ALCSCC}$ ERCBoxes is decidable (Section 7).

## Depends on


- [Concept](../alc-description-logic/concept.md)
- [Interpretation](../alc-description-logic/interpretation.md)
- [Models TBox](../alc-description-logic/models-tbox.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](description-logics-with-cardinality-constraints/alcscc-with-global-and-local-cardinality.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Conjunctive Query](description-logics-with-cardinality-constraints/conjunctive-query.md)

## Proof depends on


- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The four-variable square-closure query](square-closure-query.md)
- [Falsifying the square-closure query under a role cover forces squares to close](role-cover-query-enforces-square-closure.md)
- [Cardinality encoding of a role cover in ALCSCC++](role-cover-cardinality-encoding.md)

## Expansion

The starting decision problem is whether the blank-tape run of a deterministic Turing machine repeats a full configuration: tape contents, head position, and state. Determinism makes the run periodic from the first occurrence of the repeated configuration. The undecidability of this looping problem is a separate prerequisite from the undecidability of halting.

Proposition 24 requires an effective construction of an $\mathcal{ALC}^{\mathrm{cov}}$ TBox $\mathcal T$ from the machine, using the cover axiom (6) and the machine axioms (7)–(18) of Table 1. The TBox has a constant-free, equality-free two-variable first-order presentation; the fixed query $Q$ in (5) uses four variables. Under the cover, a missing closing $v$-edge supplies a $\bar v$-edge and hence a match for $Q$. A match does not by itself establish that the closing $v$-edge is absent, since the covering roles can overlap. The two directions of Proposition 24 are to build a finite model of $\mathcal T$ falsifying $Q$ from a looping run, and to recover a repeated machine configuration from any such finite countermodel.

For Corollary 26, the cardinality encoding of each role cover, together with the inclusion of ordinary $\mathcal{ALC}$ in $\mathcal{ALCSCC}^{++}$, preserves the finite models on the original signature and leaves the query unchanged. Since $\mathcal{ALCSCC}^{++}$ uses only finite interpretations, the translated entailment problem is exactly the finite entailment problem of Theorem 25.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", in *ECAI 2020: 24th European Conference on Artificial Intelligence*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, doi:10.3233/FAIA200146; read as arXiv:2002.06072v1, <https://arxiv.org/abs/2002.06072v1>: Theorem 25, Corollary 26, Proposition 24 and Sections 6 and 7 of arXiv:2002.06072v1.
