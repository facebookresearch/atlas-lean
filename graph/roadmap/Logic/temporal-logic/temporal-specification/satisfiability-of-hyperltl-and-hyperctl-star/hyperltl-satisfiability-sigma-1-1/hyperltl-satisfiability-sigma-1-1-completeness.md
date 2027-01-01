# HyperLTL satisfiability is Σ¹₁-complete

Whether a given HyperLTL sentence has a model, an arbitrary set of traces, is a $\Sigma^1_1$-complete problem. In particular, neither the set of satisfiable sentences nor its complement is recursively enumerable, so the problem is undecidable.

**Theorem (Fortin, Kuijer, Totzke and Zimmermann).** Draw atomic propositions and trace variables from fixed countably infinite sets, and encode [HyperLTL](../../hyperltl.md) sentences (prenex formulas with no free trace variables), each over the finitely many atomic propositions it contains, as natural numbers through a coding computable in both directions: from a number one can compute whether it encodes a sentence and, if so, the sentence, and the code of a sentence is computable from the sentence. A sentence $\varphi$ is *satisfiable* when some set $T$ of traces over the atomic propositions of $\varphi$ satisfies it. Here $T$ ranges over all sets of traces, finite or infinite, with no finiteness, regularity or periodicity condition, and the empty set of traces is allowed as a model. The set of codes of satisfiable sentences is [$\Sigma^1_1$-complete under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, and every problem in $\Sigma^1_1$ many-one reduces to it. Consequently this set is neither [recognizable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) nor [co-recognizable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md) by a multi-stack machine, so neither it nor its complement is recursively enumerable, and in particular it is not [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) by a multi-stack machine.

## Remarks

The source's claims beyond the statement above. Its introduction credits Rabe with the $\Sigma^1_1$-hardness of HyperCTL* satisfiability and glosses it as meaning that this problem is not even arithmetical (Section 1, p. 3:2). Satisfiability stays $\Sigma^1_1$-complete when only sets of ultimately periodic traces count as models ([HyperLTL satisfiability over ultimately periodic traces is Σ¹₁-complete for every nonempty finite alphabet](../periodic-hyperltl-satisfiability-over-nonempty-alphabets.md); Theorem 3.4, p. 3:9). When the models must be finite and consist of ultimately periodic traces, it is $\Sigma^0_1$-complete, a result of Finkbeiner, Hahn and Hans recalled after Theorem 3.1 (p. 3:6), and so is deciding, for a given sentence, whether some finite transition system has a full trace set, the set of all its traces, that satisfies it (Proposition 3.5, p. 3:9).

## Depends on

- [HyperLTL](../../hyperltl.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [HyperLTL satisfiability is in Σ¹₁](hyperltl-satisfiability-is-in-sigma-1-1.md)
- [HyperLTL satisfiability is Σ¹₁-hard](hyperltl-satisfiability-is-sigma-1-1-hard.md)
- [Some problem in Σ¹₁ is not recognizable by a multi-stack machine](../../../../modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/public-announcement-logic/qpalc-satisfiability/sigma-1-1-has-a-non-recognizable-problem.md)
- [Σ¹₁ properly contains the co-recognizable problems](../../../../modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/public-announcement-logic/qpalc-satisfiability/co-re-is-a-proper-subclass-of-sigma-1-1.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Decidable predicates are recognizable by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-2.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md)

## Expansion

This page becomes ready once:

- Many-one reductions carry over to complements: a computable function that reduces one problem to another also reduces the complement of the first to the complement of the second (proof prerequisite; not yet stated)

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 1 (p. 3:2), Section 2 (p. 3:4), Section 2.3 (p. 3:6), Theorem 3.1 with the paragraph after it (Section 3, p. 3:6), Lemmas 3.2 and 3.3 (pp. 3:7–3:8), Theorem 3.4 and Proposition 3.5 (p. 3:9).
