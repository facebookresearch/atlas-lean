# HyperLTL satisfiability is in Σ¹₁

The set of satisfiable HyperLTL sentences lies in the level $\Sigma^1_1$ of the analytical hierarchy.

**Lemma (Fortin, Kuijer, Totzke and Zimmermann).** Fix a finite set $AP$ of atomic propositions. The *satisfiability problem* for [HyperLTL](../hyperltl.md) asks, given a HyperLTL sentence $\varphi$ over $AP$ (a prenex formula with no free trace variables), whether there is a set $T \subseteq (2^{AP})^\omega$ of traces, finite or infinite and possibly empty, with $T \models \varphi$. This problem is in [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md).

## Depends on

- [HyperLTL](../hyperltl.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Every satisfiable HyperLTL sentence has a countable model](every-satisfiable-hyperltl-sentence-has-a-countable-model.md)

## Proof sketch

Since every satisfiable sentence has a countable model, satisfiability of $\varphi$ says that there exist a countable set of traces, coded as a function $T : \mathbb N \times \mathbb N \to \mathbb N$, Skolem functions $S$ for the existentially quantified trace variables, and a function $E$ giving, for each trace assignment, the truth values of the quantifier-free subformulas at all positions, such that for every trace assignment consistent with $S$ the values given by $E$ satisfy the consistency conditions of the semantics and make the quantifier-free part true at position $0$. Only number quantifiers follow the existential function quantifiers.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.1, Lemma 3.2 and its proof.
