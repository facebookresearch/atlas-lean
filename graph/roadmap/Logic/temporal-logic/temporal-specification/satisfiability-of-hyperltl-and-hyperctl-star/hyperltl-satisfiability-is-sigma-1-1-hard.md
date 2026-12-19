# HyperLTL satisfiability is Σ¹₁-hard

Every $\Sigma^1_1$ set reduces to the set of satisfiable HyperLTL sentences, by a reduction from the recurring tiling problem.

**Lemma (Fortin, Kuijer, Totzke and Zimmermann).** Fix a finite set $AP$ of atomic propositions. The *satisfiability problem* for [HyperLTL](../hyperltl.md) asks, given a HyperLTL sentence $\varphi$ over $AP$ (a prenex formula with no free trace variables), whether there is a set $T \subseteq (2^{AP})^\omega$ of traces, finite or infinite and possibly empty, with $T \models \varphi$. This problem is [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard: every $\Sigma^1_1$ set many-one reduces to it by a computable function.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The recurring tiling problem is Σ¹₁-complete](recurring-tiling-problem-is-sigma-1-1-complete.md)

## Proof sketch

In the reduction each column of the quadrant is a trace and each row is a time point; a designated proposition $x$ marks on each trace the time equal to its column index, and HyperLTL formulas force every column index to be represented, the horizontal constraints between consecutive columns and the vertical constraints along each trace, and infinitely many occurrences of $\tau_0$ on the column-$0$ trace.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.2, Lemma 3.3 and its proof.
