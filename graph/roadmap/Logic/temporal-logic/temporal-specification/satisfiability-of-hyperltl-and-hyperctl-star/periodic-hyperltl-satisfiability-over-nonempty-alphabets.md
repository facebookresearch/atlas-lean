# HyperLTL satisfiability over ultimately periodic traces is Σ¹₁-complete for every nonempty finite alphabet

Let $AP$ be a nonempty finite set of atomic propositions. The following problem is [$\Sigma^1_1$-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) under computable many-one reductions: given a [HyperLTL](../hyperltl.md) sentence $\varphi$ over $AP$, is there a set of ultimately periodic traces, finite or infinite, that is a model of $\varphi$?

One proposition is enough for the lower bound. For $AP = \emptyset$ there is only one trace, so there are only two sets of traces, and the problem is decidable.

The lower bound also holds if arbitrary sets of traces are allowed as models, by the same reduction.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [The Σ¹₁ upper bound for HyperLTL over ultimately periodic traces](periodic-hyperltl-sigma-1-1-upper-bound.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Recurring computations of two-counter machines as models of HyperLTL sentences](recurring-computations-as-hyperltl-models.md)
- [Recognizing and decoding synchronized one-proposition trace blocks](recognizing-and-decoding-synchronized-one-proposition-trace-blocks.md)
- [Exact trace-set translation of HyperLTL to one active proposition](exact-trace-set-translation-of-hyperltl-to-one-active-proposition.md)

## Expansion

A good expansion combines the reduction from recurring computations of two-counter machines with the code for finite alphabets by one proposition.

## Related topics

- [HyperLTL satisfiability is Σ¹₁-complete](hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-sigma-1-1-completeness.md)

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>, in the numbering of arXiv:2303.16699v5, Theorem 3.4 and its proof (not read; unverified), for the theorem, with a reduction from a tiling problem.

The form for every nonempty finite set of propositions and the reduction are derived here.
