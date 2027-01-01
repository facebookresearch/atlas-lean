# HyperLTL satisfiability is Σ¹₁-hard

Draw atomic propositions and trace variables from fixed countably infinite sets, and encode [HyperLTL](../../hyperltl.md) sentences, each over the finitely many atomic propositions it contains, as natural numbers through a coding computable in both directions: from a number one can compute whether it encodes a sentence and, if so, the sentence, and the code of a sentence is computable from the sentence. A sentence $\varphi$ is *satisfiable* when some set $T$ of traces over the atomic propositions of $\varphi$ satisfies it; $T$ may be any set of traces, finite or infinite, the empty set included. The set of codes of satisfiable sentences is [$\Sigma^1_1$-hard under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): every problem in $\Sigma^1_1$ many-one reduces to it.

## Depends on

- [HyperLTL](../../hyperltl.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring quadrant tilings reduce to HyperLTL satisfiability](recurring-quadrant-tilings-to-hyperltl.md)
- [Boolean combinations of HyperLTL sentences are equivalent to HyperLTL sentences](boolean-combinations-of-hyperltl-sentences.md)
- [The recurring tiling problem for the quadrant is Σ¹₁-complete](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurring-quadrant-tiling-is-sigma-1-1-complete.md)
- [Many-one reducibility is transitive](../../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.2 (Lemma 3.3 and its proof, pp. 3:7–3:8).
