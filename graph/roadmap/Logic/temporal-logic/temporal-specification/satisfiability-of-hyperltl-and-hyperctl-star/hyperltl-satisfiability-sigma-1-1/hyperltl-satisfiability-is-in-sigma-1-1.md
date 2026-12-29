# HyperLTL satisfiability is in Σ¹₁

Draw atomic propositions and trace variables from fixed countably infinite sets, and encode [HyperLTL](../../hyperltl.md) sentences, each over the finitely many atomic propositions it contains, as natural numbers through a coding computable in both directions: from a number one can compute whether it encodes a sentence and, if so, the sentence, and the code of a sentence is computable from the sentence. A sentence $\varphi$ is *satisfiable* when some set $T$ of traces over the atomic propositions of $\varphi$ satisfies it; $T$ may be any set of traces, finite or infinite, the empty set included. The set of codes of satisfiable sentences is in the [analytical class $\Sigma^1_1$](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md).

## Depends on

- [HyperLTL](../../hyperltl.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Satisfiable HyperLTL sentences have countable models](countable-models-of-hyperltl.md)
- [The pairing function is computable](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md) — coding the traces, the Skolem functions and the expansion as one oracle.

## Expansion

This page becomes ready once:

- A computable bijection between the finite sequences of natural numbers and the natural numbers (proof prerequisite; not yet stated)
- Skolem functions for a model of a HyperLTL sentence (proof prerequisite; not yet stated)

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 2 (p. 3:4), Section 2.3 (p. 3:6) and Section 3.1 (Lemma 3.2 and its proof, pp. 3:6–3:7).
