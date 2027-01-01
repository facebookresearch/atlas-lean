# Simultaneous undecidability for totally real fields in the p-adic numbers

For each rational prime $p$ there are uncountably many pairwise non-isomorphic totally real fields $L$ of algebraic numbers admitting an embedding in $\mathbb Q_p$ for which both assertions below hold. Here $L$ is algebraic over $\mathbb Q$, every embedding $L\hookrightarrow\mathbb C$ has real image and $\mathcal O_L$ denotes the integral closure of $\mathbb Z$ in $L$.

1. The subset $\mathbb Z$ of $\mathcal O_L$ is Diophantine over $\mathcal O_L$. Hilbert's tenth problem over $\mathcal O_L$ is undecidable: no algorithm decides whether a polynomial in finitely many variables with coefficients in $\mathcal O_L$ has a zero in $\mathcal O_L$. The coefficients are given by algebraic-number codes promised to represent elements of $\mathcal O_L$; the problem does not ask for a membership test or assume a computable presentation of $\mathcal O_L$.
2. The ring $\mathbb Z$ is first-order definable in the field $L$ in the language of rings. The first-order theory of $L$ in that language is undecidable.

## Depends on

- [Prime number](../../primes-primality/prime-number.md)
- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)
- [The field of p-adic numbers](../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Hilbert's tenth problem over a ring of algebraic numbers](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-tenth-decidable-algebraic.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finitely many algebraic elements generate a finite extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md)
- [Local degrees sum to the global degree](../../algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/sum-finrank-adic-completion-places-over.md)
- [Totally real fields with a split prime and finitely generated elliptic curve points](totally-real-fields-with-a-split-prime-and-finitely-generated-points.md)
- [The local degree is the product of ramification index and inertia degree](../../algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/finrank-adic-completion-eq-ramification.md)
- [Defining the integers over rings of integers of totally real fields, clause 1](h10-over-infinite-totally-real-fields.md)
- [Defining the integers using one completely bounded prime and an elliptic curve](one-bounded-prime-and-elliptic-curve-points.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Lagrange's four-square theorem](../../quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [The halting problem is recognizable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [The first-order theory of the ring of integers is undecidable](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/the-ring-of-integers-has-undecidable-theory.md)

## Expansion

In the split-prime family keep only fields of infinite degree over $\mathbb Q$, discarding the countably many number fields before applying Theorem 8.5. Along a cofinal tower of finite subfields choose successive places extending the previous ones above $p$. Check that the canonical degree-one completions give compatible embeddings into $\mathbb Q_p$. Use complete splitting at every place, not merely the chosen embedding, to verify complete boundedness. Apply both definitions to the same remaining fields and give the reductions for each fixed field.

## Sources

- B. Mazur and K. Rubin, with an appendix by M. Larsen, [*Diophantine stability*](https://doi.org/10.1353/ajm.2018.0014), Amer. J. Math. 140 (2018), 517–616, [arXiv:1503.04642v3](https://arxiv.org/pdf/1503.04642v3#page=10), Corollary 1.6, pp. 2 and 10, and its proof in §4, p. 10, both conclusions for one family.
- A. Shlapentokh, [*Rings of algebraic numbers in infinite extensions of $\mathbb Q$ and elliptic curves retaining their rank*](https://doi.org/10.1007/s00153-008-0118-y), Arch. Math. Logic 48 (2009), 77–114, [arXiv:0705.4324v1](https://arxiv.org/pdf/0705.4324v1#page=5), Definition 1.1, p. 1, and Main Theorem A, p. 5, restated in Theorem 5.6, p. 12, for the Diophantine definition, not a presentation of each ring.
- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), Israel J. Math. 226 (2018), 579–633, [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3#page=35), §8, Theorem 8.5, p. 35, for the field assertion.
