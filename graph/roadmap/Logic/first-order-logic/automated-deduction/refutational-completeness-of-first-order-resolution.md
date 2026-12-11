# Refutational completeness of first-order resolution

Let $N$ be a possibly infinite set of first-order clauses without built-in equality. Each clause is a finite multiset of literals, read as its universal closure, and domains are nonempty. Any binary predicate named like equality is treated as an ordinary predicate. With binary resolution and factoring using most general unifiers, $N$ is unsatisfiable if and only if there is a **finite derivation of the empty clause** from $N$. Premises of an inference are renamed apart as necessary, even when using two variants of the same clause.

## Proof idea

Let $N^*$ be the closure of $N$ under the rules, up to renaming. If the signature has no constant, adjoin a fresh one for the grounding argument. Satisfiability is unchanged: a nonempty model can interpret the new constant, and a model of the expanded language restricts to one of the original language.

By the [lifting lemma](lifting-lemma-for-first-order-resolution.md), the ground instances of $N^*$ are saturated under ground resolution and factoring. If $N^*$ omits the empty clause, so do its ground instances: an instance of a nonempty clause is nonempty. The ground model construction then gives a Herbrand interpretation satisfying all those instances. Its elements are ground terms, so [satisfaction of all ground instances implies satisfaction of the clauses themselves](../superposition/term-generated-models-of-ground-instances.md). This interpretation satisfies $N^*$ and hence $N$.

Thus if $N$ is unsatisfiable, the empty clause belongs to $N^*$. It occurs at some finite stage of the closure, and each inference has finitely many premises, so it has a finite derivation. Conversely, [soundness of binary resolution and factoring](soundness-of-first-order-binary-resolution-and.md) rules out a model of $N$ if the empty clause has a derivation.

## Depends on

- [Soundness of first-order binary resolution and factoring](soundness-of-first-order-binary-resolution-and.md), for the two inference rules.

## Proof depends on

- [Soundness of first-order binary resolution and factoring](soundness-of-first-order-binary-resolution-and.md).
- [Lifting lemma for first-order resolution](lifting-lemma-for-first-order-resolution.md).
- [Term-generated models of ground instances](../superposition/term-generated-models-of-ground-instances.md): every Herbrand interpretation is term-generated, so Lemma 3.36 applies.
- The model construction for a saturated set of ground clauses not containing the empty clause (Theorem 3.24, used in the proof of Theorem 3.37).

## Related topics

- [Refutation completeness for propositional CNF formulas](../../propositional-logic/resolution/resolution-derivable-nil-of-not-cnf-sat.md). The ground instance set in the argument above need not be finite.

## Sources

- *Automated Reasoning*, Max Planck Institute for Informatics, summer semester 2008, [lecture 10](https://rg1-teaching.mpi-inf.mpg.de/autrea-ss08/script/lecture10.pdf), pp. 67–69: Corollary 3.34 (lifting saturation); Lemmas 3.35–3.36 and Theorem 3.37 (Herbrand models); Theorem 3.39 (the saturated case); proof of Theorem 3.40 (finite derivation from the closure). The proof of Theorem 3.37 on p. 68 invokes Theorem 3.24 for the ground model construction and Lemma 3.36 to pass back to the clauses.
- K. Chvalovský, [Logical Reasoning and Programming, Lecture 7](https://cw.fel.cvut.cz/b251/_media/courses/lup/lup7.pdf), 3 November 2025, slide 3, “Herbrand models”: the convention of adjoining a fresh constant when there are no constants.
