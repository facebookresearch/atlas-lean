# Soundness of Kleene's slash for Heyting arithmetic

Let $\Gamma$ be a set of closed formulas of the language of [Heyting arithmetic](../../heyting-arithmetic.md) (possibly empty) such that $\Gamma \mid C$ holds in [Kleene's slash for Heyting arithmetic](kleene-s-slash-for-heyting-arithmetic.md) for every $C \in \Gamma$. Then for every formula $A$ of the language of $\mathrm{HA}$,

$$\mathrm{HA} + \Gamma \vdash A \implies \Gamma \mid A.$$

## Depends on

- [Heyting arithmetic](../../heyting-arithmetic.md)
- [Kleene's slash for Heyting arithmetic](kleene-s-slash-for-heyting-arithmetic.md)

## Proof depends on

- [Gödel's Hilbert-type system for intuitionistic predicate logic](goedel-s-hilbert-system-for-intuitionistic-predicate-logic.md)
- [Equivalence of natural deduction and Spector's Hilbert-type system](equivalence-of-natural-deduction-and-spector-s-system.md)
- [Equivalence of Spector's and Gödel's Hilbert-type systems](equivalence-of-spector-and-goedel-hilbert-systems.md)
- [Invariance of derivability and Kleene's slash under replacing closed terms by numerals](closed-term-substitution-invariance-for-kleene-s-slash.md)

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter III, §1, Theorem 3.1.4, pp. 176–177 (proved by induction on derivations in Gödel's formalization of HA, Chapter I, §1, 1.1.4, p. 4, and §3, 1.3.3, p. 18, which is equivalent to natural deduction by 1.1.5 and 1.1.11–1.1.12, pp. 4–6 and 12–13).
