# Two-variable logic on words with the majority quantifier is undecidable

Satisfiability of two-variable first-order logic over finite words with the linear order, extended by a majority quantifier ("at least half of all positions satisfy φ"), is undecidable.

**Logic.** $\mathrm{FO}^2[<]$ is first-order logic over nonempty finite words, whose positions are labelled by sets of letters, with the two variables $x$ and $y$, ranging over positions, the linear order $<$ on positions, equality and unary letter predicates. $\mathrm{FO}^2_{\mathrm{Maj}}[<]$ adds the *majority quantifier*: for a word $w$,

$$
w \models \mathrm{Maj}\,x.\,\varphi \iff \tfrac{|w|}{2} \leq |\{p : w, p \models \varphi[x/p]\}| ,
$$

where $\varphi$ may contain $y$ free. Satisfiability asks whether a sentence has a model, a nonempty finite word (words are nonempty in the source, Section 2.1).

**Theorem (Bednarczyk and Michaliszyn).** The satisfiability problem for $\mathrm{FO}^2_{\mathrm{Maj}}[<]$ is undecidable (Theorem 6.3).

This sharpens Lange's undecidability result for full first-order logic with majority, by bounding the number of variables, and that of Lodaya and Sreejith for $\mathrm{FO}^2[<,\mathrm{succ}]$ with Presburger constraints, since neither successor nor general counting is used.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [LTL with past-majority or most-frequent-letter operators is undecidable](../../../temporal-logic/extensions-of-ltl-with-counting-and-data/ltl-with-past-majority-or-most-frequent-letter.md)
- [A two-variable majority sentence defines shadowy words](shadowy-words-definable-with-majority.md)
- [The translation preserves satisfiability on shadowy words](shadowy-model-translation-correctness.md)
- [The past-half identity $\mathbf H\varphi \equiv \mathbf M\varphi \land \mathbf M\neg\varphi$](../../../temporal-logic/extensions-of-ltl-with-counting-and-data/ltl-with-percentage-operators.md)
- [The guarded translation from past-majority LTL to two-variable majority logic](past-majority-to-two-variable-translation.md)
- [Decidability under mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The remaining premise is that every model of each past-majority LTL formula produced by the two-counter-machine reachability reduction is shadowy. In Section 4.1 the reachability formula includes a conjunct requiring truly shadowy words. Replacing each past-half test by the conjunction of the past-majority tests for its operand and its negation preserves this restriction (Section 2.2 and Corollary 4.7). Thus ordinary satisfiability and shadowy-model satisfiability agree for the reduction outputs. Lemma 6.1 provides the shadowy-word guard in two-variable majority logic, and Lemma 6.2 gives the satisfiability equivalence for the guarded translation, which extends the standard translation of the future-only fragment. Together with the reduction's shadowy-model premise, this equivalence transfers undecidability.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "“Most of” leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, doi:10.1007/978-3-030-71995-1_5; read as arXiv:2007.01233v4, <https://arxiv.org/abs/2007.01233v4>: Theorem 6.3, Lemmas 6.1 and 6.2 and Section 6 of arXiv:2007.01233v4.
