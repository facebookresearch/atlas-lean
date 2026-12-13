# Validity in the logic of functional dependence with independence atoms is undecidable

Let $(V, \mathit{Pred}, \mathit{ar})$ be the vocabulary fixed below. The logic LFDI is the set of formulas of the [logic of functional dependence](../logic-of-functional-dependence.md) extended with the independence atoms $I_X y$, for finite sets $X \subseteq V$ and variables $y \in V$, that are valid: true at every admissible assignment of every dependence model. LFDI is undecidable: membership of a formula in LFDI is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that $V$ is a set of at least three variables, enumerated as $v_0, v_1, \dots$ (finitely or infinitely many); that $\mathit{Pred}$ consists of predicate symbols $P^n_k$ for all $n, k \in \mathbb{N}$, with $\mathit{ar}(P^n_k) = n$; and that the formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "Theorem 6.10 The modal logic LFDI is undecidable." (p. 982), where LFDI "consists of LFD extended with the basic independence modalities $I_X y$." (p. 982). Its proof "uses the undecidability of the three-variable fragment of many-sorted first-order logic." (p. 982), whose "satisfiability problem is known to be undecidable, [45]." (p. 976), where [45] is "Henkin, L., Monk, D., Tarski, A. (1971). Cylindric algebra Part I. Amsterdam: North-Holland." (p. 1004). It states the decidability of LFD as "Theorem 4.11 Validity for formulas of LFD on dependence models is decidable." (p. 969). The source fixes neither the vocabulary nor a coding of formulas, and does not define undecidability; the page adds the vocabulary, the coding, and the reading of "LFDI is undecidable" as the undecidability of validity above.

## Depends on

- [Logic of functional dependence](../logic-of-functional-dependence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A three-variable many-sorted formula is satisfiable if and only if its translation is satisfiable with global independence](three-variable-satisfiability-reduces-to-lfdi.md)
- [Translation of three-variable many-sorted formulas into LFD](translation-of-three-variable-formulas-into-lfd.md)
- [The three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The proof uses the undecidability of satisfiability for the [three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md), which the source cites to Henkin, Monk and Tarski, *Cylindric algebras, Part I* (1971), without a theorem or page, and which no page states. A good expansion adds a page for that result, on a settled source that states it for this fragment or for a fragment that a source shows to match, and lists it under `## Proof depends on`. The following are leads, not proofs: the undecidability of $\mathbf{S5}^3$, the logic of products of three S5 frames, stated on [Every set of n-modal formulas between Kⁿ and S5ⁿ is undecidable for n ≥ 3](../products-of-modal-logics/modal-logics-between-k-k-k-and-s5-s5-s5/logics-between-kn-and-s5n-are-undecidable.md) (Hirsch, Hodkinson and Kurucz) and on [Logics between the commutator and the product of n copies of S5 are undecidable for n ≥ 3](../products-of-modal-logics/logics-between-commutator-and-product-of-s5.md) (Maddux); and Kurucz's chapter "Combining modal logics", whose Section 3.2 relates first-order validity of the $n$-variable formulas without equality, constants or function symbols whose atoms are $P(x_1, \dots, x_n)$ to $\mathbf{S5}^n$, and whose Proposition 13 says that $\mathbf{S5}^n$ is the logic of the products of $n$ copies of one universal frame. No source read takes the step from those products of one set to standard models in which each variable has its own range.

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 4.3, p. 969 (Theorem 4.11), Section 5.3, p. 976 (the proof of Fact 5.16), Section 6.3, p. 982 (Theorem 6.10 and its proof), and the references, p. 1004.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers: Section 3.1, Proposition 13, p. 11 of the copy, and Section 3.2, pp. 13–14 of the copy (the leads named under `## Expansion`).
