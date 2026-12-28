# A fixed finite set of special non-logical axioms with undecidable derivability

**Theorem (Buszkowski).** There is a finite set $\mathcal A$ of special non-logical axioms such that derivability in the [right-division calculus $\mathbf{L}_{/} + \mathcal A$](special-nonlogical-axioms.md) is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which sequents, with types built from primitive types by $/$ alone, are derivable in $\mathbf{L}_{/} + \mathcal A$. The set $\mathcal A$ is fixed, and only the sequent is the input.

## Depends on

- [The Lambek calculus with special non-logical axioms](special-nonlogical-axioms.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lambek grammars with special non-logical axioms generate the languages of generative grammars](generative-grammar-languages.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)
- [A binary normal form for unrestricted grammar reachability](../relevant-lambek-undecidability/binary-grammar-normal-form.md): its productions have the forms that the representation theorem allows, and its language is that of the original grammar without the empty word.
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Searching a computable list with a computable test is computable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md): a word has only finitely many choices of assigned types.

## Expansion

The source obtains the theorem from the [representation by Lambek grammars](generative-grammar-languages.md) and the existence of undecidable recursively enumerable languages (p. 17): a decision procedure for $\mathbf{L}_{/} + \mathcal A$ would decide membership in the language of a grammar using $\mathcal A$. The remaining prerequisite is a page stating that some recursively enumerable language over a finite alphabet is undecidable; one candidate is the set of words that rewrite to the fixed word of the [three-rule semi-Thue system with an undecidable individual word problem](../../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/a-three-rule-semi-thue-system-has-undecidable.md). The [undecidability of the halting problem](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md) on the graph is stated for partial recursive codes, not for words over a finite alphabet.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §8, p. 17 (Theorem 10 and the sentence before it, which derives it from undecidable recursively enumerable languages and credits it to Buszkowski's 1982 paper, its reference [19]).
- W. Buszkowski, *Lambek calculus with nonlogical axioms*, in *Language and Grammar* (C. Casadio et al., eds.), CSLI Lecture Notes 168, 2005, pp. 77–93. Read as the author's copy, <https://buszko.web.amu.edu.pl/NONLOG1.pdf>, whose page numbers are used: §1, p. 3 (some finite set of axioms whose formulas are primitive types or of the form $p / q$ gives an undecidable extension of the Lambek calculus, credited to the 1982 paper) and §3, p. 11 (finite sets of axioms of the forms $p, q \to r$ and $p / q \to r$ generate arbitrary recursively enumerable languages already in the right-division fragment, also credited to the 1982 paper).
