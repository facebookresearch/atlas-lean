# Equivalence and rationality of pomset automata are undecidable

In both problems the input includes a finite [pomset automaton](pomset-automaton-data.md)
$A$ over a finite alphabet. There is no well-nestedness requirement. Write $L_A(q)$ for the language of pomsets
accepted at state $q$.

**Theorem.** Neither of the following problems is decidable:

1. **Equivalence.** Given $A$ and two states $q, q'$ of $A$, is $L_A(q) = L_A(q')$?
2. **Rationality.** Given $A$ and a state $q$ of $A$, does some series-parallel rational expression denote $L_A(q)$?

## Depends on

- [Pomset automaton data](pomset-automaton-data.md)
- [Language accepted at a state of a pomset automaton](pomset-automata-and-series-parallel-rational-lan.md)
- [Series-parallel rational languages](series-parallel-rational-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite pomset automata for context-free pomset grammars](exists-finite-pa-of-grammar.md)
- [Words as finite totally ordered pomsets](exists-word-iff.md)
- [Kleene's theorem for word languages](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Equivalence of context-free grammars is undecidable](../../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-language-eq.md)
- [Regularity of context-free languages is undecidable](../../../undecidable-problems/regularity-problem-for-context-free-languages/exists-not-tm2-decidable-is-regular.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Informally uses

- [Context-free pomset grammars for finite pomset automata](exists-grammar-of-finite-pa.md)

## Remarks

The source's claims beyond the statement above.

Kappé et al. (arXiv:1812.03058v2, Lemma 2.9(i), p. 6) state that if a series-parallel rational expression denotes only
words, then an ordinary regular expression denotes the same word language.

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, "On series-parallel pomset languages: rationality, context-freeness and automata", *Journal of Logical and Algebraic Methods in Programming* 103:130–153, 2019, doi:10.1016/j.jlamp.2018.12.001; Corollary 6.2 of the version arXiv:1812.03058v2, with Theorem 6.1 and its proof.
