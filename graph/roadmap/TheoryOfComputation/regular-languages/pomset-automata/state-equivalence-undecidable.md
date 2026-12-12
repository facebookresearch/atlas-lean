# State equivalence is undecidable for finite pomset automata

Given a finite pomset automaton $A$ over a finite alphabet and two states $q$ and $q'$ of $A$, let $L_A(q)$ and $L_A(q')$ be the pomset languages accepted from those states. It is undecidable whether $L_A(q)=L_A(q')$.

## Depends on

- [Pomset automata and their state languages](pomset-automata-and-series-parallel-rational-lan.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equivalence of context-free grammars is undecidable](../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-language-eq.md)
- [Words as totally ordered pomsets](exists-word-iff.md)
- [Transition tables for the automaton of a pomset grammar](grammar-to-automaton-transition-tables.md)
- [A finite pomset automaton accepts the language of a given grammar](exists-finite-pa-of-grammar.md)

## See also

- [Series-parallel rationality is undecidable for finite pomset automata](state-language-rationality-undecidable.md)

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, “On series-parallel pomset languages: Rationality, context-freeness and automata,” *Journal of Logical and Algebraic Methods in Programming* 103 (2019), 130–153, [doi:10.1016/j.jlamp.2018.12.001](https://doi.org/10.1016/j.jlamp.2018.12.001). [arXiv:1812.03058v2](https://arxiv.org/abs/1812.03058v2), Corollary 6.2(i) and the finiteness condition immediately preceding it; Definitions 3.1–3.2 for $L_A(q)$.
