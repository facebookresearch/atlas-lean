# Series-parallel rationality is undecidable for finite pomset automata

Given a finite pomset automaton $A$ over a finite alphabet and a state $q$ of $A$, let $L_A(q)$ be the pomset language accepted from $q$. It is undecidable whether $L_A(q)$ is series-parallel rational, that is, whether some series-parallel rational expression denotes exactly $L_A(q)$.

## Depends on

- [Pomset automata, their state languages, and series-parallel rational expressions](pomset-automata-and-series-parallel-rational-lan.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Regularity of context-free languages is undecidable](../../undecidable-problems/regularity-problem-for-context-free-languages/exists-not-tm2-decidable-is-regular.md)
- [Transition tables for the automaton of a pomset grammar](grammar-to-automaton-transition-tables.md)
- [A finite pomset automaton accepts the language of a given grammar](exists-finite-pa-of-grammar.md)
- [A series-parallel rational expression denoting only words denotes a rational word language](rational-expression-on-words.md)
- [Kleene's theorem for word languages](../automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, “On series-parallel pomset languages: Rationality, context-freeness and automata,” *Journal of Logical and Algebraic Methods in Programming* 103 (2019), 130–153, [doi:10.1016/j.jlamp.2018.12.001](https://doi.org/10.1016/j.jlamp.2018.12.001). [arXiv:1812.03058v2](https://arxiv.org/abs/1812.03058v2), Corollary 6.2(ii) and the finiteness condition immediately preceding it; Definitions 2.7–2.8 and 3.2 for expression denotations and state languages.
