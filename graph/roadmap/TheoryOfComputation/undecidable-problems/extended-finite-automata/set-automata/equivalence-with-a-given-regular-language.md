# Equivalence with a given regular language is not semi-decidable for nondeterministic set automata

The input consists of a nondeterministic set automaton $A$ and a finite automaton $D$ presenting a regular language over the same finite alphabet $\Sigma$. No algorithm on such descriptions halts and answers yes exactly for pairs with $L(A)=L(D)$, that is, pairs accepting the same words of $\Sigma^*$. The comparison automaton $D$ is supplied as input.

## Depends on

- [Set automata](set-automata.md)
- [Language accepted from a DFA state](../../../regular-languages/automata-and-expressions/kleene-s-theorem/from-state.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Universality of nondeterministic set automata is not semi-decidable](universality.md)
- [Recognizability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, Theorem 3](https://arxiv.org/pdf/1704.03730v2#page=3), restating Kutrib, Malcher and Wendlandt.
- M. Krötzsch, T. Masopust and M. Thomazo, [“On the complexity of universality for partially ordered NFAs”](https://doi.org/10.4230/LIPIcs.MFCS.2016.61), MFCS 2016, §1, p. 61:3. This is an analogy: universality gives a lower bound for inclusion and equivalence of **partially ordered NFAs**. The set-automaton result is the theorem of Kutrib, Malcher and Wendlandt cited above.
