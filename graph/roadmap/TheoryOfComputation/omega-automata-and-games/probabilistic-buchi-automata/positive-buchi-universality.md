# Universality of positive probabilistic Büchi automata is undecidable

Given a finite probabilistic automaton over a finite alphabet $\Sigma$, with rational initial and successor distributions and designated accepting states $F$, no algorithm decides whether, for **every** word $w\in\Sigma^\omega$, the set of runs visiting $F$ infinitely often has positive probability. The probability is taken separately on each word.

## Proof idea

Baier, Bertrand and Größer use effective complementation: the positive language of the complement automaton is universal exactly when the original positive language is empty.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of positive probabilistic Büchi automata is undecidable](positive-buchi-emptiness.md)
- [Effective complementation of a positive probabilistic Büchi language](effective-positive-buchi-complementation.md)

## Sources

- C. Baier, N. Bertrand and M. Größer, [“On Decision Problems for Probabilistic Büchi Automata”](https://doi.org/10.1007/978-3-540-78499-9_21), FoSSaCS 2008, Corollary 1 (universality) and the paragraph preceding it.
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Corollary 7.4, Remark 7.5 (rational coefficients), and proof of Corollary 8.2 (total automata).
