# Emptiness of almost-sure probabilistic co-Büchi automata is undecidable

The input is a finite probabilistic automaton with a finite alphabet $\Sigma$, rational initial and successor distributions, and a set $F$ of good states. No algorithm decides whether its almost-sure co-Büchi language is empty. This language contains an infinite word $w\in\Sigma^\omega$ exactly when, with probability one over runs on $w$, there is a time after which the run remains in $F$. The time may depend on the run.

## Proof idea

In the proof of Corollary 8.2(b), Baier, Größer and Bertrand take a total automaton with trivial observation, so a deterministic observation-based choice of letters amounts to one input word. Some word stays in $F$ eventually with probability one exactly when the positive Büchi language for the complementary accepting set is not universal.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of positive probabilistic Büchi automata is undecidable](positive-buchi-universality.md)
- [Positive Büchi and almost-sure co-Büchi are dual on a total automaton](buchi-co-buchi-probability-duality.md)

## Sources

- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Remark 3.2 and proof of Corollary 8.2(b) (trivial observation and the complement of positive Büchi universality).
- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §§2 and 5 (Boolean co-Büchi special case and the undecidability result).
