# Emptiness of positive probabilistic Büchi automata is undecidable

The input is a finite probabilistic Büchi automaton over a finite alphabet $\Sigma$, with a rational initial distribution, rational successor distributions at each state and letter, and accepting states $F$. No algorithm decides whether its positive language is empty: whether there is **no** infinite word $w\in\Sigma^\omega$ for which the runs visiting $F$ infinitely often have positive probability.

## Proof idea

Baier, Größer and Bertrand give an alternative reduction from the value-1 problem for probabilistic automata on finite words. A fresh input separator lets the Büchi automaton restart after a successful finite block. The resulting positive Büchi language is nonempty exactly when finite words can have acceptance probability arbitrarily close to one.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The value-1 problem for probabilistic automata is undecidable](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/value-1-problem-for-probabilistic-automata.md)

## Sources

- C. Baier, N. Bertrand and M. Größer, [“On Decision Problems for Probabilistic Büchi Automata”](https://doi.org/10.1007/978-3-540-78499-9_21), FoSSaCS 2008, Theorem 2.
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Theorem 7.2 and Remark 7.3 (value-1 reduction), Remark 3.2 (rational inputs), and proof of Corollary 8.2 (equivalent total automata).
