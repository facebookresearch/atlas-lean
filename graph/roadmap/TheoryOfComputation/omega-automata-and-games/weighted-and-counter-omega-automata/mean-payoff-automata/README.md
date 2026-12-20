# Mean-payoff automata

A mean-payoff automaton assigns a real value to each infinite word. Quantitative emptiness asks whether **some** word reaches a threshold; universality asks whether **every** word does. For deterministic mean-payoff automata these two tests, pointwise inclusion and pointwise equivalence are all decidable. With nondeterministic choices, only emptiness remains decidable; with alternating choices, all four problems are undecidable.

## Word values

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)
- [Word values of alternating mean-payoff automata](alternating-word-value.md)

## From blind games to nondeterministic automata

- [Blind mean-payoff games](blind-mean-payoff-games.md)
- [A positive worst-case payoff in a blind game is undecidable](positive-blind-game-payoff.md)
- [The dual threshold problem for blind mean-payoff games](dual-blind-game-threshold.md)
- [Universality is undecidable for nondeterministic mean-payoff automata](nondeterministic-universality.md)
- [Inclusion is undecidable for nondeterministic mean-payoff automata](nondeterministic-inclusion.md)
- [Nondeterministic mean-payoff automata are closed under maximum](nondeterministic-maximum.md)
- [Equivalence is undecidable for nondeterministic mean-payoff automata](nondeterministic-equivalence.md)

## Alternating automata

- [Universality is undecidable for alternating mean-payoff automata](alternating-universality.md)
- [The threshold transfer to alternating emptiness](alternating-emptiness-transfer.md)
- [Emptiness is undecidable for alternating mean-payoff automata](alternating-emptiness.md)
- [Inclusion is undecidable for alternating mean-payoff automata](alternating-inclusion.md)
- [Equivalence is undecidable for alternating mean-payoff automata](alternating-equivalence.md)

Mean-payoff automaton *expressions* are a different class: they start from deterministic mean-payoff automata and are closed under pointwise maximum, minimum, sum and numerical complement. Chatterjee and coauthors give a $4\mathrm{EXPTIME}$ upper bound for all four decision problems on these expressions.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§1–2, Table 1, and §5, Theorems 4–5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5.
