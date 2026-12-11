# The co-Büchi reduction from universal termination

For a deterministic co-Büchi Parikh automaton, nonemptiness asks whether some infinite word has a run whose state lies in the accepting set and whose accumulated vector lies in the semilinear constraint at every sufficiently large prefix length. Unlike safety acceptance, this allows a finite initial segment of failing prefixes.

Guha, Jecker, Lehtinen and Zimmermann approach this question via *universal termination*: does a decrement-guarded two-counter machine halt from every configuration, allowing any initial line and any two natural counter values? Their proposed reduction reads the machine's penultimate-instruction checker with co-Büchi acceptance.

## Expansion

The proof uses an increment line for each counter. Starting from a proposed nonterminating run with initial counter values $c_0,c_1$, it prefixes the line sequence with $c_0$ copies of an increment line for counter zero and $c_1$ copies of an increment line for counter one. These letters encode the proposed starting values; co-Büchi acceptance tests only the eventual tail.

For the reverse direction, the task is to establish a reduction in which an accepted word yields a nonterminating run starting at some line with two **natural-number** counter values. The line and both values must describe a configuration of the machine, even though a finite initial segment of the word need not pass the checker.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Step errors in line-number traces of guarded two-counter machines](line-number-step-errors.md)
- [A Parikh automaton checking the penultimate instruction](penultimate-instruction-checker.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, §3, p. 40:5 (co-Büchi acceptance), Theorem 13(4), p. 40:9, and Appendix A.1, pp. 40:18–40:19 (universal termination and the proposed reduction).
