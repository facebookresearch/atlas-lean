# Universal sampled universality for one-clock Büchi automata

Let $A$ be a nondeterministic one-clock Büchi automaton on a finite alphabet $S$. Given $n\geq1$, a sampled word on the $1/n$ grid is an infinite sequence $(a_i,t_i)_{i\geq1}$ with $a_i\in S$ and nondecreasing timestamps $t_i\in\{k/n:k\in\mathbb N\}$. The grid includes zero; the words retain their timestamps. An input word is accepted if **some** run visits accepting locations infinitely often.

It is undecidable whether, **for every** positive integer $n$, $A$ accepts **every** infinite word on that grid. This is the infinite-word, timed version of universal sampled universality, not the question whether some sampling period suffices to realize all untimed words.

## Proof idea

Abdulla, Krčál and Yi use a one-clock automaton to detect violations of the encoding of a recurrent channel computation. The encoding requires distinct event times. On any one sampling grid, such a word has a bound on the number of events in a unit interval; this supplies the space bound in the source problem.

## Depends on

- [One-clock automata on rational timed words](rational-one-clock-specifications.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded recurrent computations with channel insertion errors](bounded-channel-recurrence.md)

## Sources

- P. A. Abdulla, P. Krčál and W. Yi, [“Sampled Universality of Timed Automata”](https://doi.org/10.1007/978-3-540-71389-0_2), FoSSaCS 2007, LNCS 4423, pp. 2–16, §2 (sampled time domains and timed universality), §6, Theorem 3 (infinite-trace case and one-clock construction).
- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §3, p. 64:8 (sampled universality as the source problem for Theorem 6).
