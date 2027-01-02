# Emptiness for nondeterministic two-counter automata without input is undecidable

An automaton has a finite set $Q$ of states, a start state $q_0 \in Q$, a set $F \subseteq Q$ of accepting states and
two counters holding nonnegative integers. It reads no input. For each state and each pair of zero-test outcomes,
a finite table lists the possible moves. Each move specifies the next state and an increment in $\{-1,0,1\}$ for
each counter. A move may not decrement a zero counter.

An accepting computation is a finite sequence of configurations starting at $(q_0,0,0)$, following the table at
every step and ending in a state in $F$, with no condition on the final counter values. Zero steps suffice if
$q_0 \in F$.

**Theorem.** No algorithm decides from the description of such an automaton whether its set of accepting computations is empty.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with length constraints is undecidable", CPM 2025, LIPIcs 331, paper 4, doi:10.4230/LIPIcs.CPM.2025.4, arXiv:2411.06904v2, Appendix A (transition relation, acceptance and undecidability of emptiness).
