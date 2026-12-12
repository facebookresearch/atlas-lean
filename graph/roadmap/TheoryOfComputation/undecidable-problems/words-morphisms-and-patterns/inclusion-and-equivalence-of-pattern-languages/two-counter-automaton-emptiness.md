# Emptiness of nondeterministic two-counter automata without input

It is undecidable whether a given nondeterministic two-counter automaton without input has an accepting computation. The automaton has finitely many states, an initial state $q_0$, a set $F$ of accepting states, and two counters holding natural numbers. A transition tests each counter for zero and chooses a next state and a change in $\{-1,0,1\}$ for each counter; a zero counter cannot be decremented.

An accepting computation is a nonempty finite sequence of configurations starting at $(q_0,0,0)$, following the transition relation, and ending in a state in $F$, with no restriction on the final counters. In the notation of Nowotka and Wiedenhöft, $\mathrm{ValC}(A)$ is the set of encodings of these computations for the automaton $A$. The emptiness problem asks whether $\mathrm{ValC}(A)=\varnothing$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, Appendix A, pp. 4:18–4:19 (the machine, accepting computations and undecidability, from the deterministic case).
