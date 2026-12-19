# Universality for loop-free nine-state integer weighted automata

Consider a finite complete nondeterministic automaton with nine states, a finite input alphabet, integer transition weights and no transition from a state to itself. There is exactly one final state, distinct from the initial state. An infinite word is accepted if some run on it reaches that final state with accumulated weight zero. The weight starts at zero. Even under these restrictions, no algorithm decides whether the automaton accepts every infinite input word.

## Proof idea

The reduction starts with the five-state automata of the universality theorem. It keeps $q_0$ as the initial state and $\{q_4\}$ as the final-state set. Each of the four states other than $q_0$ gets a copy, and traversing an old self-loop now switches copies, retaining the input letter and its weight. The copy of $q_4$ is not a second final state.

## Depends on

- [Integer weighted automata on infinite words](../../weighted-and-counter-omega-automata/integer-weighted-automata-on-infinite-words/integer-weighted-automata-on-infinite-words.md)
- [Universality](../../weighted-and-counter-omega-automata/integer-weighted-automata-on-infinite-words/is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of integer weighted automata on infinite words is undecidable](../../weighted-and-counter-omega-automata/integer-weighted-automata-on-infinite-words/universality-of-integer-weighted-automata-on.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §2, “Weighted automata,” and §4.1, Lemma 6 and its proof.
