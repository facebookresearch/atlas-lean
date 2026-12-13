# Automata with delay blocks

A delay block lets a transition schedule a letter now for output later. Emptiness asks whether any run reaches an accepting location; universality asks whether every finite word appears after the output timestamps are erased.

## Model and languages

- [Finite automata with delay blocks](delay-block-automaton.md)
- [Timed output language of a delay-block automaton](timed-output-language.md)
- [Untimed output language of a delay-block automaton](untimed-output-language.md)
- [Regular automata as zero-delay automata](zero-delay-simulation.md)
- [Untimed delay-block languages are closed under union](untimed-union.md)

## Worked example

In Example 2 and Figure 2 of Chatterjee, Henzinger and Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370) ([extended version, §1](https://arxiv.org/abs/1207.7019v4)), each trip around a cycle schedules $a,b,c$ in that order with delays $0,1,2$. There are no ticks, and the start is the only accepting location. After $n$ trips all the $a$'s appear at time $0$, all the $b$'s at time $1$, and all the $c$'s at time $2$. Erasing the timestamps gives the language $\{a^n b^n c^n:n\ge 0\}$.

## Turing-machine prerequisites for the reduction

- [The single-tape Turing machine for computation histories](computation-history-machine.md)
- [Accepting computation histories and legal steps](accepting-computation-history.md)
- [Acceptance of a given input by a Turing machine is undecidable](turing-machine-input-acceptance.md)
- [Emptiness of the language accepted by a Turing machine is undecidable](turing-machine-language-emptiness.md)

## Decision problems

- [Emptiness of a delay-block automaton in linear time](linear-time-emptiness.md)
- [Generating invalid computation histories with delay blocks](invalid-computation-histories.md)
- [Universality of the untimed output language is undecidable](untimed-universality.md)
- [Equality of an untimed delay-block language to a regular language is undecidable](equality-to-regular-language.md)
- [Inclusion of one untimed delay-block language in another is undecidable](inclusion-of-untimed-languages.md)
