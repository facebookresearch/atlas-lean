# Regular automata as zero-delay automata

Let $M$ be a finite automaton over $\Sigma$, with one start location and with silent transitions allowed. Form an automaton with delay blocks $A$ on the same locations, start and accepting set. Replace each letter transition by a transition with the same endpoints that schedules the same letter with delay zero. Keep the silent transitions and introduce no ticks. Then the untimed output language $U(A)$ is the language accepted by $M$.

## Proof idea

The runs correspond transition for transition. Since there are neither positive delays nor ticks, all scheduled letters have timestamp zero and retain their order in the run.

## Depends on

- [The language accepted with silent transitions](../../../decision-procedures/encoded-finite-automata/language-2.md)
- [Untimed output language of a delay-block automaton](untimed-output-language.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §3, Proposition 2 and its proof.
