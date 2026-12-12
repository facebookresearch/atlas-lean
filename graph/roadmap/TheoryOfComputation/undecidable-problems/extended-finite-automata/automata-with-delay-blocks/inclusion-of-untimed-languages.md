# Inclusion of one untimed delay-block language in another is undecidable

Given two automata with delay blocks $A$ and $B$ over the same alphabet $\Sigma$, it is undecidable whether $U(A)\subseteq U(B)$. The inclusion asks about the untimed finite words of the two automata, not about inclusion of their timestamped outputs.

## Proof idea

Corollary 2 takes an automaton whose untimed output is $\Sigma^*$ for the **left** side. Inclusion then holds exactly when the automaton on the **right** is universal.

## Depends on

- [Untimed output language of a delay-block automaton](untimed-output-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of the untimed output language is undecidable](untimed-universality.md)
- [Regular automata as zero-delay automata](zero-delay-simulation.md)

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §5.1, Corollary 2 and its proof, Theorem 3(2); §3, Proposition 2.
