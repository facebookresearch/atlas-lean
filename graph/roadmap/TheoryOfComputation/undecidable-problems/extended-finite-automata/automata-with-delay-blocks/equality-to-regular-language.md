# Equality of an untimed delay-block language to a regular language is undecidable

Given an automaton with delay blocks $A$ and a finite automaton specifying a regular language $R$ over the same alphabet $\Sigma$, it is undecidable whether $U(A)=R$. Equality here compares finite words: $U(A)$ is obtained by erasing timestamps from the outputs of $A$.

## Depends on

- [Untimed output language of a delay-block automaton](untimed-output-language.md)
- [Language accepted by a finite automaton](../../../decision-procedures/encoded-finite-automata/language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of the untimed output language is undecidable](untimed-universality.md)

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §5.1, Corollary 1 after Proposition 14 and Theorem 3(2).
