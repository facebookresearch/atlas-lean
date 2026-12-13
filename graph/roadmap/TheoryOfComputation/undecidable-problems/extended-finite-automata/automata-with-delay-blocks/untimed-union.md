# Untimed delay-block languages are closed under union

For two automata with delay blocks $A_1,A_2$ over the same output alphabet, there is an automaton with delay blocks $A$ over that alphabet such that $U(A)=U(A_1)\cup U(A_2)$, where $U$ denotes the untimed output language.

## Proof idea

Proposition 5 of the source takes disjoint copies of the two automata and adds a new start location with a silent transition to each original start. The choice produces no output and consumes no time. The construction gives the union already for timed words; Theorem 2 states the untimed closure property.

## Depends on

- [Untimed output language of a delay-block automaton](untimed-output-language.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §4, Proposition 5 and Theorem 2.
