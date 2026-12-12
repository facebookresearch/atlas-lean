# The Markov chain of a probabilistic counter machine

Finite control, counter, and
transition sets are enumerated by `Fin`; zero tests and ordinary transitions have disjoint
indices. Weights are positive computable integers, represented by constants, natural-number
polynomial coefficients, or a program certified to return a positive weight on every input.
Polynomial weights have a positive constant term and are evaluated directly at natural-number
counter values; their evaluations are positive natural numbers.

The chain on control/counter configurations uses `transitionProbability`: enabled transitions
fire in proportion to their weights, contributions to the same successor are added, and a
deadlock has a probability-one self-loop. The supplied initial configuration ensures the
state space is nonempty. Empty labels express the source's unlabeled chain.

## Sources

- A. Finkel, S. Haddad, and L. Ye, "About decisiveness of dynamic probabilistic models", CONCUR 2023, LIPIcs 279, paper 14, doi:10.4230/LIPIcs.CONCUR.2023.14; arXiv:2305.19564v1, §§2–4, Definitions 6 and 11.
