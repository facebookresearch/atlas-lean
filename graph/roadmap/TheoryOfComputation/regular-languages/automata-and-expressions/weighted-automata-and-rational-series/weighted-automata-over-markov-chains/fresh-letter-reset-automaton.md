# The fresh-letter reset of a Sum-automaton

Let $A$ be a Sum-automaton over a finite alphabet $\Sigma$ and let $\#$ be a letter not in $\Sigma$. Its reset automaton $A_\infty$ is a LimAvg-automaton over $\Sigma\cup\{\#\}$. It keeps the states, initial states and weighted transitions of $A$ and adds a transition labeled $\#$ of weight zero from each final state of $A$ to each initial state of $A$.

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7(2), p. 13 (the weight-zero transitions); §3.2, proof of Theorem 6(2), p. 11 (the extended alphabet).
