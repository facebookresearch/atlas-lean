# The expected value of a nondeterministic LimAvg-automaton is uncomputable

Given a nondeterministic LimAvg-automaton $A$ with rational transition weights and a finite-state Markov chain $M$ with rational probabilities generating infinite words, no Turing machine computes the exact expected word value $\mathbb E_M(A)$ in any representation of numbers with decidable equality. This holds even for independent, uniformly distributed letters.

The word value is the infimum, over its infinite runs, of the limsup of the prefix-average weights, with value $+\infty$ if there is no infinite run.

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [The uniform law on infinite words](../uniform-word-law.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of quantitative universality for min-plus integer automata](../tropical-automata-and-matrices/universality-of-min-plus-integer-automata.md)
- [Testing Sum-automaton universality by two reset expectations](sum-universality-by-reset-expectations.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §2, including §§2.1–2.2, pp. 5–7 (inputs and expectation); §4, Theorem 7(2) and its proof, pp. 12–13.
