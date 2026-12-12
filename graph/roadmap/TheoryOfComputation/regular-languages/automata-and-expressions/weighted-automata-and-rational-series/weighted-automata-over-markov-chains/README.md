# Weighted automata over Markov chains

On finite words, neither the expected sum nor the probability of a sum at most a given threshold is computable exactly. On infinite words, the limit-average expectation and the value shared by almost every word (when such a value exists) are uncomputable exactly. These results concern nondeterministic automata and representations with decidable equality; they hold even under the respective uniform measures.

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [The expected value of a nondeterministic Sum-automaton is uncomputable](sum-expectation-is-uncomputable.md)
- [The distribution of a nondeterministic Sum-automaton is uncomputable](sum-distribution-is-uncomputable.md)
- [The expected value of a nondeterministic LimAvg-automaton is uncomputable](limavg-expectation-is-uncomputable.md)
- [The almost-sure word value of a nondeterministic LimAvg-automaton is uncomputable](limavg-almost-sure-value-is-uncomputable.md)

## Reductions from quantitative universality

- [Testing Sum-automaton universality by the distribution at zero](sum-universality-by-the-distribution-at-zero.md)
- [Testing Sum-automaton universality by clipping at zero](sum-universality-by-clipping-at-zero.md)
- [The fresh-letter reset of a Sum-automaton](fresh-letter-reset-automaton.md)
- [The reset automaton has its own expected value almost surely](almost-sure-value-of-the-reset-automaton.md)
- [Testing Sum-automaton universality by two reset expectations](sum-universality-by-reset-expectations.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, Theorem 7, pp. 12–13. For the distinction from exact computation, §7, Theorem 22(2), p. 24, gives an approximation algorithm for the LimAvg expected value.
