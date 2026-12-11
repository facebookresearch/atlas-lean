# The reset automaton has its own expected value almost surely

Let $A$ be a nondeterministic Sum-automaton with transition weights in $\{-1,0,1\}$. Form its fresh-letter reset $A_\infty$, drawing the letters of the enlarged alphabet independently and uniformly. For almost every infinite word $w$, its value in $A_\infty$ equals the expectation of that same LimAvg-automaton:

$$
\mathbb P\bigl(\{w:L_{A_\infty}(w)=\mathbb E(A_\infty)\}\bigr)=1.
$$

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [The fresh-letter reset of a Sum-automaton](fresh-letter-reset-automaton.md)
- [The uniform law on infinite words](../uniform-word-law.md)

## Proof depends on

- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Expectation of an almost surely constant finite value](../signed-mean-eq-of-ae-const.md)
- [Finite expected length under a terminating source](../expected-length-lt-top.md)
- [When a LimAvg-automaton has infinite expectation](../lim-avg-expectation-eq-top-iff.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7(2), p. 13, last paragraph; §3.2, proof of Theorem 6(2), pp. 10–11 (uniform letters and independent blocks).
