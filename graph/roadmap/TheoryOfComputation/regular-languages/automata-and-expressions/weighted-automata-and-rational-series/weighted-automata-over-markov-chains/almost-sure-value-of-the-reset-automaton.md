# The reset automaton has its own expected value almost surely

Let $A$ be a nondeterministic Sum-automaton with transition weights in $\{-1,0,1\}$, and let $A'$ be the Sum-automaton constructed to have word values $L_{A'}(u)=\min\{L_A(u),0\}$. Form their fresh-letter resets $A_\infty$ and $A'_\infty$. Draw the letters of the enlarged alphabet independently and uniformly. For each of the two LimAvg-automata $B\in\{A_\infty,A'_\infty\}$, almost every infinite word has value equal to that automaton's own expectation:

$$
\mathbb P\bigl(\{w:L_B(w)=\mathbb E(B)\}\bigr)=1.
$$

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [Testing Sum-automaton universality by clipping at zero](sum-universality-by-clipping-at-zero.md)
- [The fresh-letter reset of a Sum-automaton](fresh-letter-reset-automaton.md)
- [The uniform law on infinite words](../uniform-word-law.md)

## Proof depends on

- [Uniform letter-or-stop probabilities for finite words](../uniform-word-mass.md)
- [A finite word with no accepting run has infinite Sum value](../sum-value-eq-top-iff.md)
- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Expectation of an almost surely constant finite value](../signed-mean-eq-of-ae-const.md)
- [Finite expected length under a terminating source](../expected-length-lt-top.md)
- [When a LimAvg-automaton has infinite expectation](../lim-avg-expectation-eq-top-iff.md)

## Expansion

To complete the block argument of the proofs of Theorems 6 and 7 (pp. 11–13), identify a result giving the joint law of the words between successive reset letters, including empty words, in terms of independent uniform letter-or-stop draws. Relate the optimal sums on accepted blocks to the limit average per input letter, counting the reset letters and handling unfinished blocks. Account separately for a block with no accepting run.

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7(2), p. 13, last paragraph; §3.2, proof of Theorem 6(2), pp. 10–11 (uniform letters and independent blocks).
