# Testing Sum-automaton universality by two reset expectations

Let $A$ be a nondeterministic Sum-automaton over a finite alphabet $\Sigma$ with transition weights in $\{-1,0,1\}$. Construct $A'$ by clipping its word values at zero: $L_{A'}(u)=\min\{L_A(u),0\}$ for every $u\in\Sigma^*$. Form the reset automata $A_\infty$ and $A'_\infty$ using the same fresh letter. Under the uniform measure on infinite words over the enlarged alphabet,

$$
\mathbb E(A_\infty)=\mathbb E(A'_\infty) \quad\Longleftrightarrow\quad L_A(u)\le 0\ \text{for every }u\in\Sigma^*.
$$

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [The fresh-letter reset of a Sum-automaton](fresh-letter-reset-automaton.md)
- [Testing Sum-automaton universality by clipping at zero](sum-universality-by-clipping-at-zero.md)
- [The uniform law on infinite words](../uniform-word-law.md)

## Proof depends on

- [Uniform letter-or-stop probabilities for finite words](../uniform-word-mass.md)
- [The reset automaton has its own expected value almost surely](almost-sure-value-of-the-reset-automaton.md)
- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Expansion

The proof of Theorem 7 (pp. 12–13) refers back to the reset-block argument on p. 11. To expand the comparison, connect the finite letter-or-stop law of the successive independent blocks to the two per-letter limit averages. The comparison must count reset letters in the lengths and cover a block rejected by the original automaton.

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7, pp. 12–13 (clipping at zero, the reset construction and the equivalence for its two expectations); §3.2, p. 11 (the block argument cited there).
