# The almost-sure word value of a nondeterministic LimAvg-automaton is uncomputable

Let $A$ be a nondeterministic LimAvg-automaton with rational transition weights and let $M$ be a finite-state Markov chain with rational probabilities generating infinite words. Suppose there is a value $c\in\mathbb R\cup\{+\infty\}$ such that

$$
\mathbb P_M\bigl(\{w:L_A(w)=c\}\bigr)=1.
$$

No Turing machine computes $c$ exactly from $A$ and $M$ on all inputs satisfying this condition, in any representation of numbers with decidable equality. This holds even for independent, uniformly distributed letters.

Here $L_A(w)$ is the infimum, over the infinite runs on $w$, of the limsup of the prefix-average weights; it is $+\infty$ if there is no infinite run.

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [The uniform law on infinite words](../uniform-word-law.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of quantitative universality for min-plus integer automata](../tropical-automata-and-matrices/universality-of-min-plus-integer-automata.md)
- [Testing Sum-automaton universality by two reset expectations](sum-universality-by-reset-expectations.md)
- [The reset automaton has its own expected value almost surely](almost-sure-value-of-the-reset-automaton.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, Theorem 7(2), p. 12, and the last sentence of its proof, p. 13; §2, pp. 5–6 (word values and the word law).
