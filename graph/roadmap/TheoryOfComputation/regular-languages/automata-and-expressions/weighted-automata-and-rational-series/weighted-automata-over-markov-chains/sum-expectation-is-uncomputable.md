# The expected value of a nondeterministic Sum-automaton is uncomputable

Given a nondeterministic Sum-automaton $A$ with rational transition weights and a finite-state terminating Markov chain $M$ with rational probabilities, no Turing machine computes the exact expected word value $\mathbb E_M(A)$ in any representation of numbers with decidable equality. This holds even when $M$ draws uniformly among the letters and the option to stop.

The word value is the infimum of the sums along its accepting runs, with value $+\infty$ if there is no accepting run.

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [Uniform letter-or-stop probabilities for finite words](../uniform-word-mass.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of quantitative universality for min-plus integer automata](../tropical-automata-and-matrices/universality-of-min-plus-integer-automata.md)
- [Testing Sum-automaton universality by clipping at zero](sum-universality-by-clipping-at-zero.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §2, including §§2.1–2.2, pp. 5–7 (inputs and expectation); §4, Theorem 7(1) and its proof, pp. 12–13.
