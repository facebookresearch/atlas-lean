# The unit joint spectral radius threshold is undecidable for two rational matrices

There is no algorithm that, given a nonempty finite set $\Sigma$ of rational $n\times n$ matrices ($n\ge 1$, with entries given as fractions of integers), always decides whether its joint spectral radius satisfies $\widehat\rho(\Sigma)\le 1$. This remains undecidable when $\Sigma$ consists of just two matrices. The common dimension is part of the input, and equality with one is a yes instance.

## Depends on

- [Joint spectral radius](joint-spectral-radius.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strict cut-point emptiness for rational probabilistic automata](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata/probabilistic-automaton-emptiness-is-undecidable.md), already undecidable with one accepting state and cut-point $1/7$ (Rote, Theorem 1(b))
- [Reduction of strict cut-point emptiness to a pair of rational matrices](pfa-emptiness-to-matrix-pairs.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

In the reduction to a pair, an empty strict cut-point language gives joint spectral radius at most one, whereas a word crossing the cut-point gives joint spectral radius greater than one. A decision procedure for the threshold would therefore decide emptiness.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable”](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), *Systems & Control Letters* 41 (2000), 135–140, [doi:10.1016/S0167-6911(00)00049-9](https://doi.org/10.1016/S0167-6911(00)00049-9): §2, UNIT SPECTRAL RADIUS (p. 136), Theorem 1 and Theorem 2 with its proof (pp. 137–138).
