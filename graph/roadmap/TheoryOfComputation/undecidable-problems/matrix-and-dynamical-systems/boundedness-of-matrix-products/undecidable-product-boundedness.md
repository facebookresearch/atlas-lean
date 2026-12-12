# Boundedness of products is undecidable for two rational matrices

There is no algorithm that, given a nonempty finite set $\Sigma$ of rational $n\times n$ matrices ($n\ge 1$, with entries given as fractions of integers), always decides whether a single bound holds for the norms of **all** nonempty products of elements of $\Sigma$. This remains undecidable when $\Sigma$ consists of just two matrices. The common dimension is part of the input.

## Depends on

- [Bounded matrix products](bounded-matrix-products.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strict cut-point emptiness for rational probabilistic automata](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata/probabilistic-automaton-emptiness-is-undecidable.md), already undecidable with one accepting state and cut-point $1/7$ (Rote, Theorem 1(b))
- [Reduction of strict cut-point emptiness to a pair of rational matrices](pfa-emptiness-to-matrix-pairs.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

A boundedness test for pairs would decide emptiness for the probabilistic automata in the reduction. It is undecidable whether any word crosses a fixed strict cut-point, so there is no such test.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable”](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), *Systems & Control Letters* 41 (2000), 135–140, [doi:10.1016/S0167-6911(00)00049-9](https://doi.org/10.1016/S0167-6911(00)00049-9): §2, BOUNDED MATRIX PRODUCTS (p. 136), Theorem 1 and Theorem 2 with its proof (pp. 137–138).
