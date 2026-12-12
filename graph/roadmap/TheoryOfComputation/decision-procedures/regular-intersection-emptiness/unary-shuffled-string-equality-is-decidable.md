# Regular intersection emptiness of unary shuffled string equality is decidable

The regular intersection emptiness problem of unary shuffled string equality modulo padding is decidable.

Its positive instances form a context-free language, since a deterministic pushdown automaton can compare the number of symbols other than $\epsilon$ at the odd and at the even positions of the word; context-free languages are closed under intersection with regular languages and have a decidable emptiness problem.

## Depends on

- [Unary shuffled string equality modulo padding](unary-shuffled-string-equality-modulo-padding.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of the intersection of a context-free and a regular language is decidable](../emptiness-of-context-free-and-regular-intersecti/tm2-decidable-inter-eq-zero.md)

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Theorem 5.
