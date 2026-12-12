# Regular intersection emptiness of shuffled string equality modulo padding is undecidable

Let $\Sigma$ be a binary alphabet. The regular intersection emptiness problem of shuffled string equality modulo padding over $\Sigma$ is undecidable: no algorithm decides, for a deterministic finite automaton given as its instance, whether the automaton accepts a word $w = s_1 t_1 \cdots s_n t_n$ with $h(s_1 \cdots s_n) = h(t_1 \cdots t_n)$.

The alphabet matters: over a one-letter alphabet the same problem is decidable.

## Depends on

- [Shuffled string equality modulo padding](shuffled-string-equality-modulo-padding.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Informally uses

- [Regular intersection emptiness of shuffled regular-expression equivalence is undecidable](shuffled-regular-expression-equivalence-is-undecidable.md)

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Corollary 2, and Section 5 (the binary alphabet).
