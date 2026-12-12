# Regular intersection emptiness of shuffled regular-expression equivalence is undecidable

The regular intersection emptiness problem of shuffled regular-expression equivalence is undecidable: no algorithm decides, for a finite automaton given as its instance, whether the automaton accepts a word $w = e_1 f_1 \cdots e_n f_n$ whose two shuffled regular expressions $E = e_1 \cdots e_n$ and $F = f_1 \cdots f_n$ satisfy $L(E) = L(F)$.

The source proves it over a binary alphabet, and the reduction uses only the concatenation operator of regular expressions.

## Depends on

- [Shuffled regular-expression equivalence](shuffled-regular-expression-equivalence.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)

## Proof depends on

- [The block language of a correspondence instance](block-language-of-a-correspondence-instance.md)
- [The Post correspondence problem is undecidable over the binary alphabet](../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Theorem 4, and Section 5 (the binary alphabet and the operators the reduction uses).
