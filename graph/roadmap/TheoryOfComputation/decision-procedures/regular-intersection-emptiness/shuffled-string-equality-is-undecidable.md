# Regular intersection emptiness of shuffled string equality modulo padding is undecidable

The regular intersection emptiness problem of shuffled string equality modulo padding is undecidable: no algorithm decides, for a finite automaton given as its instance, whether the automaton accepts a word $w = s_1 t_1 \cdots s_n t_n$ with $h(s_1 \cdots s_n) = h(t_1 \cdots t_n)$.

The words of the block language use only letters, the padding symbol and concatenation, so they are instances of this problem too, and two such expressions denote the same language exactly when erasing the padding symbols from them gives the same word.

## Depends on

- [Shuffled string equality modulo padding](shuffled-string-equality-modulo-padding.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)

## Proof depends on

- [Shuffled regular-expression equivalence has an undecidable regular intersection emptiness problem](shuffled-regular-expression-equivalence-is-undecidable.md)
- [The block language of a correspondence instance](block-language-of-a-correspondence-instance.md)

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Corollary 2.
