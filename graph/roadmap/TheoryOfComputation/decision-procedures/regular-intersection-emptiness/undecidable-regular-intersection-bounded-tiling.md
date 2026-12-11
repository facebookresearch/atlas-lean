# Regular intersection emptiness for bounded tiling is undecidable

No algorithm decides, given a deterministic finite automaton $A$, whether $A$ accepts a word encoding a tileable square with its four prescribed boundary colorings.

Wolf reduces machine-language nonemptiness to this question. The regular language fixes the machine’s tile set but allows different input words and amounts of padding in the boundary colorings. It contains a positive bounded tiling instance if and only if the machine accepts some word.

## Depends on

- [The bounded tiling filter](bounded-tiling-filter.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness of the language of an encoded Turing machine is undecidable](nonemptiness-of-an-encoded-machine-language.md)
- [Encoding accepting computations by tilings](machine-computations-in-tiling-instances.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Kleene's theorem](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Theorem 2 and its proof (p. 4).
