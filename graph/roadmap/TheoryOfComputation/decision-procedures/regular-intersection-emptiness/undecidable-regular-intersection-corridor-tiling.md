# Regular intersection emptiness for corridor tiling is undecidable

No algorithm decides, given a deterministic finite automaton $A$, whether $A$ accepts a word encoding a tile set and top and bottom colorings that admit a corridor tiling of some finite height.

Wolf reduces machine-language nonemptiness using the tiling simulation. In the regular family for the corridor problem only the bottom and top boundaries are encoded; the left and right boundaries of the square construction are not part of the input.

## Depends on

- [The corridor tiling filter](corridor-tiling-filter.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness of the language of an encoded Turing machine is undecidable](nonemptiness-of-an-encoded-machine-language.md)
- [Encoding accepting computations by tilings](machine-computations-in-tiling-instances.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Kleene's theorem](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Corollary 1 and its proof (p. 4).
