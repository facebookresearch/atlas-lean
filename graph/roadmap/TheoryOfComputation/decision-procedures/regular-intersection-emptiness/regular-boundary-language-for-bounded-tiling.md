# Regular boundary words for the bounded tiling reduction

The aim of the reduction in Theorem 2 is to detect acceptance of some input by a nondeterministic Turing machine using a regular family of bounded tiling instances. The bounded tiling instance has four boundary fields: left, top, right and bottom. In Definition 3 each field lists successive colors separated by $\#$.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)
- [The bounded tiling filter](bounded-tiling-filter.md)
- [Language denoted by a regular expression](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

- [Encoding accepting computations by tilings](machine-computations-in-tiling-instances.md)

## Expansion

Give an effective construction of a regular expression for the machine’s family of boundary words in the encoding of Definition 3, with the prescribed color separators. Establish that its language contains an encoded tileable square if and only if the machine accepts some input. This requires the computation-to-tiles simulation as well as the word encoding of the boundary.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Definition 3 (p. 3) and proof of Theorem 2 (p. 4).
