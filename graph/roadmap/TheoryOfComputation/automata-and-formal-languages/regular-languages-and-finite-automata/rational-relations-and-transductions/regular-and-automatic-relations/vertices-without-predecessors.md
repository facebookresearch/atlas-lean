# Finding the vertices without predecessors in an automatic graph

Given finite automata presenting a directed automatic graph $(L,E)$, one can construct a
finite automaton for the language

$$
\{v \in L : \text{there is no } u \in L \text{ with } (u,v) \in E\}.
$$

## Depends on

- [Automatic graphs and regular colorings](regular-colorings.md)
- [Automatic structure](../../../../undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Regular relations](regular-relations.md)

## Proof depends on

- [Homomorphic images of regular languages over finite alphabets are regular](../../closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.2, Fact 4.3, p. 8.
