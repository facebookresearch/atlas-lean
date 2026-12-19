# Automatic presentations of configuration graphs

From the finite table of a deterministic Turing machine $T$ one can construct an automatic
presentation of its configuration graph. In the encoding that pairs the scanned symbol with
the state, the two output automata recognize the language $C_T$ of all configuration words
and the language

$$
\{c \otimes d : c,d \in C_T,\ c \to d\},
$$

respectively. Here $\to$ is one machine step and $\otimes$ denotes convolution with right
padding. The construction does not require reversibility.

## Depends on

- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Automatic graphs and regular colorings](regular-colorings.md)
- [Automatic structure](../../../../undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Regular relations](regular-relations.md)

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.1, p. 7 (automaticity observation immediately after the definition of the configuration graph), and §2, pp. 3–5.
