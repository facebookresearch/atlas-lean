# Halting is undecidable for Turing machines on a semi-infinite tape

There are a finite alphabet $\Sigma$ with a blank symbol and a primitive recursive coding, and a [deterministic Turing machine with a right-infinite tape](../../../../ComputerScience/machine-learning/transformers-and-language-models/deterministic-single-tape-turing-machine.md) $N$ over $\Sigma$ with a single accepting state $h$, such that the set of input words $w \in \Sigma^*$ whose run reaches $h$ is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md). With $h$ read as the halting state, halting is thus undecidable for Turing machines on a semi-infinite tape started on finite data.

## Expansion

A good expansion adds a page, from a source that proves it, for the simulation of the single-tape machines of the linked halting page by machines on a right-infinite tape, with the map from input words to input words that it uses.

## Depends on

- [Deterministic Turing machine with a right-infinite tape](../../../../ComputerScience/machine-learning/transformers-and-language-models/deterministic-single-tape-turing-machine.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): the machine to simulate and its undecidable halting set
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Margenstern, "The domino problem of the hyperbolic plane is undecidable: new proof", *Complex Systems* 32(1):19–56, 2023, doi:[10.25088/complexsystems.32.1.19](https://doi.org/10.25088/complexsystems.32.1.19); read in arXiv:2205.07317v2 ([arXiv](https://arxiv.org/abs/2205.07317v2)), whose numbering is used: Section 3.3, p. 35, and Section 3.4, p. 36, where the undecidability of halting for Turing machines on a semi-infinite tape started on a finite configuration is used as well known, with no reference. The published article, read in the journal's PDF as well, uses it in the same way in Sections 3.3 and 3.4, p. 47. The statement in this form and its proof are derived here.
