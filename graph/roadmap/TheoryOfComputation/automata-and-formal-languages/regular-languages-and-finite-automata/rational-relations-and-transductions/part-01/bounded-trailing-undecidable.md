# Bounded trailing is undecidable even for unambiguous transducers

No algorithm decides, given the finite transition table, alphabets, initial state and final states of a
[finite-valued NFT](finite-valued-transducers.md) $T$, whether $T$ has [bounded trailing](bounded-trailing.md).
This remains undecidable if the input is promised to be functional, and even if it is promised to be unambiguous.
The question is whether **some** uniform trailing bound exists, not whether a proposed number is a bound.

## Depends on

- [Finite-valued, functional and unambiguous transducers](finite-valued-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unbounded configuration length on the blank tape is undecidable](unbounded-configuration-length-undecidable.md)
- [From configuration length to trailing by copying or stepping](copy-or-step-reduction.md)
- [Decidability by multi-stack machines is closed under complement](../../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §VI, paragraph preceding Claim 21, Claims 21–22 and Theorem 23 with its proof; §VII, first paragraph.
