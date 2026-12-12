# Synchronization of nondeterministic register automata is undecidable

Fix an infinite data domain $D$, and identify register automata with natural numbers through a computable coding. The set of complete [register automata](synchronizing-data-words.md) that have a [synchronizing data word](synchronizing-data-words.md) is not [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md): no algorithm decides, given a complete nondeterministic register automaton, whether some data word synchronizes it. The number of registers is part of the input.

## Remarks

The source states: "The synchronization problem for NRAs is undecidable." (Theorem 9), and obtains it "As an immediate result of Lemma 8 and the undecidability of the non-universality problem for NRAs (Theorems 2.7 and 5.4 in [11])" (Section 4), where [11] is S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata". Its register automata are complete: "In the rest of the paper, we consider complete RAs" (Section 2).

## Depends on

- [Synchronizing data words of register automata](synchronizing-data-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-universality of register automata reduces to synchronization](non-universality-reduces-to-synchronization.md)
- [Non-universality of register automata with an initial location is undecidable](non-universality-is-undecidable.md)

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: Section 2 (complete register automata), Section 4 (Lemma 8 and Theorem 9).
