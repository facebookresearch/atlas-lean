# Synchronization of nondeterministic register automata is undecidable

No algorithm decides whether a given complete nondeterministic register automaton has a synchronizing data word, that is, a data word that sends every configuration to one and the same configuration.

The automata are the [register automata with total register valuations](register-automata-with-total-valuations.md) over an infinite data domain, which read data words over $\Sigma\times D$ for a finite alphabet $\Sigma$. The *synchronization problem* asks, given a register automaton $\mathcal{R}$, whether some data word is synchronizing for $\mathcal{R}$, that is, sends the set of all configurations to a single configuration.

**Theorem.** The synchronization problem for complete nondeterministic register automata is undecidable (Theorem 9 of the source).

The number of registers is part of the input.

## Depends on

- [Register automata with total register valuations](register-automata-with-total-valuations.md)
- [Register automata on data words](register-automata-on-data-words.md), for comparison
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of register automata with two registers is undecidable](universality-of-two-register-automata-is-undecidable.md)
- [Synchronization of a register automaton detects a rejected data word](synchronization-detects-rejected-data-words.md)

## Remarks

The source's claims beyond the statement above.

- With one register the problem is decidable and Ackermann-complete, and for deterministic register automata it is PSPACE-complete in general and NLOGSPACE-complete with one register (Theorems 3, 5 and 11).

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: the definitions of register automata and synchronizing data words in Section 2, Lemma 8 (non-universality reduces to synchronization), Theorem 9 (undecidability), and Theorems 3, 5 and 11 for the decidable cases.
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, pp. 1–30, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246) (Theorems 2.7 and 5.4, cited by the first source for the undecidability of non-universality; not read here, cited beside the copy read above).
