# Synchronizing register automata

A data word synchronizes a register automaton when it sends every configuration, whatever its location and register values, to one and the same configuration. For nondeterministic register automata it is undecidable whether such a word exists: Quaas and Shirmohammadi reduce the non-universality problem for register automata with an initial location and accepting locations to the synchronization problem (their Lemma 8, which the page on the reduction states for automata whose transitions leaving the initial location have guard true), and obtain the undecidability (their Theorem 9) from the undecidability of non-universality, which they cite from Demri and Lazić.

- [Synchronizing data words of register automata](synchronizing-data-words.md)
- [Language of a register automaton with an initial location](language-of-a-register-automaton.md)
- [Non-universality of register automata reduces to synchronization](non-universality-reduces-to-synchronization.md)
- [Non-universality of register automata with an initial location is undecidable](non-universality-is-undecidable.md)
- [Synchronization of nondeterministic register automata is undecidable](nra-synchronization-is-undecidable.md)

The number of registers is part of the input. With one register the problem is decidable and Ackermann-complete (Theorem 11 of Quaas and Shirmohammadi), and for deterministic register automata it is PSPACE-complete in general (Theorem 5) and NLOGSPACE-complete with one register (Theorem 3).

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: the definitions of register automata and synchronizing data words in Section 2, Lemma 8 (non-universality reduces to synchronization), Theorem 9 (undecidability), and Theorems 3, 5 and 11 for the decidable cases.
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, pp. 1–30, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)): Theorems 2.7 and 5.4, cited by the first source for the undecidability of non-universality.
