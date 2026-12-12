# Non-universality of register automata with an initial location is undecidable

Fix an infinite data domain $D$, and identify register automata, equipped with an initial location and a set of accepting locations, with natural numbers through a computable coding. Consider the complete [register automata](synchronizing-data-words.md) $\mathcal{R}$ with an initial location $\ell_{\mathrm{in}}$ every transition leaving which updates all registers, and a set $L_{\mathrm{f}}$ of accepting locations. The set of those $\mathcal{R}$ for which some data word over their alphabet is not in their [language](language-of-a-register-automaton.md) $L(\mathcal{R})$ is not [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md): no algorithm decides the non-universality problem for these automata.

The source states this for its automata with an initial location whose outgoing transitions update all registers; [the reduction to synchronization](non-universality-reduces-to-synchronization.md) needs their guards $\mathrm{true}$ as well.

## Remarks

The source obtains its Theorem 9 "As an immediate result of Lemma 8 and the undecidability of the non-universality problem for NRAs (Theorems 2.7 and 5.4 in [11])" (Section 4), where [11] is S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", and it equips its automata with an initial location and accepting locations "where, without loss of generality, we assume that all outgoing transitions from $\ell_{\mathrm{in}}$ update all registers." (Section 4).

## Depends on

- [Synchronizing data words of register automata](synchronizing-data-words.md)
- [Language of a register automaton with an initial location](language-of-a-register-automaton.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nondeterministic register automata is undecidable](../nra-universality-is-undecidable.md)

## Expansion

This node is still to be broken down. A good expansion states and links the translation, preserving universality, from the NRAs of [register automata on data words](../register-automata-on-data-words.md), which the universality page is about, to the automata above. The two models differ:

- the NRAs, over the countable set $\mathbb{A}$ of data values, have registers that start undefined ($\bot$), constraints that compare registers with each other and with $\bot$, a set of initial locations and $\varepsilon$-rules (which Lemma 3.3 of Clemente, Lasota and Piórkowski eliminates);
- the automata above keep a data value in every register, have guards that compare the input value only with registers, have one initial location, every transition leaving which updates all registers, and accept a data word when some run over it that starts in the initial location, with any valuation, ends in an accepting location.

Neither Quaas and Shirmohammadi nor Clemente, Lasota and Piórkowski writes out the passage from Demri and Lazić's automata to its own model: both cite Demri and Lazić, whose register automata are again different (registers start undefined, Sections 2.2 and 2.5 of their paper).

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: Section 4 (the language of an automaton with an initial location, the non-universality problem, and the proof of Theorem 9).
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, pp. 1–30, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used here: Sections 2.2 and 2.5 (register valuations and register automata), and Theorems 2.7 and 5.4, which the first source cites.
- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, "Determinisability of register and timed automata", *Logical Methods in Computer Science* 18(2), 2022, paper 9, doi:[10.46298/lmcs-18(2:9)2022](https://doi.org/10.46298/lmcs-18(2:9)2022); numbering of arXiv:2104.03690v4 ([arXiv](https://arxiv.org/abs/2104.03690v4)): Section 3 (constraints, NRAs and Lemma 3.3 on $\varepsilon$-rules).
