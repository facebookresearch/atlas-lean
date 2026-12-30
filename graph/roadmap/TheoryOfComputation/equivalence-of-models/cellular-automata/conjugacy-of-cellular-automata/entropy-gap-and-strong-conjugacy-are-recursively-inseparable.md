# Higher entropy and strong conjugacy of one-sided automata are recursively inseparable

**Statement.** Consider pairs $(F, G)$ of one-sided [cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) in dimension one, given by their local rules. Let $P$ be the set of pairs with $h(F) > h(G)$, and $Q$ the set of pairs in which $F$ and $G$ are strongly conjugate and $h(F) = h(G) = 0$, with $h$ the topological entropy. The sets $P$ and $Q$ are recursively inseparable: no set $R$ with $P \subseteq R$ and $R \cap Q = \emptyset$ is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Expansion

A good expansion adds, from a settling source, a page for the undecidability of nilpotency for one-sided one-dimensional automata with neighborhood $\{0, 1\}$ and a spreading state, the problem that the proof reduces, which the source states as its Theorem 1 and credits jointly to Kari and to Aanderaa and Lewis (p. 9).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two automata computed from a spreading automaton have an entropy gap or are strongly conjugate](two-automata-computed-from-a-spreading-automaton-separate-entropy-from-strong-conjugacy.md): the pair computed from a nilpotency instance.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): the reduction of non-nilpotency to a separating set.
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md): nilpotency itself.

## Remarks

The source's claims beyond the statement above. The two-sided version follows from the one-sided case (pp. 5 and 11).

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Theorem 2 with its proof, Theorem 1, and the sentence after the proof on the two-sided case (pp. 9–11); the opening of Section 3 (p. 5).
- J. Kari, *The nilpotency problem of one-dimensional cellular automata*, SIAM Journal on Computing 21 (1992), 571–586 (not read; unverified), one of the two works to which Jalonen and Kari attribute their Theorem 1 (p. 9).
- S. Aanderaa and H. Lewis, *Linear sampling and the ∀∃∀ case of the decision problem*, The Journal of Symbolic Logic 39 (1974), 519–548 (not read; unverified), the other (p. 9).
