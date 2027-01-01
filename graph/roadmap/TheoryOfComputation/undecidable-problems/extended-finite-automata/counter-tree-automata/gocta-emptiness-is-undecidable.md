# Emptiness of global one-counter tree automata is undecidable

A global one-counter tree automaton reads a ranked tree top-down, node after node in a fixed order, with a single nonnegative counter shared across the whole tree. No algorithm decides whether it accepts any tree.

**Theorem (Herrmann and Mörbitz).** Given a [global one-counter tree automaton](global-one-counter-tree-automaton.md) $\mathcal A$, it is undecidable whether $L(\mathcal A) = \emptyset$. Here automata are given a primcodable encoding (a coding as natural numbers with primitive recursive decoding), and decidability is meant [as for multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above.

- *Membership.* The uniform membership problem, whether a given tree is accepted by a given automaton, is decidable in polynomial time (Section 5.2, Theorem 2, p. 13).
- *Global index grammars.* The source shows that global index grammars (Castaño), a related formalism with a global pushdown, can generate languages that are not semilinear. So the claim that they generate only semilinear languages fails, and the source conjectures that their emptiness problem is undecidable (Section 5.1, pp. 11–12, and Conjecture 1, p. 12).

## Expansion

The undecidability of emptiness for [indexed counter grammars](indexed-counter-grammar-r-mode.md) under R-mode derivation whose words $\beta_i$ in its (T1) and (T2) productions are all powers of $\gamma$ has [a page of its own](emptiness-of-r-mode-indexed-counter-grammars.md), stated as a goal. It remains to check whether Theorem 5.1 of Duske, Middendorf and Parchmann covers the grammars with these restricted (T1) and (T2) productions, and whether it gives an effective reduction to their emptiness problem; the theorem on this page rests on that check. The source draws the undecidability of emptiness from the Turing-completeness of indexed counter grammars under R-mode derivation, which it attributes to Theorem 5.1 of Duske, Middendorf and Parchmann (Section 5.1, p. 10).

## Depends on

- [Global one-counter tree automata](global-one-counter-tree-automaton.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global one-counter tree automata for the derivations of an indexed counter grammar](gocta-for-indexed-counter-grammar-derivations.md): the reduction (Lemma 8) for that class.
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): turns the computation of Lemma 8 into a many-one reduction.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): transfer along the reduction.
- [Emptiness of indexed counter grammars under R-mode derivation](emptiness-of-r-mode-indexed-counter-grammars.md), for the class of the reduction; that page is a goal until its source is checked.

## Sources

- Luisa Herrmann and Richard Mörbitz, "Global one-counter tree automata", *Theoretical Computer Science* 1071, 2026, article 115840, doi:[10.1016/j.tcs.2026.115840](https://doi.org/10.1016/j.tcs.2026.115840) (not read; unverified); read in [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1) (CC BY 4.0), whose numbering is used: Section 3, from p. 3 (the automaton model and the examples of Section 3.1), and Section 5: Theorem 1 (p. 11), the discussion of global index grammars and Conjecture 1 (pp. 11–12), and Theorem 2 (p. 13); Appendix C.1, Lemma 8 and its proof, including Properties 5 and 6 (pp. 21–24), for the reduction from indexed counter grammars.
- J. Duske, M. Middendorf and R. Parchmann, *Indexed counter languages*, RAIRO – Theoretical Informatics and Applications 26(1), 1992, pp. 93–113, doi:[10.1051/ita/1992260100931](https://doi.org/10.1051/ita/1992260100931), Theorem 5.1 (not read; unverified): credited by the first source with the Turing-completeness of indexed counter grammars under R-mode derivation (Section 5.1, p. 10).
