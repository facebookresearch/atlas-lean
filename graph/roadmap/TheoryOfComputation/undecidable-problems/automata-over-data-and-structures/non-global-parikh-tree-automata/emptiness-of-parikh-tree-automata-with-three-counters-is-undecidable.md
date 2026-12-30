# Emptiness of non-global Parikh tree automata with three counters is undecidable

Tree automata that add counter vectors along each path and test, at every leaf, whether the vector reached lies in a semilinear set have an undecidable emptiness problem as soon as they have three counters.

**Theorem (Herrmann and Osterholzer).** For every $m \ge 3$ there is no algorithm that decides, given an $m$-dimensional [non-global Parikh tree automaton](non-global-parikh-tree-automata.md) $\mathcal A = (Q, \Sigma, q_0, \Delta, C)$, whether $L(\mathcal A) \neq \emptyset$. Here the automaton is given by finite data, as on the [definition page](non-global-parikh-tree-automata.md).

## Remarks

The source's claims beyond the statement above. Membership of a given tree is decidable even with a reset operation that sets the counters of a child back to $\mathbf 0$ (Theorem 4, p. 115), and emptiness is decidable for *linear* automata with resets, in which every transition resets the counters of all children but at most one (Theorem 3, p. 114). For Parikh automata on words, universality is already undecidable; the source cites this to Klaedtke and Rueß without proof (footnote 3, p. 113).

## Depends on

- [Non-global Parikh tree automata](non-global-parikh-tree-automata.md)
- [Semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance of two-counter machines is undecidable](acceptance-of-two-counter-machines-is-undecidable.md)
- [Three-counter Parikh tree automata simulate two-counter machines](three-counter-parikh-tree-automata-simulate-two-counter-machines.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- L. Herrmann and J. Osterholzer, "Non-Global Parikh Tree Automata", in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8); read as arXiv:2409.06973v1, whose numbering and pages are used here: Theorem 2 with its proof (Section 6, pp. 113–114), Theorem 3 (p. 114), Theorem 4 (p. 115) and footnote 3 (p. 113).
