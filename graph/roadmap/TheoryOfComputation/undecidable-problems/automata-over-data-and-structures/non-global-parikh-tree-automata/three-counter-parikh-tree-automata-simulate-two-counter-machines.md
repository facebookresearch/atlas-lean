# Three-counter Parikh tree automata simulate two-counter machines

A computable map sends each two-counter machine to a three-dimensional non-global Parikh tree automaton whose language is nonempty exactly when the machine accepts.

**Lemma (Herrmann and Osterholzer).** There is a [computable map](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) that sends each [two-counter machine](two-counter-machines-with-zero-tests.md) $\mathcal M$, given by finite data as on that page, to a three-dimensional [non-global Parikh tree automaton](non-global-parikh-tree-automata.md) $\mathcal A_{\mathcal M}$, given by finite data as on that page, over the ranked alphabet $\{\sigma, \gamma, \alpha\}$ with $\sigma$ of rank $2$, $\gamma$ of rank $1$ and $\alpha$ of rank $0$, and with the [semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md) $C = \{(i, i, i) : i \in \mathbb N\}$, such that $L(\mathcal A_{\mathcal M}) \neq \emptyset$ if and only if $\mathcal M$ accepts.

## Depends on

- [Two-counter machines with zero tests and their acceptance](two-counter-machines-with-zero-tests.md)
- [Non-global Parikh tree automata](non-global-parikh-tree-automata.md)
- [Semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, "Non-Global Parikh Tree Automata", in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8); read as arXiv:2409.06973v1, whose numbering and pages are used here: the proof of Theorem 2, with the construction of the automaton and Observations 1–3 (Section 6, pp. 113–114).
