# Global one-counter tree automata for the derivations of an indexed counter grammar

Let $G$ be an [indexed counter grammar](indexed-counter-grammar-r-mode.md) whose words $\beta_i$ in its (T1) and (T2) productions are all powers of $\gamma$. Then there is a [global one-counter tree automaton](global-one-counter-tree-automaton.md) $\mathcal A_G$ with $L(\mathcal A_G) \ne \emptyset$ if and only if $L_R(G) \ne \emptyset$. Moreover, a multi-stack machine computes the code of $\mathcal A_G$ from the code of $G$, as for [mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md).

## Depends on

- [Indexed counter grammars with R-mode derivations](indexed-counter-grammar-r-mode.md)
- [Global one-counter tree automata](global-one-counter-tree-automaton.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- Luisa Herrmann and Richard Mörbitz, "Global one-counter tree automata", *Theoretical Computer Science* 1071, 2026, article 115840, doi:[10.1016/j.tcs.2026.115840](https://doi.org/10.1016/j.tcs.2026.115840) (not read; unverified); read in [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1) (CC BY 4.0), whose numbering is used: Appendix C.1, Lemma 8 and its proof, pp. 21–24, including the construction and Properties 5 and 6; this page states the case of Lemma 8 for the grammars named above. The source states the lemma as an existence claim and uses it as a reduction between the emptiness problems (Section 5.1, p. 10).
