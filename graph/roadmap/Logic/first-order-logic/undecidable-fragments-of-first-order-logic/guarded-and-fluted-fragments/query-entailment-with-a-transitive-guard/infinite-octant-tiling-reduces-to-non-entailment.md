# The infinite octant tiling problem reduces to non-entailment of the grid-closing query

For every finite tiling system $\mathcal D$, the reduction sentence $\psi_{\mathcal D}$ lies in the fluted two-variable guarded fragment with a single transitive guard $P$ and fails to entail the fixed four-variable conjunctive query $q_{\mathrm{clo}}$ if and only if $\mathcal D$ covers the infinite octant $\mathbb O_\infty$.

**Lemma (Bednarczyk and Kieroński).** Let $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ be a finite tiling system ([the octant tiling problem](octant-tiling-problem.md)), let $\psi_{\mathcal D} = \varphi^{\mathrm{fg}}_{\mathbb S} \land \varphi_{\mathcal D}$ be the sentence of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md), and let $q_{\mathrm{clo}}$ be the four-variable Boolean conjunctive query of [the snake axiomatization and grid-closing query](snake-axiomatization.md). Then:

1. $\psi_{\mathcal D}$ is a sentence of the fluted two-variable guarded fragment with the single transitive guard $P$ ([guarded fragment with regular guards](guarded-fragment-with-regular-guards.md));
2. $\psi_{\mathcal D}$ fails to entail $q_{\mathrm{clo}}$ (equivalently, $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$ has a $\sigma_{\mathcal D}$-model with $P$ interpreted transitively) if and only if $\mathcal D$ covers the infinite octant $\mathbb O_\infty$.

Moreover, under the fixed computable bidirectional codings of tiling systems and of sentence-query pairs ([conjunctive query entailment](conjunctive-query-entailment.md)), with the predicates of $\sigma^+$ and $T_t$ ($t \in \mathcal T$) chosen by a fixed computable rule among the signature symbols, a multi-stack machine computes the code of $(\psi_{\mathcal D}, q_{\mathrm{clo}})$ from the code of $\mathcal D$. Hence the infinite octant tiling problem [many-one reduces](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the complement of general conjunctive query entailment for the fluted two-variable guarded fragment with a single transitive guard, already for the fixed query $q_{\mathrm{clo}}$.

## Remarks

Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97) state that $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$ has a model if and only if $\mathcal D$ covers some octant; with the clause $\forall x_1\,\neg L(x_1)$ of the general case, the proof of Lemma C.7 (via Lemma 5.3 (B)) in Appendix C.4 (p. 20) of arXiv:2509.09218v1, an unrefereed preprint, gives a covering of $\mathbb O_\infty$, which is the form stated here. The page states the infinite-octant part using the corrected odd-column vertical-compatibility conjunct of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md), records that $\psi_{\mathcal D} \not\models q_{\mathrm{clo}}$ is equivalent to satisfiability of $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$, and makes the computable coding and reduction explicit, including the degenerate case $\mathcal T = \emptyset$.

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [Conjunctive query entailment](conjunctive-query-entailment.md)
- [The octant tiling problem](octant-tiling-problem.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)
- [The infinite octant tiling sentence](infinite-octant-tiling-sentence.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Models of the snake axiomatization encode snakes](snake-encoding-correctness.md)

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Appendix C.4, Lemma C.7, p. 20.
