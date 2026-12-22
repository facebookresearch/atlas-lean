# The infinite octant tiling problem reduces to non-entailment of the grid-closing query

For every finite tiling system $\mathcal D$, the reduction sentence $\psi_{\mathcal D}$ lies in the fluted two-variable guarded fragment with a single transitive guard $P$ and fails to entail the fixed four-variable conjunctive query $q_{\mathrm{clo}}$ if and only if $\mathcal D$ covers the infinite octant $\mathbb O_\infty$.

**Statement to establish (for the corrected sentence of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md); see `## Expansion`).** Let $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ be a finite tiling system ([the octant tiling problem](octant-tiling-problem.md)), let $\psi_{\mathcal D} = \varphi^{\mathrm{fg}}_{\mathbb S} \land \varphi_{\mathcal D}$ be the sentence of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md), let $\psi_{\mathcal D}[P \mapsto R^+]$ be its closure substitution (replacing every guard atom $P(x_1, x_2)$ by $R^+(x_1, x_2)$ for a fresh binary symbol $R \in \Sigma_{\mathcal R}$), and let $q_{\mathrm{clo}}$ be the four-variable Boolean conjunctive query of [the snake axiomatization and grid-closing query](snake-axiomatization.md) (which does not mention $P$ or $R$). Then:

1. $\psi_{\mathcal D}$ is a sentence of the strict two-variable fluted guarded fragment with the single transitive guard $P$, and $\psi_{\mathcal D}[P \mapsto R^+]$ is a sentence of the strict two-variable fluted fragment of $\mathrm{RGF}[\cdot^+]$ ([guarded fragment with regular guards](guarded-fragment-with-regular-guards.md));
2. the following three conditions are equivalent:
   - $\mathcal D$ covers the infinite octant $\mathbb O_\infty$;
   - $\psi_{\mathcal D}$ fails to entail $q_{\mathrm{clo}}$ over $\sigma_{\mathcal D}$-structures in which $P$ is transitive (equivalently, $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$ has a $\sigma_{\mathcal D}$-model with $P$ transitive);
   - $\psi_{\mathcal D}[P \mapsto R^+]$ fails to entail $q_{\mathrm{clo}}$ over all $\mathrm{RGF}$-structures (without any transitivity restriction on $R$).

Moreover, under the fixed primitive-recursive encodings $\langle \cdot \rangle$ of finite tiling systems and of sentence-query pairs ([conjunctive query entailment](conjunctive-query-entailment.md)), with the predicates of $\sigma^+$, $R$ and $T_t$ ($t \in \mathcal T$) chosen by a fixed primitive-recursive rule among the signature symbols, there are functions $F, F_{\mathrm{RGF}} : \mathbb N \to \mathbb N$ computed by multi-stack machines on binary representations satisfying $F(\langle \mathcal D \rangle) = \langle (\psi_{\mathcal D}, q_{\mathrm{clo}}) \rangle$ and $F_{\mathrm{RGF}}(\langle \mathcal D \rangle) = \langle (\psi_{\mathcal D}[P \mapsto R^+], q_{\mathrm{clo}}) \rangle$ for every finite tiling system $\mathcal D$. Hence the infinite octant tiling problem [many-one reduces](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the complement of general conjunctive query entailment both for the fluted two-variable guarded fragment with a single transitive guard and for fluted two-variable $\mathrm{RGF}[\cdot^+]$ (and hence $\mathrm{RGF}$), already for the fixed query $q_{\mathrm{clo}}$.

## Remarks

Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97) state that $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$ has a model if and only if $\mathcal D$ covers some octant; with the clause $\forall x_1\,\neg L(x_1)$ of the general case, the proof of Lemma C.7 (via Lemma 5.3 (B)) in Appendix C.4 (p. 20) of arXiv:2509.09218v1, an unrefereed preprint, gives a covering of $\mathbb O_\infty$, which is the form stated here. The transfer to unconstrained $\mathrm{RGF}[\cdot^+]$ via $P \mapsto R^+$ follows KR 2025 (Section 3, p. 91): any transitive interpretation $P^{\mathfrak A}$ is realised by setting $R^{\mathfrak A} := P^{\mathfrak A}$, and conversely $(R^{\mathfrak A})^+$ is always transitive, while $q_{\mathrm{clo}}$ mentions neither $P$ nor $R$. The page states the infinite-octant part using the corrected odd-column vertical-compatibility conjunct of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md), records that $\psi_{\mathcal D} \not\models q_{\mathrm{clo}}$ is equivalent to satisfiability of $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$, and makes the primitive-recursive encodings and binary multi-stack reduction functions explicit, including the degenerate case $\mathcal T = \emptyset$.

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [Conjunctive query entailment](conjunctive-query-entailment.md)
- [The octant tiling problem](octant-tiling-problem.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)
- [The infinite octant tiling sentence](infinite-octant-tiling-sentence.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Models of the snake axiomatization encode snakes](snake-encoding-correctness.md)

## Expansion

No settled source proves the statement above, so this page stays an expansion note. KR 2025 (Section 5, p. 97) states that $\varphi_{\mathbb S} \land \varphi_{\mathcal D}$ has a model if and only if $\mathcal D$ covers some octant, with no proof. The only proof is that of Lemma C.7 in Appendix C.4 (p. 20) of the unrefereed preprint arXiv:2509.09218v1, written for the printed $\varphi_{\mathcal D}$, whose odd-column conjunct differs from clause 3 of [the infinite octant tiling sentence](infinite-octant-tiling-sentence.md), and resting on [Models of the snake axiomatization encode snakes](snake-encoding-correctness.md). A complete expansion needs a settled source proving the reduction for the sentence used here, or a complete proof checked in review.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 3, p. 91; Section 5, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Appendix C.4, Lemma C.7, p. 20.
