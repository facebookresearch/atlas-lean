# General conjunctive query entailment for fluted two-variable guarded logic with a transitive guard is undecidable

The general conjunctive query entailment problem for the guarded fragment with regular guards is undecidable, already for its fluted two-variable fragment with a single transitive guard and one fixed four-variable conjunctive query.

**Theorem (Bednarczyk and Kieroński).** The general [conjunctive query entailment](conjunctive-query-entailment.md) problem for the [guarded fragment with regular guards](guarded-fragment-with-regular-guards.md) $\mathrm{RGF}$ is undecidable, and it remains undecidable when restricted to sentences $\varphi$ of the strict two-variable fluted guarded fragment with a single transitive guard $P$ (equivalently, via the closure substitution $P \mapsto R^+$, to the strict two-variable fluted fragment of $\mathrm{RGF}[\cdot^+]$) and to the fixed four-variable Boolean conjunctive query $q_{\mathrm{clo}}$ of [the snake axiomatization and grid-closing query](snake-axiomatization.md). That is, neither the predicate asserting $\varphi \models q$ on all pairs $(\varphi, q)$ with $\varphi \in \mathrm{RGF}$, nor its restriction to pairs $(\varphi, q_{\mathrm{clo}})$ with $\varphi$ in the strict two-variable fluted guarded fragment with a single transitive guard (or in strict two-variable fluted $\mathrm{RGF}[\cdot^+]$), is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

This is the general (all-models) case of Theorem 5.4 of Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97; also arXiv:2509.09218v1, p. 9), transferred to unconstrained $\mathrm{RGF}$ by the $P \mapsto R^+$ simulation of KR 2025 (Section 3, p. 91) since $q_{\mathrm{clo}}$ mentions neither $P$ nor $R$. The page inherits the signature and primitive-recursive coding conventions of [conjunctive query entailment](conjunctive-query-entailment.md).

The source's claims beyond the statement above. The source also states undecidability of the finite conjunctive query entailment problem for the same fragment (KR 2025, Section 5, Theorem 5.4, p. 97); see [finite conjunctive query entailment for fluted two-variable guarded logic with a transitive guard is undecidable](finite-cq-entailment-fluted-gf2-transitive-guard-is-undecidable.md). In description-logic terms, the source states that for fixed role names $p, h, \bar h$, both finite and general conjunctive query entailment are undecidable for TBoxes of the form $\mathcal T \cup \{\mathrm{tr}(p), p \subseteq h \cup \bar h\}$ where $\mathcal T$ is an $\mathcal{ALC}^{\cap_\top}$-TBox (extending $\mathcal{ALC}$ with concept expressions $\exists(r \cap s).\top$), already for queries not mentioning the transitive role $p$ (KR 2025, Section 5, Corollary 5.5, p. 97). The source notes that Theorem 5.4 strengthens the undecidability of union-of-conjunctive-queries entailment over $\mathrm{GF}^2$ with transitive guards by G. Gottlob, A. Pieris and L. Tendera, *Querying the Guarded Fragment with Transitivity*, ICALP 2013, Theorem 2 (not read; unverified) by restricting the logic to fluted formulas, replacing unions of conjunctive queries by a single conjunctive query, and covering finite models (KR 2025, Section 1, p. 89 and Section 5, p. 96). By contrast, the source proves that satisfiability of $\mathrm{RGF}$ is $2\mathrm{EXPTIME}$-complete (KR 2025, Section 4.2, Theorem 4.6, p. 94) and that entailment of tree-shaped conjunctive queries over $\mathrm{RGF}$ knowledge bases reduces to satisfiability and is $2\mathrm{EXPTIME}$-complete (KR 2025, Section 4.3, Theorem 4.8, p. 96).

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [Conjunctive query entailment](conjunctive-query-entailment.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The infinite octant tiling problem is undecidable](octant-tiling-is-undecidable.md)
- [The infinite octant tiling problem reduces to non-entailment of the grid-closing query](infinite-octant-tiling-reduces-to-non-entailment.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 1, p. 89; Section 3, p. 91; Section 4.2, Theorem 4.6, p. 94; Section 4.3, Theorem 4.8, p. 96; Section 5, Theorem 5.4 and Corollary 5.5, pp. 96–97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Section 5, Theorem 5.4 and Corollary 5.5, p. 9; Appendix C.4, p. 20.
