# Finite conjunctive query entailment for fluted two-variable guarded logic with a transitive guard is undecidable

The finite conjunctive query entailment problem for the guarded fragment with regular guards is undecidable, already for its fluted two-variable fragment with a single transitive guard.

**Theorem (Bednarczyk and Kieroński).** The finite [conjunctive query entailment](conjunctive-query-entailment.md) problem for the [guarded fragment with regular guards](guarded-fragment-with-regular-guards.md) $\mathrm{RGF}$ is undecidable, and it remains undecidable when restricted to sentences $\varphi$ of the fluted two-variable guarded fragment with a single transitive guard $P$: neither the predicate asserting $\varphi \models_{\mathrm{fin}} q$ on all pairs $(\varphi, q)$ with $\varphi \in \mathrm{RGF}$, nor its restriction to sentences $\varphi$ in the fluted two-variable guarded fragment with a single transitive guard, is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

This is the finite-model case of Theorem 5.4 of Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97; also arXiv:2509.09218v1, p. 9). The page inherits the signature and computable coding conventions of [conjunctive query entailment](conjunctive-query-entailment.md).

The source's claims beyond the statement above. The source also transfers the finite-model undecidability result to TBoxes $\mathcal T \cup \{\mathrm{tr}(p), p \subseteq h \cup \bar h\}$ with $\mathcal T$ an $\mathcal{ALC}^{\cap_\top}$-TBox, already for queries not mentioning $p$ (KR 2025, Section 5, Corollary 5.5, p. 97; arXiv:2509.09218v1, p. 9). By contrast, finite satisfiability of $\mathrm{RGF}$ is left open in the source, which establishes a conditional lifting from finite satisfiability of ICPDL (KR 2025, Section 4.2, Corollary 4.7, p. 94).

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [Conjunctive query entailment](conjunctive-query-entailment.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Models of the snake axiomatization encode snakes](snake-encoding-correctness.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Two obstacles prevent a complete expansion of the finite-model reduction from the currently available sources.

1. **Unsettled tiling prerequisite.** KR 2025 (Section 5, p. 97) defines the finite octant tiling problem without distinguished first and last tiles, citing Bresolin et al., ECAI 2010 (whose proof of Theorem 17 treats only the infinite second octant). Appendix C.4 (p. 20) of the unrefereed extended version arXiv:2509.09218v1 modifies the problem to include distinguished tiles $t_{\mathrm{fst}}$ and $t_{\mathrm{lst}}$ for the first and last cells of $\mathbb O_N$, notes that the authors could not locate a definitive published reference for its undecidability, and defers the details of a Minsky-machine reduction to a planned journal version. A complete expansion needs a settled source for the undecidability of the finite octant tiling problem with distinguished corner tiles (or another settled finite tiling problem).
2. **Gaps in the printed finite-snake reduction.** KR 2025 (Section 5, Lemma 5.3 (C), p. 97) states $\mathfrak f(N, M) \in L^{\mathfrak A} \cap T_0^{\mathfrak A}$ for the final pair $(N, M)$, whereas Appendix C.3 (p. 20) establishes only $\mathfrak f(N, M) \in L^{\mathfrak A}$. In Appendix C.4 (p. 20), the finite-case conjunct $\forall x_1\,(L(x_1) \to T_0(x_1) \to T_{t_{\mathrm{lst}}}(x_1))$ conflicts with $\mathrm{irrel}(x_1) = T_0(x_1) \land \neg E(x_1)$ on odd columns, and axiom $(\mathrm{PL})$ propagates $L$ only forward along $V$ (downward in even columns), leaving the top element of an even column unconstrained by $L$. A complete expansion requires a settled source proving a corrected finite-snake encoding and reduction (for instance, the planned journal version of Bednarczyk and Kieroński), or a settled alternative reduction to finite conjunctive query entailment.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 4.2, Corollary 4.7, p. 94; Section 5, Lemma 5.3, Theorem 5.4 and Corollary 5.5, pp. 96–97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Section 5, pp. 8–9; Appendix C.3–C.4, Lemma C.7, pp. 19–20.
- D. Bresolin, D. Della Monica, V. Goranko, A. Montanari and G. Sciavicco, "Metric Propositional Neighborhood Logics: Expressiveness, Decidability, and Undecidability", authors' copy, 7 pages, <https://www.math.unipd.it/~bresolin/papers/ecai2010.pdf>: Section 5, proof of Theorem 17, p. 6; published in *ECAI 2010: 19th European Conference on Artificial Intelligence*, Frontiers in Artificial Intelligence and Applications 215, IOS Press, 2010, pp. 695–700, [doi:10.3233/978-1-60750-606-5-695](https://doi.org/10.3233/978-1-60750-606-5-695) (not read; unverified).
