# Undecidability over transitive frame classes containing all finite strict orders

Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Let $\mathcal T$ be a class of transitive frames containing, for every $k\in\mathbb N$, an isomorphic copy of $(\{0,1,\ldots,k\},<)$, where $<$ is strict natural-number order. Global consequence $\vdash_{\mathcal T_{\mathsf A}}$ from finite premises is undecidable, already on three variables. In particular this holds for $K4_{\mathsf A}$, the class of all safe transitive models over algebras in $\mathsf A$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Many-valued modal formula](modal-formula.md) — the syntax of the three-variable inputs.
- [Safe many-valued Kripke model](safe-kripke-model.md) — the modal evaluation clauses and the safety condition.
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Local consequence in transitive modal many-valued logics is undecidable](../local-transitive-modal-many-valued-logics.md)
- [Local consequence in many-valued Kripke models](local-consequence.md)
- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md) — undecidability over some finite alphabet with a primitive recursive coding.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) — closure of machine decidability under computable preimages.
- [Decidability is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md) — closure under negation for predicates on primitive recursively encodable types.

## Expansion

What remains is a computable translation of Post correspondence instances into three-variable sequents with finite premises, including the local-to-global correspondence for boxed premises on the relevant generated models. For a solvable instance the sequent must have a global countermodel on some $(\{0,1,\ldots,k\},<)$; for an unsolvable instance it must have none on any transitive frame.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Corollary 3.10 (p. 1591), with the algebra hypotheses on p. 1585.
