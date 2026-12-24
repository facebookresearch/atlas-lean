# Model checking strategy logic with imperfect information is undecidable

In strategy logic with imperfect information ($\mathrm{SL}_{ii}$), each strategy quantifier specifies an observation. A strategy chosen by that quantifier must prescribe the same action after any two finite plays with the same sequence of observations (synchronous perfect recall). The finite sets of atomic propositions, agents, strategy variables and observation symbols are part of the input (Berthon et al., Sections II.B–C, Definitions 1–3).

**Theorem (Berthon, Maubert, Murano, Rubin and Vardi).** The model-checking problem for [Strategy logic with imperfect information](strategy-logic-with-imperfect-information.md) is undecidable: there is no algorithm that, given an $\mathrm{SL}_{ii}$ sentence $\Phi$ and a finite concurrent game structure with imperfect information $\mathcal{G}$, decides whether $\mathcal{G} \models \Phi$.

Here $\mathcal{G} \models \Phi$ means that $\Phi$ holds on the one-position play consisting of the initial position of $\mathcal{G}$ (Section II.C, after Definition 3).

## Depends on

- [Strategy logic with imperfect information](strategy-logic-with-imperfect-information.md)
- [Formula](formula-2.md)
- [Model](model.md)
- [Indistinguishable](indistinguishable.md)
- [Uniform](uniform.md)
- [Semantics](semantics.md)
- [True In](true-in-2.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Concurrent game structures with partial observation](atlsc-satisfiability-under-partial-observation/concurrent-game-structure-with-partial-observation.md)
- [All Strategies](all-strategies.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- **Undecidability of coalition reachability.** In a finite multiplayer game with imperfect information, can the members of a given coalition each choose a strategy based on their own observation history so that every play consistent with those strategies from the initial position visits a designated target set? Berthon et al. cite Peterson, Reif and Azhar for the undecidability of this problem (Section II.D, paragraph before Theorem 1, reference [17]).
- **Expressibility of coalition reachability.** There is an effective translation of such a game, coalition and target set into a finite model and an $\mathrm{SL}_{ii}$ sentence. The model satisfies the sentence exactly when the coalition can force a visit to the target set (Berthon et al., Section II.D, paragraph before Theorem 1, and Section II.E, Proposition 2, reachability case).

## Remarks

The source's claims beyond the statement above. Berthon et al. prove that model checking is decidable for *hierarchical instances*: whenever one strategy quantifier lies within the scope of another, the inner observation relation is a subset of the outer one (Section II.D, Definition 4 and Theorem 2). They also prove that model checking the companion logic $\mathrm{QCTL}^{*}_{ii}$ (quantified $\mathrm{CTL}^{*}$ with imperfect information) is undecidable under tree semantics (Section III.D, Theorem 3).

## Sources

- R. Berthon, B. Maubert, A. Murano, S. Rubin and M. Y. Vardi, "Strategy logic with imperfect information", in *32nd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2017)*, IEEE, 2017, pp. 1–12, doi:10.1109/LICS.2017.8005136; read as the extended version arXiv:1805.12592v2, <https://arxiv.org/abs/1805.12592v2>: Theorem 1 (undecidability of $\mathrm{SL}_{ii}$ model checking) in Section II.D of arXiv:1805.12592v2, and the introduction (Section I) for $\mathrm{QCTL}^*_{ii}$.
