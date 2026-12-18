# Monomodal memory logic satisfiability is undecidable

No algorithm decides, given a formula of $\mathcal{ML}(\mathsf r,\mathsf k)$, whether it holds
at some world of a single-relation Kripke model with initially empty memory.

The proof starts from the undecidable tiling problem. It adapts the grid encoding for concept
consistency in $\mathcal{ALC}_{\mathrm{self}}$: the modal box and diamond replace the quantifiers
along the role $R$, and the remember and known operations replace the source's $\mathsf I$ and
$\mathsf{me}$ in the tiling construction.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Give the grid-to-formula reduction as a separate result. Record the exact grid conventions, the formula that encodes the local tile constraints, and the correctness argument in both directions for one relation and empty initial memory.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Theorem 1 and its proof, p. 5.
- M. Marx, “Narcissists, Stepmothers and Spies,” *Proceedings of the 2002 International Workshop on Description Logics*, CEUR Workshop Proceedings 53, 2002 ([proceedings PDF](https://ceur-ws.org/Vol-53/narcists.pdf)): §3, Theorem 2, formulas (5)–(13) and Fig. 1, PDF pp. 5–7.
