# A domino system tiles ℕ × ℕ exactly when τ and its domino formula are globally satisfiable over Γ

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../elementary-modal-logics/square-torus-domino-tiling.md), let $\lambda^{\mathcal D}$ be its [domino formula](domino-formula-of-a-domino-system.md), let $\tau$ be the [modal grid formula](modal-grid-formula-tau.md), and let $\Gamma$ be the [degree-guarded grid sentence](degree-guarded-grid-sentence.md). Then the following are equivalent:

- $\mathcal D$ tiles $\mathbb N \times \mathbb N$: there is a map $t : \mathbb N \times \mathbb N \to D$ with $(t(i, j), t(i + 1, j)) \in D_H$ and $(t(i, j), t(i, j + 1)) \in D_V$ for all $i, j \in \mathbb N$, that is, a solution of the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for the triple $(D, D_H, D_V)$;
- $\tau \wedge \lambda^{\mathcal D}$ is [globally satisfiable](../global-satisfiability-over-elementary-frames.md) over $\mathcal K_\Gamma$: there is a [Kripke model](../../kripke-semantics/kripke-model.md) $(W, R, V)$ with $W$ nonempty and $(W, R)$ [satisfying](../../standard-translation-of-modal-logic/frame-models.md) $\Gamma$ in which $\tau \wedge \lambda^{\mathcal D}$ [holds at every world](../../kripke-semantics/valid.md).

The page assumes, as the linked definition of global satisfiability does, that the set of worlds is nonempty; it reads "a $\mathcal K_\Gamma$-based model of $\tau \wedge \lambda^{\mathcal D}$" as a model in which $\tau \wedge \lambda^{\mathcal D}$ holds at every world.

## Remarks

The source states: "**Fact 6.** $\mathcal D$ tiles $\mathbb N \times \mathbb N$ if and only if there exists a $\mathcal K_\Gamma$-based model of $\tau \wedge \lambda^{\mathcal D}$." (Michaliszyn, Otop and Witkowski, p. 146), where "We say that a formula $\varphi$ is globally satisfied in $\mathfrak M$, denoted as $\mathfrak M \models \varphi$, if for all worlds $w$ of $\mathfrak M$, we have $\mathfrak M, w \models \varphi$." (p. 144), and its argument for the grid begins "Observe that each non-empty model of this formula contains a world satisfying $P_{00}$." (p. 146). The source does not say that the set of worlds is nonempty; the page adds it.

## Depends on

- [Domino systems on square tori](../elementary-modal-logics/square-torus-domino-tiling.md)
- [The domino formula of a domino system](domino-formula-of-a-domino-system.md)
- [The modal grid formula τ](modal-grid-formula-tau.md)
- [The degree-guarded grid sentence Γ](degree-guarded-grid-sentence.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Global Satisfiable](../../standard-translation-of-modal-logic/global-satisfiable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Frame Models](../../standard-translation-of-modal-logic/frame-models.md)
- [Global validity in a Kripke model](../../kripke-semantics/valid.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, global satisfaction; Section 2.1, p. 144, Definition 3 (tilings of $\mathbb N \times \mathbb N$); Section 3, p. 145, Figure 1 (the structure $\mathfrak G_{\mathbb N}$ and its fragment), and p. 146, the grid argument, Fact 6 and its proof.
- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section VIII, pp. 9–10 of that copy, the grid argument for $\Gamma$.
