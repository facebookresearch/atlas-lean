# A domino system tiles some square torus exactly when τ and its domino formula are finitely globally satisfiable over Γ

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../elementary-modal-logics/square-torus-domino-tiling.md), let $\lambda^{\mathcal D}$ be its [domino formula](domino-formula-of-a-domino-system.md), let $\tau$ be the [modal grid formula](modal-grid-formula-tau.md), and let $\Gamma$ be the [degree-guarded grid sentence](degree-guarded-grid-sentence.md). Then the following are equivalent:

- there is an integer $m \ge 1$ such that $\mathcal D$ tiles the square torus $\mathbb Z_m \times \mathbb Z_m$: there is a map $t : \mathbb Z_m \times \mathbb Z_m \to D$ with $(t(i, j), t((i + 1) \bmod m, j)) \in D_H$ and $(t(i, j), t(i, (j + 1) \bmod m)) \in D_V$ for all $i, j \in \mathbb Z_m$;
- $\tau \wedge \lambda^{\mathcal D}$ is [finitely globally satisfiable](../global-satisfiability-over-elementary-frames.md) over $\mathcal K_\Gamma$: there is a [Kripke model](../../kripke-semantics/kripke-model.md) $(W, R, V)$ with $W$ finite and nonempty and $(W, R)$ [satisfying](../../standard-translation-of-modal-logic/frame-models.md) $\Gamma$ in which $\tau \wedge \lambda^{\mathcal D}$ [holds at every world](../../kripke-semantics/valid.md).

The page assumes that $m \ge 1$, and, as the linked definition of global satisfiability does, that the set of worlds is nonempty; it reads "a finite $\mathcal K_\Gamma$-based model of $\tau \wedge \lambda^{\mathcal D}$" as a model in which $\tau \wedge \lambda^{\mathcal D}$ holds at every world.

## Remarks

The source states, after the proof of Fact 6: "Finite case is similar — we show that $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m$ if and only if there exists a finite $\mathcal K_\Gamma$-based model of $\tau \wedge \lambda^{\mathcal D}$ (see [17])." (Michaliszyn, Otop and Witkowski, p. 146), where "By $\mathbb Z_m$ we denote the set $\{0, 1, \ldots, m-1\}$." (p. 144) and "We say that a formula $\varphi$ is globally satisfied in $\mathfrak M$, denoted as $\mathfrak M \models \varphi$, if for all worlds $w$ of $\mathfrak M$, we have $\mathfrak M, w \models \varphi$." (p. 144). Its reference [17], Michaliszyn and Otop, writes "Notice that both proofs work also for the finite satisfiability problem, i.e. satisfiability over the class of finite structures from $\mathcal K_\Gamma$." (authors' copy, p. 9). The source does not say that $m \ge 1$ or that the set of worlds is nonempty; the page adds both.

## Depends on

- [Domino systems on square tori](../elementary-modal-logics/square-torus-domino-tiling.md)
- [The domino formula of a domino system](domino-formula-of-a-domino-system.md)
- [The modal grid formula τ](modal-grid-formula-tau.md)
- [The degree-guarded grid sentence Γ](degree-guarded-grid-sentence.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Finite Global Satisfiable](../../standard-translation-of-modal-logic/finite-global-satisfiable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Frame Models](../../standard-translation-of-modal-logic/frame-models.md)
- [Global validity in a Kripke model](../../kripke-semantics/valid.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, global satisfaction; Section 2.1, p. 144, Definition 3 (tilings of $\mathbb Z_m \times \mathbb Z_l$); Section 3, p. 146, the finite case after Fact 6.
- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section VIII, p. 9 of that copy, the remark on finite satisfiability.
