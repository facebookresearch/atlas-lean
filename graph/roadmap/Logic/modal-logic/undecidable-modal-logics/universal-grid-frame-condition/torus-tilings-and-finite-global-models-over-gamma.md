# A domino system tiles some square torus exactly when τ and its domino formula are finitely globally satisfiable over Γ

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../elementary-modal-logics/square-torus-domino-tiling.md), let $\lambda^{\mathcal D}$ be its [domino formula](domino-formula-of-a-domino-system.md), let $\tau$ be the [modal grid formula](modal-grid-formula-tau.md), and let $\Gamma$ be the [degree-guarded grid sentence](degree-guarded-grid-sentence.md). Michaliszyn, Otop and Witkowski state, as the finite case of Fact 6 (p. 146), that the following are equivalent:

- there is an integer $m \ge 1$ such that $\mathcal D$ tiles the square torus $\mathbb Z_m \times \mathbb Z_m$: there is a map $t : \mathbb Z_m \times \mathbb Z_m \to D$ with $(t(i, j), t((i + 1) \bmod m, j)) \in D_H$ and $(t(i, j), t(i, (j + 1) \bmod m)) \in D_V$ for all $i, j \in \mathbb Z_m$;
- $\tau \wedge \lambda^{\mathcal D}$ is [finitely globally satisfiable](../global-satisfiability-over-elementary-frames.md) over $\mathcal K_\Gamma$: there is a [Kripke model](../../kripke-semantics/kripke-model.md) $(W, R, V)$ with $W$ finite and nonempty and $(W, R)$ [satisfying](../../standard-translation-of-modal-logic/frame-models.md) $\Gamma$ in which $\tau \wedge \lambda^{\mathcal D}$ [holds at every world](../../kripke-semantics/valid.md).

Neither they nor Michaliszyn and Otop, to whom they refer for it, print a proof of the equivalence.

The page assumes that $m \ge 1$, and, as the linked definition of global satisfiability does, that the set of worlds is nonempty; it reads the source's finite $\mathcal K_\Gamma$-based model of $\tau \wedge \lambda^{\mathcal D}$ as a model in which $\tau \wedge \lambda^{\mathcal D}$ holds at every world.

## Remarks

The source's claims beyond the statement above. Michaliszyn, Otop and Witkowski state the equivalence after the proof of Fact 6 as the finite case, which they call similar, and refer to [17] for it (p. 146); they write $\mathbb Z_m$ for the set $\{0, 1, \ldots, m-1\}$ (p. 144), and they call a formula globally satisfied in a model when it holds at every world of the model (p. 144). Their reference [17], Michaliszyn and Otop, notes that its two proofs carry over to the finite satisfiability problem over $\mathcal K_\Gamma$ (authors' copy, p. 9). The source does not say that $m \ge 1$ or that the set of worlds is nonempty; the page adds both. Neither source proves the equivalence: Michaliszyn, Otop and Witkowski state it without proof, and the remark of Michaliszyn and Otop comes with no proof for $\Gamma$.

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

- [Horizontal and vertical successors share a diagonal successor over Γ](grid-successors-share-a-diagonal-over-gamma.md)

## Expansion

The [local square-completion lemma](grid-successors-share-a-diagonal-over-gamma.md) gives a common diagonal successor for the two grid moves in a model of $\Gamma$ and $\tau$. The finite equivalence stated after Fact 6 (p. 146) still needs two steps: extracting a tiling whose adjacencies wrap consistently in both directions from a finite model, and constructing a finite frame satisfying $\Gamma$ with a valuation that makes $\tau \wedge \lambda^{\mathcal D}$ true at every world from a square-torus tiling.

Leads:

- J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability versus Finite Satisfiability in Elementary Modal Logics*, *Fundamenta Informaticae* 163(2), 2018, pp. 165–188, <https://doi.org/10.3233/FI-2018-1736>, a later paper of the authors of the first source;
- the finite case in the paper to which Michaliszyn and Otop refer for the domino encoding, written for a three-variable sentence without equality rather than for $\Gamma$: E. Kieroński, J. Michaliszyn and J. Otop, *Modal Logics Definable by Universal Three-Variable Formulas*, FSTTCS 2011, LIPIcs 13, pp. 264–275, Lemma 5(ii) and its proof, pp. 269–270, and its journal version, J. Michaliszyn, J. Otop and E. Kieroński, *On the Decidability of Elementary Modal Logics*, *ACM Transactions on Computational Logic* 17(1), 2015, Claim 3.1(ii) and its proof, pp. 1:8–1:9 of the authors' copy; #49103 records a problem with the last step of both proofs.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, global satisfaction; Section 2.1, p. 144, Definition 3 (tilings of $\mathbb Z_m \times \mathbb Z_l$); Section 3, p. 146, the finite case after Fact 6.
- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section VIII, p. 9 of that copy, the remark on finite satisfiability.
