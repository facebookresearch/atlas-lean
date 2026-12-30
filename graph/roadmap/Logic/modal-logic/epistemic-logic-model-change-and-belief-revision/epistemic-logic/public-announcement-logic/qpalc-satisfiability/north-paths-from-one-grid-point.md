# North paths of equal length from one grid point have PALC-indistinguishable endpoints

Let $T$ be a finite set of Wang tiles over a finite colour set with a designated tile $\tau^*\in T$. Use the grid formula $\Psi_T^{\vee}$ as printed by Galimullin and Kuijer: in the linked grid formula take the outer connective of $\mathit{state\_col}$ to be a disjunction over the tiles, as in its Remarks. Let $M=(S,\sim,V)$ have equivalence relations for $h,v,s$ and let $M_w\models\Psi_T^{\vee}$.

Start the coordinate labelling at the class of $w$. Suppose a grid point $X$ has label $(i,j)$ with $i,j\in\mathbb N$. Let $k\ge 1$ be an integer. If $A$ and $B$ each receive $(i,j+k)$ by a path of exactly $k$ north steps from this same $X$, then $A$ and $B$ are PALC-indistinguishable.

## Depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md), including the printed variant of the colour clause.
- [Grid points and their coordinate labels](labels-of-grid-points.md), for north steps and the initial labelling.
- [PALC indistinguishability of grid points](palc-indistinguishability-of-grid-points.md), for the conclusion.
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), for the model and the announcement semantics.

## Proof depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md), for $\mathit{all\_parts}$, $\mathit{one\_pos}$ and $\mathit{up}$ under common knowledge.
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), for restriction to the states that satisfy the announcement.

## Sources

- R. Galimullin and L. B. Kuijer, [*Satisfiability of Arbitrary Public Announcement Logic with Common Knowledge is Σ¹₁-hard*](https://arxiv.org/pdf/2307.05060v1), TARK 2023, *Electronic Proceedings in Theoretical Computer Science* **379** (2023), 260–271, arXiv:2307.05060v1, §3.1, proof of Lemma 2, Claim 1 and its induction on the number of north steps; §3.1, definitions of $\mathit{state\_col}$ and $\mathit{up}$; §2, Definition 2.3.
