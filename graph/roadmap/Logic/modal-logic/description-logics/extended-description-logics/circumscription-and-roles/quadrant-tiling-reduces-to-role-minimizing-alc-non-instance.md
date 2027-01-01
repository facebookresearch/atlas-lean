# Quadrant tiling reduces to non-instance checking in role-minimizing ALC

Let $P$ be a quadrant tiling instance, with the TBox $\mathcal T_P$ and the circumscription pattern $CP_P$ of the [ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md), and let $a$ be an individual name. The cKB $\mathrm{Circ}_{CP_P}(\mathcal T_P,\varnothing)$ has a model $\mathcal I$ with $a^{\mathcal I}\notin D^{\mathcal I}$ if and only if $P$ has a solution. Equivalently, $a$ is not an instance of $D$ with respect to this cKB exactly when $P$ has a solution (Lemma 27).

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [The ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md)

## Proof depends on

- [Preferred models of the ALC tiling TBox that avoid D at an individual have commuting grid squares](tiling-tbox-preferred-models-have-commuting-squares.md)
- [Total successors with commuting squares give a map from the quadrant grid](commuting-successors-give-a-quadrant-grid-map.md)

## Proof sketch

Given a solution $\tau$, interpret everything on $\mathbb N\times\mathbb N$: $x$ and $y$ are the horizontal and vertical successor relations, $A_t$ holds at the points that $\tau$ labels $t$, $N$ is the whole domain, $D$ is empty, $B$ holds at the points with both coordinates positive, and $a$ names the origin. This is a model of $\mathcal T_P$, and it is minimal: a smaller model cannot shrink $x$, $y$ or any $A_t$ because of the first two inclusions, and it cannot shrink $N$ because two-step paths along $x$ then $y$ and along $y$ then $x$ meet at the same point, so the second disjunct of $\top\sqsubseteq N\sqcup(\exists x.\exists y.B\sqcap\exists y.\exists x.\neg B)$ is empty whatever $B$ is.

Conversely, let $\mathcal I$ be a model of the cKB with $a^{\mathcal I}\notin D^{\mathcal I}$. Every element has an $x$-successor and a $y$-successor by the first inclusion, and squares commute at every element connected to $a^{\mathcal I}$ by the commuting-squares lemma, so the grid-map lemma gives $\pi:\mathbb N\times\mathbb N\to\Delta^{\mathcal I}$ with $\pi(0,0)=a^{\mathcal I}$. Labelling $(i,j)$ by the unique $t$ with $\pi(i,j)\in A_t^{\mathcal I}$, which exists by the second inclusion, gives a solution of $P$ by the third.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, the TBox (66)–(72), the circumscription pattern before Lemma 27, and Lemma 27 with its proof, pp. 751–752.
