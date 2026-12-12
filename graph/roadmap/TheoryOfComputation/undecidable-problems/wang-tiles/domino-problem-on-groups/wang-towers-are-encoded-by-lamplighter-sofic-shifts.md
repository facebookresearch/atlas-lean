# Wang towers are encoded by lamplighter sofic shifts

Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ be the lamplighter group, let $\mathcal S=(\mathbb Z/2)^{(\mathbb Z+1/2)}$, and write $\mathcal S=\mathcal H\times\mathcal V$ for the lamps strictly to the left and right of the lamplighter. For $n\ge 0$, the finite subgroup $\mathcal S_n=\mathcal H_n\times\mathcal V_n$ is identified, after choosing a bit sequence $b$, with the square $\{0,\ldots,2^n-1\}^2$ by the binary-coordinate maps $\eta_b\times\nu_b$ of Equation (4) of the source.

For a finite Wang tileset $B\subseteq D^{\{N,E,S,W\}}$, a *Wang tower* is a coloring $x:\mathcal S\to B$ for which, under one such coherent family of identifications, every $\mathcal S_n$ is a valid $2^n\times2^n$ Wang tiling and its tiling is one quadrant of the tiling of $\mathcal S_{n+1}$. Equivalently it is a compatible tower of square tilings, or a tiling of a plane, half-plane, or quadrant. Thus $B$ admits a Wang tower if and only if it tiles the plane.

**Theorem.** From $B$ one can effectively construct a subshift of finite type on $\mathcal L$ whose restriction to every coset of $\mathcal S$ projects exactly to the Wang towers for $B$. Consequently nonemptiness of this lamplighter subshift is equivalent to existence of arbitrarily large square tilings by $B$.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Expansion

Definition 5.1 should be separated into the finite subgroups $\mathcal H_n,\mathcal V_n,\mathcal S_n$, their binary-coordinate maps, and compatible Wang towers. The proof then needs the almost-odometric substitution, Proposition 4.4's sofic realization on $\mathcal L$, the two synchronized copies that carry east and north neighbors, and the finite matching constraints of Section 5.1. Remark 5.2 supplies the reduction from arbitrarily large square tilings.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Definition 5.1, Section 5.1, and Remark 5.2.
