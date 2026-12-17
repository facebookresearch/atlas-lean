# Wang towers are encoded by lamplighter sofic shifts

Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ be the lamplighter group, let $\mathcal S=(\mathbb Z/2)^{(\mathbb Z+1/2)}$, and write $\mathcal S=\mathcal H\times\mathcal V$ for the lamps strictly to the left and right of the lamplighter. For $n\ge 0$, the finite subgroup $\mathcal S_n=\mathcal H_n\times\mathcal V_n$ is identified, after choosing a bit sequence $b$, with the square $\{0,\ldots,2^n-1\}^2$ by the binary-coordinate maps $\eta_b\times\nu_b$ of Equation (4) of the source.

For a finite Wang tileset $B\subseteq D^{\{N,E,S,W\}}$, a *Wang tower* is a coloring $x:\mathcal S\to B$ for which, under one such coherent family of identifications, every $\mathcal S_n$ is a valid $2^n\times2^n$ Wang tiling and its tiling is one quadrant of the tiling of $\mathcal S_{n+1}$. Equivalently it is a compatible tower of square tilings, or a tiling of a plane, half-plane, or quadrant. Thus $B$ admits a Wang tower if and only if it tiles the plane.

**Encoding and existence.** From $B$ one can effectively construct a subshift of finite type on $\mathcal L$ such that the projection of every configuration on each coset of $\mathcal S$ is a Wang tower for $B$. Nonemptiness is equivalent to the existence of arbitrarily large square tilings by $B$. The reverse implication here concerns existence of a configuration, not a lift of each specified tower.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)

## Proof depends on

None.

## Expansion

Definition 5.1 should be separated into the finite subgroups $\mathcal H_n,\mathcal V_n,\mathcal S_n$, their binary-coordinate maps, and compatible Wang towers. The proof then needs the almost-odometric substitution, Proposition 4.4's sofic realization on $\mathcal L$, the two synchronized copies that carry east and north neighbors, and the finite matching constraints of Section 5.1. Remark 5.2 supplies the reduction from arbitrarily large square tilings.

- Prove that for every substitution $\tau : A \to \mathcal P(A^2)$ the induction to $\mathcal L$ of the $\mathcal S$-subshift $Y_\tau$, in which every $\mathcal H$-coset carries a point of $X_\tau$ and all these points share one branching direction, is sofic (Bartholdi and Salo, 2024, arXiv:2402.14508v1, Proposition 4.4, p. 10, and its proof, p. 12).
- Prove that for an almost odometric substitution $\tau_0$ on $A_0$ and the substitution $\tau(a, (b, b')) = \{((\tau_0(a)_1, (b, b'')), (\tau_0(a)_2, (b'', b'))) : b'' \in B\}$ on $A = A_0 \times B^2$, there is a sofic shift $Z_1 \subseteq A^{\mathcal L}$ whose restriction to $\mathcal S$ is $Y_\tau$ (Bartholdi and Salo, 2024, arXiv:2402.14508v1, §5.1, p. 17).
- Exchange $\mathcal H$ and $\mathcal V$ and construct $Z_2$ so that its restriction to $\mathcal S$ **equals** the synchronized vertical shift: every $\mathcal V$-coset carries a point of $X_\tau$ with a common branching direction, and every such synchronized family occurs as a restriction (Bartholdi and Salo, §5.1, p. 17).
- Prove that the substitution $\tau$ on $A = A_0 \times B^2$ is uniquely decodable (stated without proof in Bartholdi and Salo, 2024, arXiv:2402.14508v1, §5.1, p. 17).
- Prove that after normalization the $B^2$-component of a configuration of $Z_1$ on each $\mathcal H_n$ uses the standard branching direction (Bartholdi and Salo, 2024, arXiv:2402.14508v1, §5.1, p. 17).
- Identify the node symbols of the two shifts and impose the east and north color matches. Show that the projection on each $\mathcal S$-coset gives a compatible tower. For nonemptiness in the reverse direction, start from a tiling of the whole plane and construct compatible horizontal and vertical encodings (Bartholdi and Salo, §5.1, p. 17). Lifting a prescribed tower with permanent boundary edges would require a separate argument: a legal square need not admit the required exterior neighbors.
- By compactness, tilings of unbounded square sizes yield a plane tiling, and a plane tiling restricts to squares of every size. A decision procedure for the square-size condition would therefore decide the planar domino problem (Bartholdi and Salo, Remark 5.2, p. 18).

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Definition 5.1, Section 5.1, and Remark 5.2.
- arXiv:2402.14508v1 (2024), read; published as L. Bartholdi and V. Salo, *Transactions of the American Mathematical Society* (2026). The step locators follow this version.
