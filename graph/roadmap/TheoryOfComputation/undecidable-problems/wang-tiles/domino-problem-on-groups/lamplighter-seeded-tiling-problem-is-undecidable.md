# The seeded tiling problem on the lamplighter group is undecidable

Let $G$ be a finitely generated [group](../../../../GroupTheory/group-basics/group.md) with a finite symmetric generating set $S$. For a finite set $A$ of colors, a *tileset* is a subset $\Pi \subseteq A \times S \times A$, and a *tiling* of $G$ by $\Pi$ is a coloring $\varphi : G \to A$ with $(\varphi_g, s, \varphi_{gs}) \in \Pi$ for all $g \in G$ and $s \in S$. The *seeded tiling problem* of $(G, S)$ asks, given $A$, $\Pi$ and a seed color $a_0 \in A$, whether there is a tiling $\varphi$ with $\varphi_1 = a_0$ at the identity.

**Theorem (Bartholdi and Salo).** For the [lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md) $L = \mathbb Z/2 \wr \mathbb Z = \langle a, b \mid (a^n b^{-n})^2 \text{ for all } n \ge 1 \rangle$ with $S = \{a^{\pm1}, b^{\pm1}\}$, the seeded tiling problem is undecidable: no algorithm decides, for every finite $A$, tileset $\Pi \subseteq A \times S \times A$ and $a_0 \in A$, whether a tiling of $L$ by $\Pi$ with color $a_0$ at the identity exists. Here $L$ is the semidirect product $\left(\bigoplus_{i \in \mathbb Z} \mathbb Z/2\right) \rtimes \mathbb Z$ of the linked page, with $a = (0, 1)$ and $b = (\delta_0, 1)$, where $\delta_0$ is $1$ at $0$ and $0$ elsewhere (the source's $b = da$ with $d = (\delta_0, 0)$, Section 4).

## Remarks

The source's claims beyond the statement above. "This group is not virtually free, and it does not contain geometrically any plane or hyperbolic plane." (Section 1, before Theorem A.) "It is also easy to see that groups with unsolvable word problem have unsolvable tiling problem. To the best of our knowledge, all groups known up to now to have unsolvable tiling problem fall in one of these two classes." (Section 1; the other class is that of groups geometrically covered by sufficiently regular planes.) "[S]traightforward considerations show that the both tiling problems are solvable for free groups, and more generally virtually free groups (namely groups with a free subgroup of finite index)." (Section 1; see also [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md).) "The tiling problem of the lamplighter group and Diestel-Leader graphs are undecidable." (Conjecture 1.1, posed as open.) For the lamplighter group the unseeded tiling problem was later shown undecidable: see [the domino problem of the lamplighter group is undecidable](the-domino-problem-of-the-lamplighter-group-is.md).

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Weak simulation of graph families transfers solvability of the tiling problem](weak-simulation-of-graph-families-transfers-solvability.md)
- [The comb simulation of the plane on the lamplighter group](comb-simulation-of-the-plane-on-the-lamplighter-group.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Proof sketch

This is the first proof of the source (Corollary 5.3). Apply the theorem on weak simulation of families with $\Gamma$ the family of Cayley graphs of $L$ labelled by the configurations of the comb with tile $\mathtt a$ at the identity, $\Delta$ the family consisting of the plane, and the simulator of the comb simulation: the configuration $\eta^\circ$ gives condition 1, as it simulates exactly the plane, and every configuration gives condition 2, as its simulated graph contains the plane. The tiling problem of the plane is undecidable: a Wang tile set $W$ gives the instance whose vertices are the tiles of $W$, with an edge labelled $\rightarrow$ (resp. $\leftarrow$, $\uparrow$, $\downarrow$) from $t$ to $t'$ when $t'$ may sit to the right of (resp. to the left of, above, below) $t$, and the plane maps to this instance exactly when $W$ tiles the plane. So the tiling problem of $\Gamma$ is undecidable. An instance of the latter is a finite graph $\mathcal F$ labelled by the comb's tiles and the generators. Combining $\mathcal F$ with the comb's tileset gives, for each of the finitely many vertices $v$ of $\mathcal F$ with tile $\mathtt a$, a seeded instance of $L$ with the vertices of $\mathcal F$ as colours and seed $v$, and the instance $\mathcal F$ has a solution exactly when one of these seeded instances has. A decision procedure for the seeded tiling problem of $L$ would therefore decide the tiling problem of $\Gamma$. The source gives a second proof with the [sea-level simulation](sea-level-simulation-of-the-quadrant-on-the-lamplighter-group.md) and the theorem that [simulation transfers solvability of the tiling problem](simulation-transfers-solvability-of-the-tiling-problem.md).

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 4 (the generators $a$ and $b = da$); Section 1 (tilings and the seeded tiling problem, the context quoted under Remarks, Conjecture 1.1), Theorem A, and Corollary 5.3 with its proof; the summary of the proof of Theorem A in Section 1.
