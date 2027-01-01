# Tits alternative for word-hyperbolic groups via boundary ping-pong

Every subgroup $H$ of a word-hyperbolic group $G$ is either elementary (finite or virtually $\mathbb{Z}$) or contains a free subgroup of rank $2$, constructed by applying the ping-pong lemma to high powers of two independent loxodromic elements on the Gromov boundary $\partial G$.

**Theorem (Gromov's Tits alternative for hyperbolic groups).** Let $G$ be a word-hyperbolic group and let $H \le G$ be any subgroup (not assumed finitely generated). Then exactly one of the following holds:

1. $H$ is **elementary**, meaning $H$ is either finite or virtually infinite cyclic ($\mathbb{Z}$); or
2. $H$ contains two independent infinite-order elements $g, h \in H$ (whose fixed-point sets $\{g^+, g^-\}$ and $\{h^+, h^-\}$ in $\partial G$ are disjoint), and there exists $m \ge 1$ such that the subgroup $\langle g^m, h^m \rangle \le H$ is free of rank $2$.

In particular, every solvable (and every amenable) subgroup of a word-hyperbolic group is elementary, and no word-hyperbolic group contains a subgroup isomorphic to $\mathbb{Z}^2$.

## Expansion

Decompose the proof (Ghys–de la Harpe, Chapter 8, Théorème 37) into four self-contained steps:

1. **Finiteness of torsion subgroups**: every torsion subgroup (not assumed finitely generated) of a word-hyperbolic group is finite (so every infinite subgroup $H \le G$ contains an element $g$ of infinite order; Ghys–de la Harpe, Ch. 8, Proposition 36).
2. **Virtual cyclicity of the elementary subgroup $E(g)$**: for an infinite-order element $g \in G$, the setwise stabilizer $E(g) = \operatorname{Stab}_G(\{g^+, g^-\})$ contains $\langle g \rangle$ as a finite-index subgroup (hence is virtually $\mathbb{Z}$), and any subgroup $H$ whose elements all preserve $\{g^+, g^-\}$ is contained in $E(g)$.
3. **Production of independent loxodromic elements**: if $H$ contains an infinite-order element $g$ and an element $k \in H$ not preserving $\{g^+, g^-\}$, then conjugating $g$ by $k$ (and taking a suitable product of powers if they share one endpoint) yields two loxodromic elements $g, h \in H$ with $\{g^+, g^-\} \cap \{h^+, h^-\} = \emptyset$.
4. **Ping-pong on $\partial G$**: choosing four pairwise disjoint compact neighborhoods of $g^+, g^-, h^+, h^-$ in $\partial G$ and applying north–south dynamics to sufficiently large powers $g^m, h^m$ produces $\langle g^m, h^m \rangle \cong F_2$ via the ping-pong lemma.

## Depends on

- [North–south dynamics and uniform convergence action on the Gromov boundary](gromov-boundary-north-south-dynamics-and-convergence-action.md)
- [Word-hyperbolic groups](../is-hyperbolic.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [North–south dynamics and uniform convergence action on the Gromov boundary](gromov-boundary-north-south-dynamics-and-convergence-action.md)
- [Ping-pong lemma for free groups](../../ping-pong-and-free-subgroups/ping-pong-lemma-for-free-groups.md)
- [Centralizers of infinite-order elements in word-hyperbolic groups are virtually cyclic](../centralizers-in-hyperbolic-groups.md)
- [Every infinite word-hyperbolic group has an element of infinite order](../infinite-hyperbolic-groups-have-elements-of-infinite-order.md)

## Sources

- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 8.2.F.
- Étienne Ghys and Pierre de la Harpe (eds.), *Sur les groupes hyperboliques d'après Mikhael Gromov*, Progress in Mathematics 83, Birkhäuser, 1990, [DOI 10.1007/978-1-4684-9167-8](https://doi.org/10.1007/978-1-4684-9167-8), Chapter 8, Proposition 36 and Théorème 37.
