# Quasi-isometric rigidity of finitely generated free groups

A finitely generated group $G$ is quasi-isometric to a finitely generated non-abelian free group $F_r$ ($r \ge 2$) if and only if $G$ is virtually finitely generated non-abelian free; in particular, all $F_r$ ($r \ge 2$) lie in a single quasi-isometry class, which consists of the finitely generated virtually non-abelian free groups and is quasi-isometrically rigid.

**Theorem (Stallings; Dunwoody; Mosher–Sageev–Whyte).**

1. For every integer $r \ge 2$, $F_r$ embeds as a subgroup of index $r - 1$ in $F_2$; consequently all finitely generated non-abelian free groups $F_r$ ($r \ge 2$) are commensurable and pairwise quasi-isometric.
2. A finitely generated group $G$ is quasi-isometric to $F_2$ if and only if $G$ contains a finite-index subgroup isomorphic to $F_r$ for some finite $r \ge 2$ (equivalently, $G$ is virtually free with $e(G) = \infty$).

In particular, $F_2$ is quasi-isometrically rigid, and the class of finitely generated virtually free groups partitions into three quasi-isometry classes according to $e(G) \in \{0, 2, \infty\}$: finite groups, virtually $\mathbb{Z}$ groups, and virtually non-abelian free groups.

## Expansion

Separate this theorem into modular prerequisites:

1. **Commensurability of $F_r$ ($r \ge 2$)**: constructing an index-$(r - 1)$ subgroup of $F_2$ isomorphic to $F_r$ via an $(r - 1)$-sheeted covering of the rose $R_2$ (or Schreier's index formula), showing $F_r \simeq_{\mathrm{QI}} F_2$.
2. **Quasi-isometry invariance of finite presentability**: proving that any finitely generated group quasi-isometric to a finitely presented group (such as $F_2$) is finitely presented (Bridson–Haefliger, Ch. I.8), hence accessible by Dunwoody's theorem (1985).
3. **Elimination of one-ended vertex groups**: showing via quasi-actions on trees (Mosher–Sageev–Whyte, 2003) that any finitely generated group quasi-isometric to a tree acts properly and cocompactly on a bounded-valence tree and is therefore virtually free; $e(G) = e(F_2) = \infty$ rules out finite and virtually cyclic groups.

## Depends on

- [Quasi-isometric rigidity of groups and group classes](quasi-isometric-rigidity-definition.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Characterization of finitely generated virtually free groups via tree actions](../cayley-graphs-and-ends/virtually-free-groups-and-tree-actions.md)
- [A finite-index subgroup is quasi-isometric to the ambient group](../../actions-and-coarse-geometry/quasi-isometric-groups/finite-index-subgroups-are-quasi-isometric-to-the-group.md)
- [Quasi-isometry invariance of the space of ends](../cayley-graphs-and-ends/quasi-isometry-invariance-of-ends.md)

## Sources

- Lee Mosher, Michah Sageev, and Kevin Whyte, *Quasi-actions on trees I. Bounded valence*, Annals of Mathematics 158 (2003), 115–164, [DOI 10.4007/annals.2003.158.115](https://doi.org/10.4007/annals.2003.158.115).
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 5 and Chapter 8 (Section 8.2).
- Cornelia Druţu and Michael Kapovich, *Geometric Group Theory*, AMS Colloquium Publications 63, American Mathematical Society, 2018, [publisher catalog](https://bookstore.ams.org/coll-63), Chapter 20.
- M. J. Dunwoody, *The accessibility of finitely presented groups*, Inventiones Mathematicae 81 (1985), 449–457, [DOI 10.1007/BF01388581](https://doi.org/10.1007/BF01388581).
