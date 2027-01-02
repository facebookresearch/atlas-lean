# Quasi-isometric rigidity of Z^n and virtually nilpotent groups

For every integer $n \ge 1$, a finitely generated group $G$ is quasi-isometric to $\mathbb{Z}^n$ if and only if $G$ is virtually $\mathbb{Z}^n$; more generally, the class of finitely generated virtually nilpotent groups is quasi-isometrically rigid, and quasi-isometric torsion-free nilpotent groups have isomorphic associated graded Carnot Lie algebras.

**Theorem (Gromov; Bass–Guivarc'h; Pansu; Shalom).** Let $G$ be a finitely generated group.

1. (**Quasi-isometric rigidity of virtually nilpotent groups.**) If $G$ is quasi-isometric to a finitely generated virtually nilpotent group, then $G$ is virtually nilpotent.
2. (**Quasi-isometric rigidity of $\mathbb{Z}^n$.**) For every integer $n \ge 1$, $G$ is quasi-isometric to $\mathbb{Z}^n$ (equivalently to Euclidean space $\mathbb{R}^n$) if and only if $G$ contains a finite-index subgroup isomorphic to $\mathbb{Z}^n$.
3. (**Pansu's Carnot-Lie-algebra invariant.**) If two finitely generated torsion-free nilpotent groups $\Gamma_1$ and $\Gamma_2$ are quasi-isometric, then the associated graded Lie algebras of their Malcev completions (equipped with their Carnot–Carathéodory structures) are isomorphic as graded real Lie algebras.

## Expansion

Separate the proof into modular prerequisites:

1. **Virtually nilpotent rigidity**: direct consequence of Gromov's polynomial growth theorem (1981) and quasi-isometry invariance of polynomial growth.
2. **Reduction of $G \simeq_{\mathrm{QI}} \mathbb{Z}^n$ to abelianity**: from Gromov's theorem $G$ has a finite-index torsion-free nilpotent subgroup $N$; show via Pansu's asymptotic cone (an abelian Carnot group is $\mathbb{R}^n$, forcing the graded Lie algebra of $N$ to be abelian) or via Shalom's cohomological rigidity (Shalom 2004, comparing Betti numbers / Hirsch length against the Bass–Guivarc'h growth degree) that $N \cong \mathbb{Z}^n$.
3. **Asymptotic cones and Pansu differentiability**: identifying the asymptotic cone of a nilpotent group as a graded Carnot group (Pansu 1983) and Pansu's Rademacher-type differentiability theorem (1989) showing that bi-Lipschitz maps between Carnot groups have graded Lie group isomorphisms as Pansu derivatives.

## Depends on

- [Quasi-isometric rigidity of groups and group classes](quasi-isometric-rigidity-definition.md)
- [The group Z^n is quasi-isometric to Euclidean space R^n](../../actions-and-coarse-geometry/quasi-isometric-groups/free-abelian-groups-are-quasi-isometric-to-euclidean-space.md)
- [Gromov's polynomial growth theorem](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/virtually-nilpotent-of-has-polynomial-gr.md)
- [Bass–Guivarc’h formula for the growth of nilpotent groups](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/growth-of-nilpotent-groups.md)

## Proof depends on

- [Gromov's polynomial growth theorem](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/virtually-nilpotent-of-has-polynomial-gr.md)
- [Bass–Guivarc’h formula for the growth of nilpotent groups](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/growth-of-nilpotent-groups.md)
- [Polynomial growth is a quasi-isometry invariant](../../growth-types-and-exponential-growth/generators-and-growth-functions/of-quasi-isometric-embedding.md)
- [A finite-index subgroup is quasi-isometric to the ambient group](../../actions-and-coarse-geometry/quasi-isometric-groups/finite-index-subgroups-are-quasi-isometric-to-the-group.md)

## Sources

- Mikhael Gromov, *Groups of polynomial growth and expanding maps*, Publications Mathématiques de l'IHÉS 53 (1981), 53–73, [DOI 10.1007/BF02698687](https://doi.org/10.1007/BF02698687).
- Pierre Pansu, *Croissance des boules et des géodésiques fermées dans les nilvariétés*, Ergodic Theory and Dynamical Systems 3 (1983), 415–445, [DOI 10.1017/S0143385700002054](https://doi.org/10.1017/S0143385700002054).
- Pierre Pansu, *Métriques de Carnot-Carathéodory et quasiisométries des espaces symétriques de rang un*, Annals of Mathematics 129 (1989), 1–60, [DOI 10.2307/1971484](https://doi.org/10.2307/1971484).
- Yehuda Shalom, *Harmonic analysis, cohomology, and the large-scale geometry of amenable groups*, Acta Mathematica 192 (2004), 119–185, [DOI 10.1007/BF02392739](https://doi.org/10.1007/BF02392739).
- Cornelia Druţu and Michael Kapovich, *Geometric Group Theory*, AMS Colloquium Publications 63, American Mathematical Society, 2018, [publisher catalog](https://bookstore.ams.org/coll-63), Chapters 16 and 25.
