# Furstenberg boundary G/P of a semisimple Lie group is a G-boundary

For any connected semisimple Lie group $G$ and minimal parabolic subgroup $P < G$, the Furstenberg boundary $G/P$ with its Lebesgue measure class is a Bader-Furman $G$-boundary, and remains a $\Gamma$-boundary for every lattice $\Gamma < G$.

**Theorem (Burger–Monod, 2002; Bader–Furman, 2014).** Let $G$ be a connected semisimple real Lie group and let $P < G$ be a minimal parabolic subgroup. Equipped with its unique $G$-invariant Lebesgue measure class, the flag manifold $B = G/P$ is a Bader–Furman $G$-boundary (both Zimmer-amenable and with relatively isometrically ergodic projection $G/P \times G/P \to G/P$), and remains a $\Gamma$-boundary for every lattice $\Gamma < G$.

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Lie algebra with trivial radical](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/semisimple-lie-algebra.md)
- [Minimal parabolic subgroup attached to a maximal real split torus](../parabolic-boundaries/minimal-parabolic-subgroup.md) (linear case)
- [Lattices in locally compact and Lie groups](../../../Geometry/geometric-group-theory/lattices-and-rigidity/lie-group-lattices-and-rigidity/lattices-in-locally-compact-and-lie-groups.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)

## Proof depends on

- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Relative isometric ergodicity of the parabolic centralizer projection](parabolic-centralizer-projection-is-relatively-isometrically-ergodic.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Maximal real split torus in a matrix group](../parabolic-boundaries/maximal-real-split-torus.md) (linear case)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Solvable group](../../soluble-finite-groups/solvable-group.md)
- [Virtually solvable groups admit left-invariant means](../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/virtually-solvable-groups-admit-invariant-means.md) (for the solvable factor as an abstract group)

## Expansion

- An [$\mathbb R$-split torus](../parabolic-boundaries/real-split-torus.md) of $G$, for $G$ a closed subgroup of $\mathrm{SL}(n,\mathbb R)$, is a closed connected subgroup $T$ with $gTg^{-1}$ diagonal for some $g\in\mathrm{GL}(n,\mathbb R)$, and a [maximal split torus](../parabolic-boundaries/maximal-real-split-torus.md) is an $\mathbb R$-split torus contained in no larger one (Witte Morris, 2015, Definition 8.1.1, p. 179).
- Define $\mathbb R$-split tori, maximal split tori and minimal parabolic subgroups for a connected semisimple Lie group that is not linear (used without proof in Bader and Furman, 2014, Section 2, p. 4).
- In the linear case, the [minimal parabolic subgroup](../parabolic-boundaries/minimal-parabolic-subgroup.md) attached to a maximal split torus $A$ of $G$ and an element $a\in A$ with $C_G(a)=C_G(A)$ is $P=\{g\in G:\limsup_{n\to\infty}\|a^{-n}ga^{n}\|<\infty\}$ (Witte Morris, 2015, Definition 8.4.1, p. 186).
- Prove that $P$ is compact-by-solvable (not covered in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).
- Prove that $P$ is amenable (used without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5). The [extension criterion for invariant means](../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/invariant-means-and-extensions.md) concerns [abstract groups](../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md); the amenability needed here is that of a locally compact group.
- Prove that the actions of $G$ and of every lattice $\Gamma < G$ on $G/P$ are Zimmer-amenable (used without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5, citing Zimmer, *Amenable ergodic group actions and an application to Poisson boundaries of random walks*, J. Funct. Anal. 27 (1978), 350–372).
- Prove that $G/P \times G/P$ is isomorphic, as a measurable $G$-space, to $G/A'$, where $A$ is a maximal split torus in $P$ and $A' = Z_G(A)$ is its [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) in $G$ (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).
- Prove that the open dense $G$-orbit in $G/P \times G/P$ is conull (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5, p. 4).
- Prove that if $\Gamma$ is a lattice in a locally compact second countable group $G$, then a relatively isometrically ergodic $G$-map between Lebesgue $G$-spaces stays relatively isometrically ergodic as a $\Gamma$-map (stated without proof in Bader and Furman, 2014, Section 2, Proposition 2.2(iv)).

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the ICM 2014 Seoul, Vol. III, 71–96, [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1), Section 2, Theorem 2.5 and Lemma 2.6.
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015; open copy [arXiv:math/0106063v6](https://arxiv.org/abs/math/0106063v6), Definition 8.1.1, p. 179; Definition 8.4.1, p. 186.
