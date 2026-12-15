# Relative isometric ergodicity of the parabolic centralizer projection

Let $G$ be a [connected](../../../Topology/general-topology/connectedness/connected-space.md) semisimple [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md), let $P$ be a minimal parabolic [subgroup](../../group-basics/subgroup.md) of $G$, and let $A$ be a maximal split torus in $P$. Write $A'=Z_G(A)$ for the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of $A$ in $G$. Equip $G/A'$ and $G/P$ with their Lebesgue measure classes and left translation actions. The $G$-equivariant map

$$
\pi:G/A'\longrightarrow G/P,\qquad \pi(gA')=gP\quad(g\in G)
$$

is [relatively isometrically ergodic](double-ergodicity-and-strong-boundaries.md).

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Isometric ergodicity of a minimal parabolic quotient](minimal-parabolic-centralizer-quotient-is-isometrically-ergodic.md)

## Expansion

- Define minimal parabolic subgroups of a connected semisimple Lie group (used without definition in Bader–Furman, Section 2, proof of Theorem 2.5).
- Define maximal split tori of a minimal parabolic subgroup (used without definition in Bader–Furman, Section 2, proof of Theorem 2.5).
- Prove that $\pi$ is relatively isometrically ergodic when, for almost every $gP \in G/P$, the stabilizer $\mathrm{Stab}_G(gP)$ acts isometrically ergodically on the fiber $\pi^{-1}(\{gP\})$ (Bader–Furman, Section 2, proof of Theorem 2.5).
- Prove that the action of $\mathrm{Stab}_G(gP)$ on $\pi^{-1}(\{gP\})$ is isomorphic to the action of $P$ on $P/A'$ (Bader–Furman, Section 2, proof of Theorem 2.5).

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the International Congress of Mathematicians, Seoul 2014, Vol. III, 71–96, Section 2, Definition 2.1 and the paragraph following the proof of Lemma 2.6 in the proof of Theorem 2.5; open version [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1).
