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

- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Isometric ergodicity of a minimal parabolic quotient](minimal-parabolic-centralizer-quotient-is-isometrically-ergodic.md)

## Expansion

- Define an *$\mathbb R$-split torus* of $G$, for $G$ a closed subgroup of $\mathrm{SL}(n,\mathbb R)$, as a closed connected subgroup $T$ with $gTg^{-1}$ diagonal for some $g\in\mathrm{GL}(n,\mathbb R)$, and a *maximal split torus* as an $\mathbb R$-split torus contained in no larger one (Witte Morris, 2015, Definition 8.1.1, p. 179).
- Define $\mathbb R$-split tori, maximal split tori and minimal parabolic subgroups for a connected semisimple Lie group that is not linear (used without proof in Bader and Furman, 2014, Section 2, p. 4).
- Define the *minimal parabolic subgroup* attached to a maximal split torus $A$ of $G$ and an element $a\in A$ with $C_G(a)=C_G(A)$ as $P=\{g\in G:\limsup_{n\to\infty}\|a^{-n}ga^{n}\|<\infty\}$ (Witte Morris, 2015, Definition 8.4.1, p. 186).
- Prove that $\pi$ is relatively isometrically ergodic when, for almost every $gP \in G/P$, the [stabilizer](../../permutation-groups/group-actions/stabilizer-group-action.md) $\mathrm{Stab}_G(gP)$ acts isometrically ergodically on the fiber $\pi^{-1}(\{gP\})$ (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).
- Prove that the action of $\mathrm{Stab}_G(gP)$ on $\pi^{-1}(\{gP\})$ is isomorphic to the action of $P$ on $P/A'$ (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the International Congress of Mathematicians, Seoul 2014, Vol. III, 71–96, Section 2, Definition 2.1 and the paragraph following the proof of Lemma 2.6 in the proof of Theorem 2.5; open version [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1).
- D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015; open copy [arXiv:math/0106063v6](https://arxiv.org/abs/math/0106063v6), Definition 8.1.1, p. 179; Definition 8.4.1, p. 186.
