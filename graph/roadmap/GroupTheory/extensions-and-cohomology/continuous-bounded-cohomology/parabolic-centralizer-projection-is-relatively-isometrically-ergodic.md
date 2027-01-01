# Relative isometric ergodicity of the parabolic centralizer projection

Let $G$ be a [connected](../../../Topology/general-topology/connectedness/connected-space.md) semisimple [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md), let $P$ be a minimal parabolic [subgroup](../../group-basics/subgroup.md) of $G$, and let $A$ be a maximal split torus in $P$. Write $A'=Z_G(A)$ for the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of $A$ in $G$. Equip $G/A'$ and $G/P$ with their Lebesgue measure classes and left translation actions. The $G$-equivariant map

$$
\pi:G/A'\longrightarrow G/P,\qquad \pi(gA')=gP\quad(g\in G)
$$

is [relatively isometrically ergodic](double-ergodicity-and-strong-boundaries.md).

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Lie algebra structure on the tangent space at the identity](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/lie-algebra-structure-at-the-identity.md)
- [Lie algebra with trivial radical](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/semisimple-lie-algebra.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Equality criterion for left cosets of a subgroup](../../group-basics/left-coset-equality-criterion.md)
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Stabilizers of points in one orbit are conjugate](../../permutation-groups/group-actions/stabilizers-in-one-orbit-are-conjugate.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Isometric ergodicity of a minimal parabolic quotient](minimal-parabolic-centralizer-quotient-is-isometrically-ergodic.md)

## Expansion

- Real split tori in a closed subgroup of $\mathrm{SL}(n,\mathbb R)$ (closed connected subgroups conjugate into the diagonal group over $\mathbb R$) and maximality by inclusion (Witte Morris, 2015, Definition 8.1.1, p. 179).
- Minimal parabolic subgroups in the linear case: the boundedness condition on $(a^{-n}ga^n)_{n\geq 0}$ for $a\in A$ with $C_G(a)=C_G(A)$ (Witte Morris, 2015, Definition 8.4.1, p. 186).
- Real split tori, maximal split tori and minimal parabolic subgroups of nonlinear connected semisimple Lie groups (used without proof in Bader and Furman, 2014, Section 2, p. 4).
- The inclusion $A'\le P$ and closedness of $A'$ and $P$ in $G$.
- The Lebesgue measure classes on $G/A'$, $G/P$ and $P/A'$ and the conditional measure classes on the fibers of $\pi$.
- Everywhere equivariant Borel representatives of measurable $G$-maps from $G/A'$ and $G/P$ to standard Borel $G$-spaces.
- The isomorphism of the $P$-action on $P/A'$ with the $\mathrm{Stab}_G(gP)$-action on $\pi^{-1}(\{gP\})$ as actions on Lebesgue spaces (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).
- The stabilizer criterion for $\pi$: isometric ergodicity of the $\mathrm{Stab}_G(gP)$-action on the fiber for almost every $gP$ implies relative isometric ergodicity of $\pi$ (stated without proof in Bader and Furman, 2014, Section 2, proof of Theorem 2.5).

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the International Congress of Mathematicians, Seoul 2014, Vol. III, 71–96, Section 2, Definition 2.1 and the paragraph following the proof of Lemma 2.6 in the proof of Theorem 2.5; open version [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1).
- D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015; open copy [arXiv:math/0106063v6](https://arxiv.org/abs/math/0106063v6), Definition 8.1.1, p. 179; Definition 8.4.1, p. 186.
