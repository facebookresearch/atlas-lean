# Furstenberg boundary G/P of a semisimple Lie group is a G-boundary

**Theorem (Bader–Furman, Theorem 2.5).** Let $G$ be a connected semisimple Lie group and let $P$ be a minimal parabolic subgroup of $G$. Equip $B=G/P$ with the Lebesgue measure class. Then $B$ is a Bader–Furman $G$-boundary and is a $\Gamma$-boundary for every [lattice](../../../Geometry/geometric-group-theory/lattices-and-rigidity/lie-group-lattices-and-rigidity/lattices-in-locally-compact-and-lie-groups.md) $\Gamma$ in $G$, acting by restriction of the $G$-action.

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/lie-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Lattices in locally compact and Lie groups](../../../Geometry/geometric-group-theory/lattices-and-rigidity/lie-group-lattices-and-rigidity/lattices-in-locally-compact-and-lie-groups.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)

## Proof depends on

- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)
- [Relative isometric ergodicity of the parabolic centralizer projection](parabolic-centralizer-projection-is-relatively-isometrically-ergodic.md)
- [Relative isometric ergodicity restricts to lattices](relative-isometric-ergodicity-restricts-to-lattices.md)
- Amenability and the measurable identification of the product, used in Bader–Furman, Section 2, proof of Theorem 2.5; source prerequisites listed in Expansion.
- The final lattice-inheritance step in Bader–Furman, Section 2, proof of Theorem 2.5.

## Expansion

Obtain stated source results for these prerequisites used in the proofs of Theorem 2.5 and Lemma 2.6:

1. Amenability of the minimal parabolic subgroup $P$, and the implication from this amenability to Zimmer-amenability of the transitive action on $G/P$, and of its restriction to a lattice $\Gamma$. The proof of Theorem 2.5 invokes these facts and refers to Zimmer.
2. The Bruhat-cell fact identifying $G/P\times G/P$, as a measurable $G$-space, with $G/A'$, where $A$ is a maximal split torus in $P$ and $A'=Z_G(A)$ is its [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) in $G$. The proof of Theorem 2.5 uses the assertion about typical pairs.
3. Generation of $P$ by $A'$ and elements $u\in P$ for which there exists a sequence $(a_n)_{n\geq 1}$ in $A'$ with $a_n^{-1}ua_n\to e$, where $e$ is the identity of $G$ and convergence is in $G$. The proof of Lemma 2.6 uses this generation assertion.
4. The definitions of a minimal parabolic subgroup and of a maximal split torus of a connected semisimple Lie group, and the inclusion $A'\subseteq P$, which the proof uses without stating it.
5. The criterion and the identification the proof uses: "The relative isometric ergodicity for the transitive $G$-actions $\pi:G/A'\to G/P$ follows formally from the isometric ergodicity of a.e. stabilizer ${\rm Stab}_G(gP)$ on its fiber $\pi^{-1}(\{gP\})$" (Section 2, proof of Theorem 2.5), together with the source's next clause that these fiber actions are isomorphic to the action of $P$ on $P/A'$.

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the International Congress of Mathematicians, Seoul 2014, Vol. III, 71–96, Section 2, Theorem 2.5 and its proof, and Lemma 2.6 and its proof; open version [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1).
