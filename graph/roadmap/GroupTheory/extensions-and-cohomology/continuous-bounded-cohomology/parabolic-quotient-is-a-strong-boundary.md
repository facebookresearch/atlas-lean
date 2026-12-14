# Furstenberg boundary G/P of a semisimple Lie group is a G-boundary

For any connected semisimple Lie group $G$ and minimal parabolic subgroup $P < G$, the Furstenberg boundary $G/P$ with its Lebesgue measure class is a Bader-Furman $G$-boundary, and remains a $\Gamma$-boundary for every lattice $\Gamma < G$.

**Theorem (Burger–Monod, 2002; Bader–Furman, 2014).** Let $G$ be a connected semisimple real Lie group and let $P < G$ be a minimal parabolic subgroup. Equipped with its unique $G$-invariant Lebesgue measure class, the flag manifold $B = G/P$ is a Bader–Furman $G$-boundary (both Zimmer-amenable and with relatively isometrically ergodic projection $G/P \times G/P \to G/P$), and remains a $\Gamma$-boundary for every lattice $\Gamma < G$.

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

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the ICM 2014 Seoul, Vol. III, 71–96, [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1), Section 2, Theorem 2.5 and Lemma 2.6.
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
