# Relabeling the Taylor splitting

**Lemma (Gasharov–Peeva–Welker, proof of Theorem 3.3, p. 526).** Let $I\subset S$ and $I'\subset S'$ be proper monomial ideals in finely graded polynomial rings over a common field. Suppose $\varphi:L_I\to L_{I'}$ is a map of their lcm-lattices that preserves finite joins, including the empty join, and is a bijection on the atoms. Write $T_\bullet(I)$ and $T_\bullet(I')$ for the Taylor resolutions of the two quotients, with only the free terms included.

Assume a splitting $T_\bullet(I)\cong F_\bullet\oplus P_\bullet$ as multigraded complexes of free $S$-modules, with chosen homogeneous bases in $F_\bullet$ and $P_\bullet$ whose degrees lie in $L_I$. Here $F_\bullet$ is a minimal multigraded free resolution of $S/I$, and $P_\bullet$ is a direct sum of exact two-term complexes with one rank-one free term in each of two consecutive homological degrees. In each such summand, the two homogeneous basis generators have the same monomial degree $m\in L_I$.

Then there is an isomorphism of multigraded complexes of free $S'$-modules

$$
T_\bullet(I')\cong\varphi(F_\bullet)\oplus\varphi(P_\bullet),
$$

and $\varphi(P_\bullet)$ is a direct sum of exact two-term complexes of rank-one free $S'$-modules. To see this, relabel the splitting isomorphism in the Taylor subset basis and in the direct-sum bases. Compatibility with composition preserves both the chain-map identities and the inverse. The block-diagonal differential on the direct sum stays block diagonal, and the relabeled Taylor complex is identified with $T_\bullet(I')$ in its subset basis. In each exact two-term summand, the differential between the two generators of degree $m$ is a nonzero scalar. Both generators acquire degree $\varphi(m)$ and the scalar stays unchanged, so the differential remains an isomorphism.

## Depends on

- [Multigraded free resolution](../multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md), for the complexes of multigraded free modules.
- [Minimal Resolution](../../../not-yet-classified/minimal-graded-resolution/minimal-resolution.md), for the minimal summand.
- [Relabeling a degree-zero map along an lcm-lattice map](relabeling-a-degree-zero-map.md), for the termwise relabeling and the differential on each summand.

## Proof depends on

- [Relabeling respects composition and homogeneous changes of basis](relabeling-respects-composition.md), for transporting the homogeneous splitting isomorphism and its inverse.
- [Relabeling the Taylor resolution](relabeling-the-taylor-resolution.md), for identifying the relabeled Taylor complex in its subset basis with the target Taylor resolution.
- The source-side splitting is a hypothesis here; Gasharov–Peeva–Welker invoke Eisenbud, Theorem 20.2, to obtain it in the proof of Theorem 3.3 (p. 526).

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, Construction 3.2, pp. 525–526, and proof of Theorem 3.3, p. 526 (the direct-sum decomposition and exactness of the relabeled two-term summands).
