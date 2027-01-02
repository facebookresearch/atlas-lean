# Gromov compactness theorem

On a closed symplectic manifold, every sequence of $J_k$-holomorphic stable maps of fixed genus, marked-point count, and uniformly bounded symplectic energy has a subsequence that Gromov-converges to a Kontsevich stable $J$-holomorphic map.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$), let $J_k \to J$ be a sequence of smooth $\omega$-tame almost complex structures converging in $C^\infty$, and fix integers $g \ge 0$, $m \ge 0$, and an energy bound $E_0 < \infty$.

Let $(\Sigma_k, j_k, \mathbf z_k, \nu_k, u_k)$ be a sequence of stable $J_k$-holomorphic maps of arithmetic genus $g$ with $m$ marked points satisfying

$$
E(u_k) \le E_0 \qquad \text{for all } k \ge 1.
$$

Then there exists a subsequence that Gromov-converges to a Kontsevich stable $J$-holomorphic map $(\Sigma, j, \mathbf z, \nu, u)$ of arithmetic genus $g$ with $m$ marked points and total energy $\lim_{k\to\infty} E(u_k) = E(u) \le E_0$. Consequently, the moduli space $\overline{\mathcal M}_{g, m}(M, A; J)$ of equivalence classes of stable $J$-holomorphic maps representing a fixed homology class $A \in H_2(M; \mathbb Z)$ is compact and Hausdorff in the Gromov topology.

Here the limit $J$ is also assumed $\omega$-tame. Energy is the sum of the symplectic areas of the components. In the conclusion the index $k$ runs along the extracted subsequence.

## Depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Kontsevich stable maps and Gromov convergence](kontsevich-stable-maps-and-gromov-topology.md)
- [Energy and diameter decay on $J$-holomorphic cylinders](energy-and-diameter-decay-on-holomorphic-cylinders.md), for the fixed-structure neck estimates in the expansion

## Proof depends on

- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md)
- [Removal of singularities for $J$-holomorphic curves](removal-of-singularities-for-j-holomorphic-curves.md)
- [Energy quantization and bubbling-off of $J$-holomorphic spheres](bubbling-and-energy-quantization-for-j-holomorphic-curves.md)
- [Kontsevich stable maps and Gromov convergence](kontsevich-stable-maps-and-gromov-topology.md)

## Expansion

- Establish interior elliptic estimates and smooth convergence on compact subsets away from gradient blow-up, uniformly along the converging almost complex structures.
- Stabilize the marked domains, using auxiliary marks where needed. Apply Deligne–Mumford compactness and describe the thin collars of the degenerating domains.
- Rescale at concentration points and separate colliding special points. With a uniform energy quantum $\hbar>0$, justify the bound $\lfloor E_0/\hbar\rfloor$ on nonconstant sphere bubbles. Control constant components separately using stability and the combinatorics of the marked dual graph.
- Establish uniform neck estimates for $J_k\to J$, including comparison of the metric energies with symplectic area. Apply the cylinder bounds in logarithmic coordinates on annuli, accounting for energy at both ends and matching the limiting values at each node.
- Prove uniqueness up to isomorphism and Hausdorffness in the Gromov topology. Justify preservation of the integral homology class and passage from subsequences to compactness of the fixed-class moduli space.

## Sources

- A. Zinger, [*Notes on J-Holomorphic Maps*](https://www.math.stonybrook.edu/~azinger/research/GrConv.pdf), Stony Brook course notes, 10 April 2020, §1.1, p. 3 (constant components), §4.4, Corollary 4.17, p. 35, and its application in §5.2, p. 41 (neck estimates for fixed $J$, not uniformity for varying $J_k$).
- M. Gromov, [*Pseudo holomorphic curves in symplectic manifolds*](https://doi.org/10.1007/BF01388806), *Invent. Math.* 82 (1985), pp. 307–347, §1.5 (not read; unverified).
- D. McDuff and D. Salamon, [*J-holomorphic Curves and Symplectic Topology*](https://doi.org/10.1090/coll/052), AMS Colloquium Publications 52, 2004 edition (not read; unverified).
- D. McDuff and D. Salamon, [*J-holomorphic Curves and Symplectic Topology*](https://books.google.com/books/about/J_holomorphic_Curves_and_Symplectic_Topo.html?id=a41JpjfIGocC), AMS Colloquium Publications 52, second edition, 2012, Appendix B.4, Theorem 5.3.1 and §5.6 (not read; unverified).
- C. Hummel, [*Gromov’s Compactness Theorem for Pseudo-holomorphic Curves*](https://doi.org/10.1007/978-3-0348-8952-0), Progress in Mathematics 151, Birkhäuser, 1997 (not read; unverified).
