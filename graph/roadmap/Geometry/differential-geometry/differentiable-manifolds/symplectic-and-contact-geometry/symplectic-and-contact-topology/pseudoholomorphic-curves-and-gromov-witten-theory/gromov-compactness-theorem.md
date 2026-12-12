# Gromov compactness theorem

On a closed symplectic manifold, every sequence of $J_k$-holomorphic stable maps of fixed genus, marked-point count, and uniformly bounded symplectic energy has a subsequence that Gromov-converges to a Kontsevich stable $J$-holomorphic map.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$), let $J_k \to J$ be a sequence of smooth $\omega$-tame almost complex structures converging in $C^\infty$, and fix integers $g \ge 0$, $m \ge 0$, and an energy bound $E_0 < \infty$.

Let $(\Sigma_k, j_k, \mathbf z_k, \nu_k, u_k)$ be a sequence of stable $J_k$-holomorphic maps of arithmetic genus $g$ with $m$ marked points satisfying

$$
E(u_k) \le E_0 \qquad \text{for all } k \ge 1.
$$

Then there exists a subsequence that Gromov-converges to a Kontsevich stable $J$-holomorphic map $(\Sigma, j, \mathbf z, \nu, u)$ of arithmetic genus $g$ with $m$ marked points and total energy $\lim_{k\to\infty} E(u_k) = E(u) \le E_0$. Consequently, the moduli space $\overline{\mathcal M}_{g, m}(M, A; J)$ of equivalence classes of stable $J$-holomorphic maps representing a fixed homology class $A \in H_2(M; \mathbb Z)$ is compact and Hausdorff in the Gromov topology.

## Depends on

- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md)
- [Removal of singularities for $J$-holomorphic curves](removal-of-singularities-for-j-holomorphic-curves.md)
- [Energy quantization and bubbling-off of $J$-holomorphic spheres](bubbling-and-energy-quantization-for-j-holomorphic-curves.md)
- [Kontsevich stable maps and Gromov convergence](kontsevich-stable-maps-and-gromov-topology.md)

## Proof depends on

- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md)
- [Removal of singularities for $J$-holomorphic curves](removal-of-singularities-for-j-holomorphic-curves.md)
- [Energy quantization and bubbling-off of $J$-holomorphic spheres](bubbling-and-energy-quantization-for-j-holomorphic-curves.md)
- [Kontsevich stable maps and Gromov convergence](kontsevich-stable-maps-and-gromov-topology.md)

## Expansion

A complete expansion breaks Gromov compactness into:

- **Elliptic bootstrapping ($C^\infty_{\mathrm{loc}}$ convergence):** uniform $W^{1,p}$ and $C^k$ Schauder / Calderón–Zygmund interior estimates for $\bar\partial_{J_k} u_k = 0$ on domains where $|du_k|$ stays uniformly bounded (McDuff–Salamon, Appendix B.4);
- **Deligne–Mumford compactness of domains:** stabilization of $(g, m)$ marked curves and thick–thin decomposition of hyperbolic surfaces via the collar lemma;
- **Bubble-tree induction and finite termination:** iterative rescaling at gradient blow-up points and colliding marked points, terminating in at most $\lfloor E_0 / \hbar \rfloor$ steps by energy quantization;
- **Annulus / neck analysis (no energy loss and connectedness):** exponential decay of energy on long thin cylinders of small energy, showing that the image diameter of each neck shrinks to zero so adjacent bubble components meet continuously without losing energy;
- **Hausdorffness of the Gromov topology:** uniqueness of stable-map limits up to domain isomorphism (McDuff–Salamon, §5.6).

## Sources

- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.5 (Gromov compactness theorem).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Chapter 5, Theorem 5.3.1 and §5.6 (Gromov compactness for genus-$0$ stable maps and Hausdorffness).
- D. Hummel, *Gromov's Compactness Theorem for Pseudo-holomorphic Curves*, Progr. Math. 151, Birkhäuser, 1997, [doi:10.1007/978-3-0348-8952-0](https://doi.org/10.1007/978-3-0348-8952-0).
