# All-genus Gromov–Witten invariants via virtual fundamental cycles

For an arbitrary closed symplectic manifold without semipositivity assumptions, every compactified moduli space of genus-$g$ stable maps carries a rational virtual fundamental class defining all-genus Gromov–Witten invariants that obey the Kontsevich–Manin axioms.

Let $(M, \omega)$ be an arbitrary closed $2n$-dimensional symplectic manifold ($n \ge 1$). For every genus $g \ge 0$, marked-point count $m \ge 0$ with $2g - 2 + m > 0$ (or $A \neq 0$), and homology class $A \in H_2(M; \mathbb Z)$, the compactified moduli space $\overline{\mathcal M}_{g, m}(M, A; J)$ admits a rational **virtual fundamental class**

$$
\bigl[\overline{\mathcal M}_{g, m}(M, A; J)\bigr]^{\mathrm{vir}} \in \check H_d\bigl(\overline{\mathcal M}_{g, m}(M, A; J); \mathbb Q\bigr),
$$

of virtual real dimension $d = 2n(1 - g) + 2\langle c_1(M, \omega), A \rangle + 6g - 6 + 2m$, constructed via Kuranishi structures, polyfolds, or implicit atlases to handle multiply covered curves with nontrivial automorphisms and obstructed cokernels.

Pushing forward along the evaluation and stabilization morphism $\operatorname{ev} \times \operatorname{st}$ into $M^m \times \overline{\mathcal M}_{g, m}$ produces multilinear symplectic deformation invariants

$$
\operatorname{GW}_{g, m, A}^M : H^*(M; \mathbb Q)^{\otimes m} \otimes H_*(\overline{\mathcal M}_{g, m}; \mathbb Q) \to \mathbb Q
$$

satisfying the **Kontsevich–Manin axioms**: effectiveness (vanishing unless $\langle [\omega], A \rangle \ge 0$), grading, $S_m$-symmetry, fundamental class, divisor, mapping-to-point, splitting, and genus-reduction axioms.

## Depends on

- [Kontsevich stable maps and Gromov convergence](kontsevich-stable-maps-and-gromov-topology.md)
- [Gromov compactness theorem](compactness-of-stable-holomorphic-maps.md)
- [Genus-zero Gromov–Witten invariants and quantum cohomology](genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)

## Proof depends on

- [Gromov compactness theorem](compactness-of-stable-holomorphic-maps.md)
- [Genus-zero Gromov–Witten invariants and quantum cohomology](genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)

## Expansion

This frontier umbrella theorem decomposes into major analytic and topological packages:

- **Local Kuranishi / implicit-atlas charts:** constructing finite-dimensional obstruction bundles and $\operatorname{Aut}(u)$-equivariant thickening maps around every stable map $u \in \overline{\mathcal M}_{g, m}(M, A; J)$ (Fukaya–Ono 1999; Pardon 2016);
- **Coordinate changes and compatible multisections:** building a coherent Kuranishi / polyfold atlas covering the compact moduli space and perturbing to transverse rational multisections (or computing virtual fundamental classes in Čech homology via Pardon's implicit atlas framework);
- **Cobordism invariance:** proving independence of the choice of $J$, perturbation, and symplectic deformation class;
- **Verification of the Kontsevich–Manin axioms:** establishing the divisor, splitting, and genus-reduction identities via fibered products of Kuranishi / implicit-atlas charts over boundary strata of $\overline{\mathcal M}_{g, m}$.

## Sources

- K. Fukaya and K. Ono, *Arnold conjecture and Gromov–Witten invariant*, Topology 38 (1999), 933–1048, §17, [doi:10.1016/S0040-9383(98)00042-1](https://doi.org/10.1016/S0040-9383(98)00042-1).
- J. Li and G. Tian, *Virtual moduli cycles and Gromov–Witten invariants of general symplectic manifolds*, in *Topics in Symplectic $4$-Manifolds*, First Int. Press Lect. Ser. I, Int. Press, 1998, 47–83.
- J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, [doi:10.2140/gt.2016.20.779](https://doi.org/10.2140/gt.2016.20.779).
- M. Kontsevich and Y. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative geometry*, Comm. Math. Phys. 164 (1994), 525–562, [doi:10.1007/BF02101490](https://doi.org/10.1007/BF02101490).
