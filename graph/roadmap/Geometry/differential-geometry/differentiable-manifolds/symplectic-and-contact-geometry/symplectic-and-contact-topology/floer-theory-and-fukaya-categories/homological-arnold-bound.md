# Arnold conjecture for nondegenerate Hamiltonian diffeomorphisms

Every nondegenerate Hamiltonian diffeomorphism of a closed symplectic manifold has at least as many fixed points as the sum of the rational Betti numbers of the manifold.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$), and let $\phi \in \operatorname{Ham}(M, \omega)$ be a Hamiltonian diffeomorphism whose fixed points are all **nondegenerate**, meaning $\det(I - d\phi_p) \neq 0$ for every $p \in \operatorname{Fix}(\phi)$. Then the number of fixed points satisfies the homological Arnold bound

$$
\#\operatorname{Fix}(\phi) \ge \sum_{k=0}^{2n} \dim_{\mathbb Q} H_k(M; \mathbb Q).
$$

When $(M, \omega)$ is semipositive (in particular monotone, symplectically aspherical, or of dimension $2n \le 6$), the same lower bound holds over every field $\mathbb F$, including $\mathbb F = \mathbb F_2$.

The Hamiltonian hypothesis is essential: nonidentity translations on the standard symplectic torus $(T^{2n}, \omega_0)$ are non-Hamiltonian symplectomorphisms with no fixed points. For degenerate Hamiltonian diffeomorphisms of the quadric threefold, see [A three-fixed-point Hamiltonian counterexample on a projective quadric](../quadric-threefold-arnold-counterexample.md).

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)
- [Singular homology functor](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Periodic Hamiltonian orbits and fixed points of the return map](periodic-orbits-and-fixed-points-of-the-return-map.md)
- [Independence of PSS images of Morse cycles](independence-of-pss-images-of-morse-cycles.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md) (the series convention only; use the area groups below, not the ring retaining Chern numbers).

## Expansion

- Realize the time-one map by a periodic Hamiltonian and match the period convention to its return map.
- For the direct rational argument, identify rational Morse homology with singular homology in each degree. Extend a basis of boundaries first to cycles and then to chains before extending scalars to the area field with exponents in $\omega(H_2(M;\mathbb Z))$. Count the independent images in the free space on contractible orbits, without a Floer differential.
- Separately construct $P$ and $S$ (PSS and SSP), the Morse chain automorphism $\iota$ and the homotopy $h$ with $\iota-SP=dh+hd$. Supply the polyfold data of Filippenko and Wehrheim, Assumptions 4.3, 5.5 and 6.3, and check coherence of the perturbations. The conditional independence statement supplies none of these maps or data.
- For the Floer homology argument use Usher's contractible component $c_0$ at a fixed nondegenerate Hamiltonian. Take $K=\mathbb Q$ in general or any field $K$ in the semipositive case. Use the field of series $\sum_{g\in\Gamma_{c_0}}a_g T^g$ over $K$ with finitely many nonzero terms below each real cutoff, where $\Gamma_{c_0}$ is the subgroup of areas of recappings in this component. Identify cappings of the same orbit by equality of area alone, not by the pair of area and Chern number.
- Choose one reference capping per contractible orbit. Compare the total dimension over this field with that of homology, using the singular homology comparison over the same field and then extension of scalars from $K$. Isolate the differential and comparison in this coefficient convention. No filtered continuation statement is needed for this count.

## Sources

- D. Auroux, [*Lagrangian Floer theory, from geometry to algebra and back again*](https://arxiv.org/pdf/2510.22476v1), survey, arXiv:2510.22476v1 (2025), §1, (1.1) and the paragraph following it, p. 1, and §1.1, p. 2, for the rational bound and the cohomological comparison.
- M. Usher, [*Hofer’s metrics and boundary depth*](https://arxiv.org/pdf/1107.4599v3), arXiv:1107.4599v3 (2012), before Theorem 1.4, p. 8, §4, Definition 4.1, p. 17, §5, pp. 21–22, and §5.1, p. 27, for the coefficient restrictions, orbit counts and homology dimensions.
- M. Thaddeus, [*Floer cohomology with gerbes*](https://www.math.columbia.edu/~thaddeus/papers/cetraro.pdf), Cetraro lecture notes (2005), pp. 4–5, for the torus example.
- B. Filippenko and K. Wehrheim, [*A polyfold proof of the Arnold conjecture*](https://par.nsf.gov/servlets/purl/10335704), Selecta Math. (N.S.) 28 (2022), article 11, Theorem 1.1, Remark 1.2, Theorem 1.3 and the proof of Theorem 1.1, pp. 2–4, §§2–3, pp. 6–8, §§4–6, especially Assumptions 4.3, 5.5 and 6.3, pp. 16, 31 and 37, for the direct comparison argument and its inputs.
- A. Floer, [*Symplectic fixed points and holomorphic spheres*](https://doi.org/10.1007/BF01260388), Comm. Math. Phys. 120 (1989), pp. 575–611 (not read; unverified).
- H. Hofer and D. Salamon, [*Floer homology and Novikov rings*](https://doi.org/10.1007/978-3-0348-9217-9_20), in *The Floer Memorial Volume* (1995), pp. 483–524 (not read; unverified).
- K. Fukaya and K. Ono, [*Arnold conjecture and Gromov–Witten invariant*](https://doi.org/10.1016/S0040-9383(98)00042-1), Topology 38 (1999), pp. 933–1048, Theorem 1.1 (not read; unverified).
- G. Liu and G. Tian, [*Floer homology and Arnold conjecture*](https://doi.org/10.4310/jdg/1214460936), J. Differential Geom. 49 (1998), pp. 1–74, Theorem 1.1 (not read; unverified).
- D. McDuff and D. Salamon, [*Introduction to Symplectic Topology*](https://doi.org/10.1093/oso/9780198794899.001.0001), 3rd ed., Oxford University Press (2017), §12.4 (not read; unverified).
