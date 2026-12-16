# Polishchuk–Zaslow homological mirror symmetry for the elliptic curve

For every complexified Kähler parameter $\tau \in \mathbb H$, the derived Fukaya category of the symplectic $2$-torus $(T^2, \tau)$ is equivalent to the bounded derived category of coherent sheaves on the mirror elliptic curve $E_\tau = \mathbb C / (\mathbb Z + \tau \mathbb Z)$, matching triangle counts with theta functions and triple Massey products.

Let $(T^2 = \mathbb R^2/\mathbb Z^2, \omega_\tau)$ be the symplectic $2$-torus with complexified Kähler parameter $\tau = b + iA \in \mathbb H$ ($A > 0$), and let $E_\tau = \mathbb C / (\mathbb Z + \tau \mathbb Z)$ be the mirror complex elliptic curve.

1. **Cohomological equivalence (Polishchuk–Zaslow 1998):** There is a $\mathbb C$-linear equivalence of additive categories between the degree-$0$ cohomology category of the Polishchuk–Zaslow Fukaya category $\mathcal F^0(T^2, \tau)$ (built from linear Lagrangian branes with unitary/unipotent local systems) and $D^b \operatorname{Coh}(E_\tau)$, sending slopes $r/p$ to Atiyah's indecomposable semistable bundles of slope $r/p$ (and vertical lines to torsion sheaves) and intertwining the triangle-count product $\mu^2$ with multiplication of Jacobi theta functions.

2. **Higher Massey products and $A_\infty$/derived equivalence (Polishchuk 2000; Lekili–Perutz 2011; Lekili–Polishchuk 2017):** Polishchuk (2000) proved that the Fukaya triple product $m_3^F$ (counted by immersed holomorphic quadrilaterals) agrees with the Dolbeault–Hodge triple Massey product $m_3^H$ on transversal tuples of bundles via Kronecker's double-series identity, yielding a homotopy of the transversal $A_\infty$-structures on $\operatorname{Vect}(E_\tau)$. Via formal deformation of the punctured-torus Fukaya category (announced in Lekili–Perutz 2011 and established over $\mathbb Z[[q]]$ and the Novikov field in Lekili–Polishchuk 2017), one obtains the full triangulated equivalence $D^\pi \mathcal F(T^2) \simeq D^b \operatorname{Coh}(E_{\mathrm{Tate}})$.

## Depends on

- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)
- [The principal polarization of an elliptic curve](../../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-torsion/principal-polarization-of-an-elliptic-curve.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)

## Proof depends on

- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)

## Expansion

An expansion of elliptic-curve HMS separates into:

- **Atiyah classification of coherent sheaves on $E_\tau$:** identifying indecomposable objects of $D^b \operatorname{Coh}(E_\tau)$ with shifted semistable bundles of rational slope and torsion sheaves, matching the object set of linear branes with unipotent local systems;
- **General slope-$(n_1, n_2, n_3)$ theta-addition identity (Polishchuk–Zaslow §5.2):** verifying $\Phi \circ \mu^2 = \mu^2 \circ \Phi$ for all triples of slopes $n_1 < n_2 < n_3$, shifts $\alpha_i$, holonomies $\beta_i$, and nilpotent matrices $N_i$;
- **Matching $m_3^F = m_3^H$ via Kronecker's identity (Polishchuk 2000 §4.4) and $A_\infty$-uniqueness:** constructing the gauge homotopy between the two transversal $A_\infty$-structures using vanishing of the higher obstruction groups (or via the $2$-object generator $\mathcal O \oplus \mathcal O_{p}$ and $HH^2$ classification in Lekili–Perutz 2011).

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §5, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- A. Polishchuk, *Massey and Fukaya products on elliptic curves*, Adv. Theor. Math. Phys. 4 (2000), 1187–1207, Theorem 4.2, [doi:10.4310/atmp.2000.v4.n6.a1](https://doi.org/10.4310/atmp.2000.v4.n6.a1).
- Y. Lekili and T. Perutz, *Fukaya categories of the torus and Dehn surgery*, Proc. Natl. Acad. Sci. USA 108 (2011), 8106–8113, [doi:10.1073/pnas.1018918108](https://doi.org/10.1073/pnas.1018918108).
- Y. Lekili and A. Polishchuk, *Arithmetic mirror symmetry for genus $1$ curves with $n$ marked points*, Selecta Math. (N.S.) 23 (2017), 1851–1907, Theorem A and §1, [doi:10.1007/s00029-016-0286-2](https://doi.org/10.1007/s00029-016-0286-2).
