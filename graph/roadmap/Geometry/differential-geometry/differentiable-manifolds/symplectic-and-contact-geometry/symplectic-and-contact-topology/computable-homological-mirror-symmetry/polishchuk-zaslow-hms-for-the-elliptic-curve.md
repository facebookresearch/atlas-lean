# Polishchuk–Zaslow homological mirror symmetry for the elliptic curve

For every complexified Kähler parameter $\tau \in \mathbb H$, the derived Fukaya category of the symplectic $2$-torus $(T^2, \tau)$ is equivalent to the bounded derived category of coherent sheaves on the mirror elliptic curve $E_\tau = \mathbb C / (\mathbb Z + \tau \mathbb Z)$, matching triangle counts with theta functions and triple Massey products.

Let $(T^2 = \mathbb R^2/\mathbb Z^2, \omega_\tau)$ be the symplectic $2$-torus with complexified Kähler parameter $\tau = b + iA \in \mathbb H$ ($A > 0$), and let $E_\tau = \mathbb C / (\mathbb Z + \tau \mathbb Z)$ be the mirror complex elliptic curve.

1. **Cohomological equivalence (Polishchuk–Zaslow 1998):** There is a $\mathbb C$-linear equivalence of additive categories between the degree-$0$ cohomology category of the Polishchuk–Zaslow Fukaya category $\mathcal F^0(T^2, \tau)$ (built from linear Lagrangian branes with unitary/unipotent local systems) and $D^b \operatorname{Coh}(E_\tau)$, sending slopes $r/p$ to Atiyah's indecomposable semistable bundles of slope $r/p$ (and vertical lines to torsion sheaves) and intertwining the triangle-count product $\mu^2$ with multiplication of Jacobi theta functions.

2. **Higher Massey products and $A_\infty$/derived equivalence (Polishchuk 2000; Lekili–Perutz 2011; Lekili–Polishchuk 2017):** Polishchuk (2000) compared the Fukaya triple product $m_3^F$ (counted by immersed holomorphic quadrilaterals) with the Dolbeault–Hodge triple Massey product $m_3^H$ on the triple products of degrees $(1,-1,1)$ with unipotent twists, via Kronecker's double-series identity. Uniqueness of the transversal $A_\infty$-structure and descent along isogenies then give a homotopy between the two transversal $A_\infty$-structures on $\operatorname{Vect}(E_\tau)$; the two triple products need not be equal on arbitrary transversal tuples. Via formal deformation of the punctured-torus Fukaya category (announced in Lekili–Perutz 2011 and established over $\mathbb Z[[q]]$ and the Novikov field in Lekili–Polishchuk 2017), one obtains the full triangulated equivalence $D^\pi \mathcal F(T^2) \simeq D^b \operatorname{Coh}(E_{\mathrm{Tate}})$.

## Depends on


- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)
- [The principal polarization of an elliptic curve](../../../../../../AlgebraicGeometry/elliptic-curves/principal-polarization-of-an-elliptic-curve.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)
- [Linear Lagrangian branes on the symplectic $2$-torus](linear-lagrangian-branes-on-the-symplectic-two-torus.md)

## Proof depends on


- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Splitting off torsion from a coherent sheaf on a smooth complex projective curve](coherent-sheaf-torsion-splitting.md)
- [Differential formula for sections with unipotent automorphy](unipotent-theta-section-isomorphism.md)
- [Kronecker’s double-series identity for the elliptic theta function](kronecker-indefinite-theta-identity.md)
- [A triple Massey product between skyscraper sheaves on an elliptic curve](elliptic-skyscraper-triple-massey-product.md)

## Expansion

- **Classification and object correspondence.** Splitting off the torsion subsheaf separates the two kinds of sheaves. The remaining steps are the decomposition of bounded derived objects into shifted sheaves, the description of indecomposable torsion sheaves as thickened skyscraper sheaves, Atiyah’s classification of indecomposable semistable bundles with their rational slopes and parameters, and the identification of these shifted objects with linear branes and their local systems, including vertical branes for torsion sheaves.
- **Binary composition for general slope triples.** The unipotent section isomorphism describes the morphism spaces on the sheaf side. The remaining calculation in Polishchuk–Zaslow §5.2 is to compare section multiplication with the triangle count for all triples $n_1<n_2<n_3$, tracking the translations $\alpha_i$, holonomies $\beta_i$, nilpotent endomorphisms $N_i$, and the phases in the morphism identifications.
- **Transversal triple products and higher uniqueness.** The skyscraper Massey-product evaluation and Kronecker identity are ingredients in the special comparison of Polishchuk (2000), §2.4. The comparison still to be made is that of the Fukaya and Dolbeault–Hodge triple products in degrees $(1,-1,1)$ with unipotent factors. The two products are not equal on arbitrary transversal data: at $\tau=i$, already for bundles of degrees $\pm1$, there is a family of data along which the Fukaya coefficient jumps while the Dolbeault–Hodge coefficient is continuous. The gauge homotopy between the transversal $A_\infty$-structures is a separate step, by uniqueness and isogeny descent. It requires the relevant higher obstruction vanishing, or an alternative argument that establishes generation by $\mathcal O_E\oplus\mathcal O_p$ and uses the corresponding $HH^2$ classification to identify the deformation.

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §5, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- A. Polishchuk, *Massey and Fukaya products on elliptic curves*, Adv. Theor. Math. Phys. 4 (2000), 1187–1207, Theorem 4.2, [doi:10.4310/atmp.2000.v4.n6.a1](https://doi.org/10.4310/atmp.2000.v4.n6.a1).
- Y. Lekili and T. Perutz, *Fukaya categories of the torus and Dehn surgery*, Proc. Natl. Acad. Sci. USA 108 (2011), 8106–8113, [doi:10.1073/pnas.1018918108](https://doi.org/10.1073/pnas.1018918108).
- Y. Lekili and A. Polishchuk, *Arithmetic mirror symmetry for genus $1$ curves with $n$ marked points*, Selecta Math. (N.S.) 23 (2017), 1851–1907, Theorem A and §1, [doi:10.1007/s00029-016-0286-2](https://doi.org/10.1007/s00029-016-0286-2).
