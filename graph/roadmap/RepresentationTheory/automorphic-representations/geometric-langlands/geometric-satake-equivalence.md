# Geometric Satake equivalence (Mirković–Vilonen)

The geometric Satake equivalence identifies the symmetric monoidal category $(\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G), \star)$ of equivariant perverse sheaves on the affine Grassmannian with $(\mathrm{Rep}(\widehat{G}), \otimes)$, categorifying the classical Satake isomorphism and constructing $\widehat{G}$ Tannakianly.

Let $G$ be a split connected reductive algebraic group over $\mathbb{C}$ (or over $\overline{\mathbb{F}}_q$ with $\ell$-adic coefficients, $\ell \ne p$), let $\Lambda$ be a commutative Noetherian ring of finite global dimension (e.g. $\mathbb{C}$ or $\mathbb{Z}$ in the complex analytic topology, or $\overline{\mathbb{Q}}_\ell$, $\mathbb{Z}_\ell$, or $\mathbb{F}_\ell$ for $\ell$-adic étale sheaves over $\overline{\mathbb{F}}_q$), and let $\widehat{G}_\Lambda$ be the split reductive Chevalley group scheme over $\Lambda$ whose root datum is dual to that of $G$.

**Theorem (Geometric Satake equivalence: Lusztig, Ginzburg, Beilinson–Drinfeld, Mirković–Vilonen).**

1. **Tannakian equivalence.** The total hypercohomology functor

    $$H^*(\mathrm{Gr}_G, -) \colon \mathrm{Perv}_{L^+G}(\mathrm{Gr}_G, \Lambda) \longrightarrow \mathrm{Mod}_{\Lambda}^{\mathrm{fg}}$$

    is exact, faithful, and canonically symmetric monoidal with respect to the convolution product $\star$ (equipped with the Beilinson–Drinfeld fusion commutativity constraint and sign modification). By Tannakian reconstruction, it induces an equivalence of symmetric monoidal abelian categories

    $$\mathcal{S}_{\mathrm{geom}} \colon \bigl(\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G, \Lambda),\; \star\bigr) \xrightarrow{\;\sim\;} \bigl(\mathrm{Rep}_{\Lambda}(\widehat{G}_\Lambda),\; \otimes\bigr),$$

    identifying the intersection cohomology complex $\mathrm{IC}_\mu$ of the spherical Schubert variety $\overline{\mathrm{Gr}_G^\mu}$ (over $\Lambda = \mathbb{C}$ or $\overline{\mathbb{Q}}_\ell$) with the irreducible highest-weight representation $V(\mu)$ of $\widehat{G}$ of highest weight $\mu \in X_*(T)^+ = X^*(\widehat{T})^+$.
2. **Weight functors via semi-infinite orbits.** For each coweight $\lambda \in X_*(T) = X^*(\widehat{T})$, the compactly supported cohomology $H_c^{\langle 2\rho, \lambda \rangle}(S_\lambda, \mathcal{F})$ along the semi-infinite orbit $S_\lambda = L U \cdot t^\lambda \subset \mathrm{Gr}_G$ canonically realizes the $\lambda$-weight space of $\mathcal{S}_{\mathrm{geom}}(\mathcal{F})$ (for a simple intersection cohomology sheaf in characteristic zero, the relevant Mirković–Vilonen cycles index a basis of each weight space).
3. **Decategorification to the classical Satake isomorphism.** Over $\mathbb{F}_q$ with $\Lambda = \overline{\mathbb{Q}}_\ell$ and a fixed choice of $q^{1/2} \in \overline{\mathbb{Q}}_\ell$, equip each member of the basis of intersection cohomology sheaves of the geometric Grothendieck group with its normalized Frobenius structure, using the half Tate twists given by $q^{1/2}$. Taking Frobenius trace functions on this basis and extending linearly maps $K_0(\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G)) \otimes \Lambda$ isomorphically onto the spherical Hecke algebra $\mathcal{H}(G(\mathbb{F}_q((t))), G(\mathbb{F}_q[[t]]))$, recovering the classical Satake isomorphism.

## Expansion

The [integral reconstruction theorem](integral-tannakian-reconstruction-for-the-satake-category.md) and the [Chevalley identification](chevalley-identification-of-the-integral-satake-group.md) separate the existence of the reconstructed group scheme from the calculation of its root datum. What remains is to expand concentration and splitting for the semi-infinite-orbit weight functors, the fusion construction of the symmetry, exactness and monoidality of hypercohomology, the integral reconstruction and root-datum proofs, passage to the stated coefficient rings, and decategorification by Frobenius trace.

## Depends on

- [Convolution category of equivariant perverse sheaves on the affine Grassmannian](convolution-category-of-perverse-sheaves-on-gr-g.md), for the convolution category $(\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G), \star)$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the classical Satake isomorphism recovered upon decategorification

## Proof depends on

- [Convolution category of equivariant perverse sheaves on the affine Grassmannian](convolution-category-of-perverse-sheaves-on-gr-g.md), for semismallness of convolution and fusion commutativity
- [Affine Grassmannian and spherical Schubert varieties](affine-grassmannian-and-schubert-varieties.md), for Schubert varieties, semi-infinite orbits, and dimension formulas
- [Integral Tannakian reconstruction for the Satake category](integral-tannakian-reconstruction-for-the-satake-category.md), for reconstructing the flat affine group scheme from integral hypercohomology
- [Chevalley identification of the integral Satake group](chevalley-identification-of-the-integral-satake-group.md), for identifying the reconstructed group over $\mathbb Z$

## Sources

- I. Mirković and K. Vilonen, "Geometric Langlands duality and representations of algebraic groups over commutative rings", Ann. of Math. (2) 166 (2007), 95–143, Theorem 14.1, pp. 139–142 ([DOI](https://doi.org/10.4007/annals.2007.166.95)).
- X. Zhu, "An introduction to affine Grassmannians and the geometric Satake equivalence", IAS/Park City Math. Ser. 24, AMS, 2017, §5.3, Theorem 5.3.9 ([AMS](https://bookstore.ams.org/pcms-24)).
