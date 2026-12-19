# Homological mirror symmetry for Calabi–Yau manifolds

Homological mirror symmetry asserts a triangulated equivalence between the split-closed derived Fukaya category of a symplectic Calabi–Yau manifold and the bounded derived category of coherent sheaves on its mirror complex variety, established, up to a reparametrization of the Novikov parameter, for the quartic K3 surface and Calabi–Yau hypersurfaces of dimension at least three, and at the level of the cohomology category for elliptic curves.

Let $X$ and $X^\vee$ be a mirror pair of smooth Calabi–Yau manifolds of complex dimension $d \ge 1$ (so $c_1(X) = 0$ and $c_1(X^\vee) = 0$). Kontsevich's **Homological Mirror Symmetry (HMS) conjecture** (1994) predicts a triangulated equivalence over the Novikov field $\Lambda$ (or $\mathbb C$ for specialized Kähler parameters)

$$
D^\pi \mathcal F(X, \omega) \;\simeq\; D^b \operatorname{Coh}(X^\vee)
$$

between the split-closed derived Fukaya category of $(X, \omega)$ (A-model) and the bounded derived category of coherent sheaves on the mirror algebraic/complex variety $X^\vee$ (B-model).

**Settled landmark cases:**

1. **Elliptic curves ($d = 1$, Polishchuk–Zaslow 1998):** For the symplectic $2$-torus $(T^2, \omega)$ with complexified Kähler parameter $\tau$, Polishchuk and Zaslow constructed an equivalence between the cohomology category of their Fukaya category of $(T^2, \omega)$ and $D^b \operatorname{Coh}(E_\tau)$ for the mirror elliptic curve $E_\tau$, matching morphisms and compositions via Jacobi theta functions.

2. **Quartic K3 surface ($d = 2$, Seidel 2015):** Let $X_0 \subset \mathbb C P^3$ be a smooth quartic surface and $Z^*_q$ the minimal resolution of the quotient of $\{y_0y_1y_2y_3 + q(y_0^4 + y_1^4 + y_2^4 + y_3^4) = 0\}$ by $\Gamma_{16} \cong \mathbb Z/4 \times \mathbb Z/4$ over the Novikov field. There are an invertible power series $\psi$ (not determined) and an equivalence of triangulated categories $D^\pi \mathcal F(X_0) \simeq \hat\psi^* D^b \operatorname{Coh}(Z^*_q)$, where $\hat\psi^*$ reparametrizes the Novikov variable by $\psi$.

3. **Calabi–Yau hypersurfaces of complex dimension $d \ge 3$ (Sheridan 2015):** Let $X \subset \mathbb C P^{d+1}$ be a smooth hypersurface of degree $d + 2 \ge 5$, and let $N$ be the quotient of $\{u_1 \cdots u_{d+2} + r \sum_j u_j^{d+2} = 0\} \subset \mathbb P^{d+1}_\Lambda$ by the group $\Gamma^*$ of diagonal $(d+2)$-th roots of unity with product $1$, modulo scalars. There are a power series $\psi \in \mathbb C[[r]]$ with $\psi(0) = \pm 1$ and a quasi-equivalence of $\Lambda$-linear triangulated $A_\infty$ categories $D^\pi \mathcal F(X) \simeq \hat\psi^* \cdot D^b \operatorname{Coh}(N)$, with $D^b \operatorname{Coh}(N)$ the $\Gamma^*$-equivariant derived category.

## Depends on

- [Twisted complexes and the split-closed derived category of an $A_\infty$-category](twisted-complexes-and-split-closed-derived-category.md)
- [The Fukaya $A_\infty$-category of a symplectic manifold](fukaya-category-of-a-symplectic-manifold.md)

## Proof depends on

- [Twisted complexes and the split-closed derived category of an $A_\infty$-category](twisted-complexes-and-split-closed-derived-category.md)
- [The Fukaya $A_\infty$-category of a symplectic manifold](fukaya-category-of-a-symplectic-manifold.md)
- [Degree-zero morphisms for elliptic line-bundle mirrors](degree-zero-morphisms-for-elliptic-line-bundle-mirrors.md)
- [The elliptic Fukaya product for slopes 0, 1, and 2](elliptic-fukaya-product-for-slopes-zero-one-and-two.md)

## Expansion

The elliptic case begins with [degree-zero morphisms for elliptic line-bundle mirrors](degree-zero-morphisms-for-elliptic-line-bundle-mirrors.md). For slopes $0,1,2$, [the Fukaya product](elliptic-fukaya-product-for-slopes-zero-one-and-two.md) matches multiplication of theta sections. The full elliptic argument also requires compatibility with pullback along isogenies, the treatment of general vector bundles and torsion sheaves, and extension to shifts (Polishchuk–Zaslow, §5, pp. 458–459).

The [quartic K3 case](../computable-homological-mirror-symmetry/seidel-hms-for-the-quartic-k3-surface.md) and the [Calabi–Yau hypersurface case](../computable-homological-mirror-symmetry/sheridan-hms-for-calabi-yau-hypersurfaces-via-pair-of-pants.md) have separate proof routes.

An expansion toward the settled HMS theorems splits into:

- **Split-generation criteria:** Abouzaid's / Sheridan's open–closed string map $\mathcal{OC} : HH_*(\mathcal F(X)) \to QH^*(X)$ showing a finite collection of Lagrangian spheres/tori split-generates $D^\pi \mathcal F(X)$;
- **Relative Fukaya category and deformation theory:** computing the exact Fukaya category of the affine complement $X \setminus D$ (e.g. the pair of pants) and controlling the first-order deformation induced by restoring the anticanonical divisor $D$ via Hochschild cohomology $HH^2$ (Seidel 2015; Sheridan 2015);
- **B-model matching:** identifying the resulting deformed $A_\infty$-algebra with the dg-endomorphism algebra of a split-generating collection of line bundles / matrix factorizations on $X^\vee$ (Orlov's equivalence between graded matrix factorizations and $D^b \operatorname{Coh}(X^\vee)$).

## Sources

- M. Kontsevich, *Homological algebra of mirror symmetry*, Proc. Internat. Congress of Mathematicians (Zürich, 1994), Birkhäuser, 1995, 120–139, [doi:10.1007/978-3-0348-9078-6_11](https://doi.org/10.1007/978-3-0348-9078-6_11).
- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- P. Seidel, *Homological mirror symmetry for the quartic surface*, Mem. Amer. Math. Soc. 236 (2015), no. 1116, Theorem 1.1, [doi:10.1090/memo/1116](https://doi.org/10.1090/memo/1116).
- N. Sheridan, *Homological mirror symmetry for Calabi–Yau hypersurfaces in projective space*, Invent. Math. 199 (2015), 1–186, Theorem 1.1, [doi:10.1007/s00222-014-0507-2](https://doi.org/10.1007/s00222-014-0507-2).
