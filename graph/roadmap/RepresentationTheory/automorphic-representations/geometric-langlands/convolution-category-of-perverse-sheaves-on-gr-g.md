# Convolution category of equivariant perverse sheaves on the affine Grassmannian

The category $\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G)$ of $L^+G$-equivariant perverse sheaves on the affine Grassmannian carries a convolution monoidal product $\mathcal{F}_1 \star \mathcal{F}_2$ defined via $m_*(\mathcal{F}_1 \tilde{\boxtimes} \mathcal{F}_2)$ that categorifies convolution in the spherical Hecke algebra.

Let $G$ be a split connected reductive group over an algebraically closed field $k$ (e.g. $k = \mathbb{C}$, or $k = \overline{\mathbb{F}}_q$ with $\ell$-adic coefficients $\Lambda = \overline{\mathbb{Q}}_\ell$, $\ell \ne \mathrm{char} k$). Let $\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G, \Lambda)$ denote the abelian category of $L^+G$-equivariant perverse sheaves on $\mathrm{Gr}_G$ supported on finite unions of spherical Schubert varieties $\overline{\mathrm{Gr}_G^\mu}$ (where the action of the pro-algebraic group $L^+G$ on each $\overline{\mathrm{Gr}_G^\mu}$ factors through a finite-dimensional quotient).

**Definition (Convolution diagram and monoidal product).** Consider the **convolution affine Grassmannian** $\mathrm{Gr}_G \tilde{\times} \mathrm{Gr}_G$ defined as $LG \times^{L^+G} \mathrm{Gr}_G$ and the convolution diagram

$$\mathrm{Gr}_G \times \mathrm{Gr}_G \xleftarrow{\;p\;} LG \times \mathrm{Gr}_G \xrightarrow{\;q\;} LG \times^{L^+G} \mathrm{Gr}_G \xrightarrow{\;m\;} \mathrm{Gr}_G,$$

where $p(g, x) = (g L^+G, x)$, $q$ is the $L^+G$-torsor quotient $(g, x) \mapsto [g, x]$, and $m([g, x]) = g \cdot x$ is the multiplication map.

1. For objects $\mathcal{F}_1, \mathcal{F}_2$ in $\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G, \Lambda)$, equivariance of $\mathcal{F}_2$ yields a unique twisted external tensor product $\mathcal{F}_1 \tilde{\boxtimes} \mathcal{F}_2$ on $LG \times^{L^+G} \mathrm{Gr}_G$ satisfying pullback under $q^*$ matching $p^*(\mathcal{F}_1 \boxtimes \mathcal{F}_2)$.
2. The **convolution product** is defined by

    $$\mathcal{F}_1 \star \mathcal{F}_2 = R m_*\bigl(\mathcal{F}_1 \tilde{\boxtimes} \mathcal{F}_2\bigr).$$

3. **Semismallness and preservation of perversity (Lusztig, Mirković–Vilonen).** The convolution morphism $m$ from the convolution space of $\overline{\mathrm{Gr}_G^{\mu_1}}$ and $\overline{\mathrm{Gr}_G^{\mu_2}}$ to $\overline{\mathrm{Gr}_G^{\mu_1 + \mu_2}}$ is **stratified semismall** with respect to the $L^+G$-orbit stratification. Consequently, $\mathcal{F}_1 \star \mathcal{F}_2$ lies in perverse degree $0$, making $(\mathrm{Perv}_{L^+G}(\mathrm{Gr}_G, \Lambda), \star)$ an associative unital monoidal abelian category (with unit the skyscraper sheaf $\mathrm{IC}_0$ at the basepoint $1 \cdot L^+G$), upgraded to a **symmetric** monoidal category via the Beilinson–Drinfeld fusion Grassmannian over a curve.

## Depends on

- [Affine Grassmannian and spherical Schubert varieties](affine-grassmannian-and-schubert-varieties.md), for the affine Grassmannian $\mathrm{Gr}_G$, $LG$, $L^+G$, and Schubert varieties $\overline{\mathrm{Gr}_G^\mu}$
- [Perverse Sheaf](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/constructible-complexes-and-rational-perverse-sh/perverse-sheaf.md), for perverse sheaves and the perverse $t$-structure
- [Is Semisimple Perverse](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/constructible-complexes-and-rational-perverse-sh/is-semisimple-perverse.md), for semisimple perverse sheaves and intersection cohomology complexes $\mathrm{IC}_\mu$

## Proof depends on

- [Affine Grassmannian and spherical Schubert varieties](affine-grassmannian-and-schubert-varieties.md), for the orbit dimensions $\langle 2\rho, \mu \rangle$ entering the semismallness dimension bound
- [Perverse Sheaf](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/constructible-complexes-and-rational-perverse-sh/perverse-sheaf.md), for perverse exactness of proper semismall pushforwards

## Sources

- I. Mirković and K. Vilonen, "Geometric Langlands duality and representations of algebraic groups over commutative rings", Ann. of Math. (2) 166 (2007), 95–143, §4–§5, Lemma 4.4 and Proposition 5.1 ([DOI](https://doi.org/10.4007/annals.2007.166.95)).
- X. Zhu, "An introduction to affine Grassmannians and the geometric Satake equivalence", IAS/Park City Math. Ser. 24, AMS, 2017, §5.1–§5.2 ([AMS](https://bookstore.ams.org/pcms-24)).
- G. Lusztig, "Singularities, character formulas, and a q-analog of weight multiplicities", Astérisque 101–102 (1983), 208–229 ([Numdam](https://www.numdam.org/item/AST_1983__101-102__208_0/)).
