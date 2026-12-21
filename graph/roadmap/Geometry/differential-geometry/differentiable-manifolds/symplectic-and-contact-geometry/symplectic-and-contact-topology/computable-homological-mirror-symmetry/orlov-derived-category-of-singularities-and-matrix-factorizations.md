# Orlov's equivalence for singularity categories and matrix factorizations

For a regular ring $S$ and nonzero non-unit potential $W \in S$, Orlov's theorem identifies the triangulated category of singularities of the hypersurface $W^{-1}(0)$ with the homotopy category of matrix factorizations of $W$, and in the graded Calabi–Yau case identifies graded matrix factorizations with $D^b \operatorname{Coh}$ of the projective hypersurface.

Let $\mathbb K$ be a field and let $S$ be a regular commutative Noetherian $\mathbb K$-algebra (for example, $S = \mathbb K[x_0, \dots, x_n]$), and let $W \in S$ be a nonzero non-zerodivisor with zero locus $X_0 = \operatorname{Spec}(S / (W))$.

1. **Category of singularities and matrix factorizations:** The **triangulated category of singularities** of $X_0$ is the Verdier quotient $D^b_{\mathrm{sing}}(X_0) = D^b(\operatorname{Coh}(X_0)) / \operatorname{Perf}(X_0)$. A **matrix factorization** of $W$ over $S$ is a $\mathbb Z/2$-graded pair of finitely generated projective $S$-modules $(P^0, P^1)$ with $S$-linear maps $p^0 : P^0 \to P^1$ and $p^1 : P^1 \to P^0$ satisfying $p^1 \circ p^0 = W \cdot \mathrm{id}_{P^0}$ and $p^0 \circ p^1 = W \cdot \mathrm{id}_{P^1}$; their dg-category has homotopy category $\operatorname{HMF}(S, W)$.

2. **Orlov's affine equivalence (2004):** Taking the cokernel $\operatorname{coker}(p^1)$ defines an exact triangulated equivalence

$$
\operatorname{HMF}(S, W) \xrightarrow{\;\sim\;} D^b_{\mathrm{sing}}(X_0).
$$

3. **Orlov's graded Calabi–Yau equivalence (2009):** Let $S = \mathbb K[x_0, \dots, x_n]$ be graded with $\deg(x_i) = 1$ and let $W \in S$ be a homogeneous polynomial of degree $d = n + 1$ defining a smooth Calabi–Yau hypersurface $X_W = \{W = 0\} \subset \mathbb P^n_{\mathbb K}$. Then there is a triangulated equivalence between the homotopy category of graded matrix factorizations and the bounded derived category of coherent sheaves:

$$
\operatorname{HMF}^{\mathrm{gr}}(S, W) \xrightarrow{\;\sim\;} D^b \operatorname{Coh}(X_W).
$$

## Depends on

- [The derived category of an abelian category](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Twisted complexes over an $A_\infty$-category](../a-infinity-structures-and-homological-perturbation/a-infinity-twisted-complexes.md)

## Proof depends on

- [The derived category of an abelian category](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Twisted complexes over an $A_\infty$-category](../a-infinity-structures-and-homological-perturbation/a-infinity-twisted-complexes.md)

## Expansion

Decomposing Orlov's equivalences into intermediate results requires:

- **Eisenbud's periodicity theorem for hypersurface singularities:** proving that every maximal Cohen–Macaulay module over $S/(W)$ admits a $2$-periodic free resolution given by a matrix factorization;
- **Stabilization equivalence $\underline{\mathrm{MCM}}(S/(W)) \simeq D^b_{\mathrm{sing}}(S/(W))$ (Buchweitz–Orlov):** proving that every object of $D^b_{\mathrm{sing}}(X_0)$ is represented by a maximal Cohen–Macaulay module and that morphisms coincide modulo projectives;
- **Semiorthogonal decomposition for graded hypersurfaces (Orlov 2009 Theorem 2.5):** constructing the window subcategories inside $D^b_{\mathrm{gr}}(S/(W))$ and showing that the Calabi–Yau degree condition $d = n + 1$ makes the quotient functor $\operatorname{HMF}^{\mathrm{gr}}(S, W) \to D^b \operatorname{Coh}(X_W)$ an equivalence.

## Sources

- D. O. Orlov, *Triangulated categories of singularities and D-branes in Landau–Ginzburg models*, Proc. Steklov Inst. Math. 246 (2004), 227–248, Theorem 3.9, [arXiv:math/0302304v2](https://arxiv.org/abs/math/0302304v2).
- D. O. Orlov, *Triangulated categories of singularities and equivalences between Landau–Ginzburg models*, Sb. Math. 197 (2006), 1827–1840, [doi:10.1070/sm2006v197n12abeh003824](https://doi.org/10.1070/sm2006v197n12abeh003824).
- D. O. Orlov, *Derived categories of coherent sheaves and triangulated categories of singularities*, in *Algebra, Arithmetic, and Geometry: In Honor of Yu. I. Manin*, Vol. II, Progress in Mathematics 270, Birkhäuser, 2009, 503–531, Theorem 2.5, [doi:10.1007/978-0-8176-4747-6_16](https://doi.org/10.1007/978-0-8176-4747-6_16).
