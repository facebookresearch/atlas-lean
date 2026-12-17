# Sheridan's homological mirror symmetry for Calabi–Yau hypersurfaces

For every smooth Fermat Calabi–Yau hypersurface of degree $n + 2$ in $\mathbb C\mathbb P^{n+1}$ ($n \ge 3$), Sheridan's theorem establishes a $\mathbb Z$-graded triangulated equivalence $D^\pi \mathcal F(X_{n+2}) \simeq D^b \operatorname{Coh}(X_{n+2}^\vee)$ over the Novikov field.

Let $n \ge 3$ be an integer, let $X_{n+2} = \{z_0^{n+2} + \cdots + z_{n+1}^{n+2} = 0\} \subset \mathbb C\mathbb P^{n+1}$ be the smooth Fermat Calabi–Yau hypersurface of complex dimension $n$ (starting with the quintic threefold $X_5 \subset \mathbb C\mathbb P^4$ at $n = 3$) equipped with the Fubini–Study symplectic form, and let $\Lambda_{\mathbb C}$ be the universal Novikov field over $\mathbb C$. Let $X_{n+2}^\vee$ be the Batyrev–Greene–Plesser mirror Calabi–Yau variety over $\Lambda_{\mathbb C}$ (a crepant resolution of the orbifold quotient of the mirror family by the finite abelian symmetry group $\Gamma_{n+2}$).

**Theorem (Sheridan 2015):** There exists a mirror-map specialization of the mirror family $X_{n+2}^\vee$ over $\Lambda_{\mathbb C}$ and a $\mathbb Z$-graded triangulated equivalence

$$
D^\pi \mathcal F(X_{n+2}) \xrightarrow{\;\sim\;} D^b \operatorname{Coh}(X_{n+2}^\vee)
$$

between the split-closed derived Fukaya category of $X_{n+2}$ and the bounded derived category of coherent sheaves on its mirror $X_{n+2}^\vee$.

## Depends on

- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Orlov's equivalence for singularity categories and matrix factorizations](orlov-derived-category-of-singularities-and-matrix-factorizations.md)
- [Abouzaid's split-generation criterion](../open-closed-maps-and-generation-criteria/abouzaid-split-generation-criterion.md)
- [Seidel's homological mirror symmetry for the quartic K3 surface](seidel-hms-for-the-quartic-k3-surface.md)

## Proof depends on

- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Orlov's equivalence for singularity categories and matrix factorizations](orlov-derived-category-of-singularities-and-matrix-factorizations.md)
- [Abouzaid's split-generation criterion](../open-closed-maps-and-generation-criteria/abouzaid-split-generation-criterion.md)

## Expansion

Decomposing Sheridan's Calabi–Yau hypersurface HMS proof into intermediate results requires:

- **Immersed Lagrangian sphere in the $n$-dimensional pair of pants (Sheridan 2011):** constructing the exact immersed Lagrangian sphere $L \looparrowright \mathcal P_n$ in the affine pair of pants $\mathcal P_n = \{z_1 + \cdots + z_{n+1} + 1 = 0\} \subset (\mathbb C^*)^{n+1}$ and computing its endomorphism $A_\infty$-algebra as a minimal deformation of $\Lambda(\mathbb C^{n+2})$;
- **Branched cover to the affine hypersurface $X_{n+2} \setminus D$:** pulling $L$ back along the $\Gamma_{n+2}$-branched cover $X_{n+2} \setminus D \to \mathcal P_n$ to obtain embedded exact Lagrangian spheres in $X_{n+2} \setminus D$;
- **Versality of the relative Fukaya deformation in $HH^2$ (Sheridan 2015 §3–5):** computing equivariant Hochschild cohomology of the exterior algebra to show that the first-order relative Fukaya deformation matches the equivariant graded matrix factorization category $\operatorname{HMF}^{\mathrm{gr}}_{\Gamma_{n+2}}(S, W_q)$ up to mirror-map reparametrization;
- **Split-generation via the open–closed map and Orlov's equivalence:** proving that the open–closed map hits the unit of $QH^*(X_{n+2})$ (applying Abouzaid's split-generation criterion) and concluding via Orlov's graded equivalence $\operatorname{HMF}^{\mathrm{gr}}_{\Gamma_{n+2}}(S, W_q) \simeq D^b \operatorname{Coh}(X_{n+2}^\vee)$.

## Sources

- N. Sheridan, *Homological mirror symmetry for Calabi–Yau hypersurfaces in projective space*, Invent. Math. 199 (2015), 1–186, Theorem 1.1, [doi:10.1007/s00222-014-0507-2](https://doi.org/10.1007/s00222-014-0507-2).
- N. Sheridan, *On the homological mirror symmetry conjecture for pairs of pants*, J. Differential Geom. 89 (2011), 271–367, Theorem 1.1, [doi:10.4310/jdg/1324477412](https://doi.org/10.4310/jdg/1324477412).
- M. Kontsevich, *Homological algebra of mirror symmetry*, Proc. Internat. Congress of Mathematicians (Zürich, 1994), Birkhäuser, 1995, 120–139, [doi:10.1007/978-3-0348-9078-6_11](https://doi.org/10.1007/978-3-0348-9078-6_11).
