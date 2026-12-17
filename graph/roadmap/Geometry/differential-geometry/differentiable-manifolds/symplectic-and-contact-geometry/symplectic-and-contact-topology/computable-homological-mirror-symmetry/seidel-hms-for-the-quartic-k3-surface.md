# Seidel's homological mirror symmetry for the quartic K3 surface

For the smooth symplectic quartic K3 surface $X_4 \subset \mathbb C\mathbb P^3$, Seidel's theorem constructs a mirror-map reparametrization and a $\mathbb Z$-graded triangulated equivalence between the split-closed derived Fukaya category $D^\pi \mathcal F(X_4)$ and $D^b \operatorname{Coh}(Z_q^*)$ of the mirror quartic family over the Novikov field.

Let $X_4 \subset \mathbb C\mathbb P^3$ be a smooth quartic surface (a Calabi–Yau $2$-fold, K3 surface) equipped with the restriction of the Fubini–Study symplectic form, and let $\Lambda_{\mathbb Q}$ be the Novikov field over $\mathbb Q$ (with integer subring $\Lambda_{\mathbb N} = \mathbb Q[[q]]$). Let $Z_q^*$ be the mirror quartic K3 surface over $\Lambda_{\mathbb Q}$, defined as the unique minimal resolution of the orbifold quotient of the quartic hypersurface $\{y_0 y_1 y_2 y_3 + q(y_0^4 + y_1^4 + y_2^4 + y_3^4) = 0\} \subset \mathbb P^3_{\Lambda_{\mathbb Q}}$ by the group $\Gamma_{16} = \{[\operatorname{diag}(\alpha_0, \alpha_1, \alpha_2, \alpha_3)] : \alpha_k^4 = 1,\; \alpha_0\alpha_1\alpha_2\alpha_3 = 1\} \cong \mathbb Z/4 \times \mathbb Z/4$.

**Theorem (Seidel 2015):** There exists a formal mirror-map automorphism $\psi \in \operatorname{End}(\Lambda_{\mathbb N})^\times$ (with lift $\hat\psi$ to $\Lambda_{\mathbb Q}$) and an equivalence of $\mathbb Z$-graded triangulated categories over $\Lambda_{\mathbb Q}$:

$$
D^\pi \mathcal F(X_4) \xrightarrow{\;\sim\;} \hat\psi^* D^b \operatorname{Coh}(Z_q^*).
$$

## Depends on

- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)

## Proof depends on


- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)
- [The graded trivial-extension algebra Q4](q4-trivial-extension.md)
- [Boundary periods on a moment-map torus in the quartic pencil](quartic-torus-boundary-period.md)

## Expansion

- **Affine quartic and vanishing spheres:** Identify the affine fibre as the complement of the coordinate boundary divisor. Construct the distinguished configuration of 64 exact Lagrangian two-spheres for the Fermat pencil, including the matching-cycle and equivariant descriptions.
- **Algebra and deformation classification:** Starting from the graded definition of $Q_4$, construct $Q_{64}$ and identify the affine vanishing-cycle endomorphism model. Compute the relevant twisted $HH^2$ and establish uniqueness up to formal reparametrization under the nonzero first-order and symmetry hypotheses of the classification.
- **First-order nonvanishing:** The boundary-period formula is one ingredient in the torus degeneration in §11a. Establish the intersection-number-one contribution at order $q$, where the divisor is the union of the four coordinate hyperplane sections, and apply the criterion of Corollary 8.23 to obtain Proposition 11.1. The period formula alone does not count rigid disks or establish nonvanishing.
- **Split-generation:** Establish the graded monodromy negativity used in Corollary 9.6, combine it with the Dehn-twist action and the split-generation criterion, and verify the hypotheses for the Fermat vanishing spheres in the projective quartic.
- **Coefficients:** Seidel’s Notation 1.1 uses complex power series and their Puiseux field. The comparison needed to justify the rational coefficient field in the statement is separate from these proof steps.

## Sources

- P. Seidel, *Homological mirror symmetry for the quartic surface*, Mem. Amer. Math. Soc. 236 (2015), no. 1116, Theorem 1.1, [doi:10.1090/memo/1116](https://doi.org/10.1090/memo/1116).
