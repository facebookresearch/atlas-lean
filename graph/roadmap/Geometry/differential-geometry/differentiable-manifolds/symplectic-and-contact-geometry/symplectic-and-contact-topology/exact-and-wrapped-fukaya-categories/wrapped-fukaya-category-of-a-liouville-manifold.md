# The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$

The exact conical graded Spin Lagrangian branes in a Liouville manifold form a cohomologically unital $\mathbb Z$-graded $A_\infty$-category $\mathcal W(\widehat W)$ with morphism complexes $CW^*(L_0, L_1)$, containing the compact exact Fukaya category $\mathcal F(W)$ as a full $A_\infty$-subcategory.

Let $(\widehat W, \widehat\lambda)$ be a $2n$-dimensional Liouville manifold with $2c_1(\widehat W) = 0$ over a field $\mathbb K$ (or $\mathbb Z$).

1. **Higher wrapped operations:** Using either the quadratic-Hamiltonian Liouville-rescaling construction (where a $(d+1)$-gon carries a sub-closed $1$-form $\beta_S$ of weight $1$ on each incoming end and weight $w_0 \ge d$ on the outgoing end, rescaled back via the Liouville flow $\psi^{w_0}$) or the popsicle / telescope construction (Abouzaid–Seidel), or categorical localization of a directed linear-slope Fukaya category at continuation morphisms (Ganatra–Pardon–Shende), the rigid perturbed pseudoholomorphic $(d+1)$-gons define multilinear operations

$$
\mu^d : CW^*(L_{d-1}, L_d) \otimes \cdots \otimes CW^*(L_0, L_1) \longrightarrow CW^*(L_0, L_d)[2 - d]
$$

for all $d \ge 1$, satisfying the Stasheff $A_\infty$-relations and making $\mathcal W(\widehat W)$ a cohomologically unital $A_\infty$-category.

2. **Full embedding of compact exact Lagrangians:** For compact exact Lagrangians $L_0, L_1 \subset W$, the wrapping Hamiltonian has no chords on the cylindrical end, so $CW^*(L_0, L_1) = CF^*(L_0, L_1)$ and the compact exact Fukaya category $\mathcal F(W)$ embeds as a full $A_\infty$-subcategory of $\mathcal W(\widehat W)$.

3. **Quasi-equivalence invariance:** All three constructions (quadratic rescaling, popsicles, and localization at continuation elements) yield $A_\infty$-quasi-equivalent wrapped Fukaya categories, invariant under Liouville homotopy.

## Depends on

- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [The exact Fukaya $A_\infty$-category and Stasheff relations](exact-fukaya-category-and-a-infinity-relations.md)
- [Floer data on a wrapped disk](floer-data-on-a-wrapped-disk.md)

## Proof depends on

- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [The exact Fukaya $A_\infty$-category and Stasheff relations](exact-fukaya-category-and-a-infinity-relations.md)
- [Conformal consistency of wrapped disk Floer data](conformal-consistency-of-wrapped-disk-floer-data.md)
- [Popsicle operations on the wrapped Floer telescope](popsicle-operations-on-the-wrapped-floer-telescope.md)

## Expansion


An expansion of the wrapped Fukaya $A_\infty$-category breaks into:

- **Liouville rescaling and sub-closed $1$-forms on $\overline{\mathcal R}^{d+1}$ (Abouzaid 2010 §3):** choosing universal sub-closed $1$-forms $\beta_S$ with $d\beta_S \le 0$ and weight-balancing via $(\psi^{\rho})^*$ so gluing preserves the perturbed Cauchy–Riemann equation without losing the integrated maximum principle;
- **Moduli spaces of popsicles (Abouzaid–Seidel 2010 §2–3) or localization at continuation maps (Ganatra–Pardon–Shende 2020 §3):** constructing the alternative chain models and proving their $A_\infty$-relations;
- **Transversality, compactness, and coherent signs:** establishing regularity and Gromov compactness inside the compact sets provided by the integrated maximum principle, and proving $A_\infty$ quasi-equivalence between the models and under Liouville homotopies.

In the quadratic model, [Floer data on a wrapped disk](floer-data-on-a-wrapped-disk.md) give the closed-form weight balance and the quadratic normalization at each end. [Conformal consistency](conformal-consistency-of-wrapped-disk-floer-data.md) specifies how to rescale and glue these data at nodes. The [popsicle telescope operations](popsicle-operations-on-the-wrapped-floer-telescope.md) give a separate chain-level construction for a single brane. The remaining steps include regularity, compactness, and coherent orientations for general brane sequences, the full inclusion of the compact category, the localization construction, and the proofs of model comparison and Liouville-homotopy invariance.

## Sources

- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, §3–4, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §3, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- S. Ganatra, J. Pardon, and V. Shende, *Covariantly functorial wrapped Floer theory on Liouville sectors*, Publ. Math. Inst. Hautes Études Sci. 131 (2020), 73–200, §3, [doi:10.1007/s10240-019-00112-x](https://doi.org/10.1007/s10240-019-00112-x).
