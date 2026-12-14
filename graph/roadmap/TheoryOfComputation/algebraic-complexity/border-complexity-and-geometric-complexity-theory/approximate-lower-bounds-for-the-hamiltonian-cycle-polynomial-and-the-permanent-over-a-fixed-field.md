# Approximate lower bounds for the Hamiltonian cycle polynomial and the permanent over a fixed field

On an $m\times m$ array of independent variables $x_{i,j}$, write $H_m=\sum_\sigma\prod_i x_{i,\sigma(i)}$ summing over permutations that are one cycle on the entire index set, and $P_m=\sum_\sigma\prod_i x_{\sigma(i),i}$ summing over all permutations.

For every field $K$ there is $m_0 \in \mathbb{N}$ such that, for every $m \ge m_0$ and every natural $s$: if an exact circuit with at most $s$ gates over the ring $K[\varepsilon, \varepsilon^{-1}]$ (gates as on the [gate-list page](../exact-algebraic-complexity/gate-lists-for-polynomial-families.md), with scalars from this ring) computes a polynomial $Q$ such that, for every monomial, the coefficient of $\varepsilon^i$ in its coefficient in $Q$ is zero for $i < 0$ and the coefficient of $\varepsilon^0$ is the corresponding coefficient of $H_m$ over $K$ (that is, an approximating circuit for $H_m$ whose constants are Laurent polynomials), then

$$s > 2^{(\log_2 m)^{4/3}/1600^2}.$$

The same holds with $P_m$ in place of $H_m$ when $2 \ne 0$ in $K$, with its own $m_0$.

## Depends on

- [Gate-list circuits for polynomial families](../exact-algebraic-complexity/gate-lists-for-polynomial-families.md)

## Proof depends on

- [Truncating Laurent-series constants](truncating-laurent-series-constants.md)

## Expansion

This page becomes ready once:

- Grid completeness of the Hamiltonian cycle polynomials over every field, and of the permanents over every field in which $2 \ne 0$: for every $S$ at least $\kappa$ times the number of incidences, every grid sum whose weights at an incidence are affine in one variable is the value of the family at an $S \times S$ matrix whose entries are affine in one variable each, with $\kappa = 40$ for $H$ ([`Paper.prop_hc_grid`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L18), [`Paper.gridComplete_hc`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L64)) and $\kappa = 3$ for $P$ ([`Paper.prop_grid`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Grids.lean#L23), [`Paper.gridComplete_perm`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Grids.lean#L59)) (proof prerequisite; not yet stated)
- The dichotomy that every field is flat or contracting ([`Paper.thm_alt`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L921), with the cases [`Paper.Flat`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L41) and [`Paper.Contracting`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L45)), where a field is "in the flat case if all finite subsets of all Euclidean spaces, with their metrics, are prices" and "in the contracting case if there are an integer μ ≥ 2 and a real s with 1 ≤ s, s² < μ, such that D(μ) ≤ sD(1) for all prices on Mat_μ(F₂)", with D(r)² "the mean of |a, a+W|² over all matrices a and all matrices W of rank r" (docstring of [`Paper.def_cases`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L48-L56)) (proof prerequisite; not yet stated)
- The approximate lower bound for grid-complete families over flat fields ([`Paper.flat_rate_approx_complete`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L229)), including the few-terms lemma for Laurent coefficients ([`Paper.lem_few_approx`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L60)) (proof prerequisite; not yet stated)
- The approximate lower bound for grid-complete families over contracting fields ([`Paper.contracting_approx_rate`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L241), with [`Paper.thm_allfields_exceeds`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L64)) (proof prerequisite; not yet stated)

## Sources

- Anthropic, [`Paper.approx_rate_closed`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L248-L264) applied to the grid-complete families [`Paper.gridComplete_hc`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L64) and [`Paper.gridComplete_perm`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Grids.lean#L59), whose proof uses `exists_cut_off` through `flat_rate_approximating`, at commit `11b6c7e3c927` of the anthropics/formal-math repository. The proof of `Solution.mainTheoremApprox` uses exactly these applications, through `thm_approx`. The repository's [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md) documents the check: `lake build`, an axiom printout that should name only `propext`, `Classical.choice` and `Quot.sound`, and a Comparator run against [`Challenge.lean`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean) re-checked by a second kernel.
