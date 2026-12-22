/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching

/-!
# Backward equations of the drug-sanctuary model

For the population process of `Domains.Biology.CancerGenomics.DrugSanctuaryBranching`,
`isBackwardSolution_generatingFunction` states that the generating functions `F_k(X; t)` of the
lineages of one cell solve the backward equations from `x` on `[0, ∞)`, for parameters in the
ranges of `Params.IsValid` and dummy variables `x ∈ [0, 1]⁴`.

The branching property `populationGF_eq_prod` is proved in
`Domains.Biology.CancerGenomics.DrugSanctuaryBranchingPopulationGFEqProd`.

The initial condition `F_k(X; 0) = x_k` is proved as
`Domains.Biology.CancerGenomics.DrugSanctuaryBranching.generatingFunction_zero`.

## References

* F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate
  the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142,
  <https://doi.org/10.1371/journal.pcbi.1004142>: Materials and Methods, Eq. (4), and S1 Text,
  section "Analysis", Eqs. (2)-(4) and (6).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

open Set
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching

/-- **Backward equations of the drug-sanctuary branching process.** For parameters in the
ranges of `Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`,
`m > 0`, `0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`, the generating
functions `t ↦ (F_k(X; t))_k` of the lineages of one cell solve the backward equations from `x`
on `[0, ∞)`: they equal `x` at `t = 0`, are continuous on `[0, ∞)` and have right derivative
`backwardField P (F t)` at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4) and the initial
condition `F_{ij}(X; 0) = x_{ij}`; S1 Text, section "Analysis", Eqs. (2)-(4). -/
public theorem_wanted isBackwardSolution_generatingFunction (P : Params) (hP : P.IsValid)
    (x : CellType → ℝ) (hx : x ∈ Icc 0 1) :
    IsBackwardSolution P x (fun t k => generatingFunction P hP x k t)

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
