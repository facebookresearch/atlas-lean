/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SubdiffusiveTumour

/-!
# Well-posedness of time-fractional mechanically coupled tumour growth

The complete well-posedness statement of Fritz, Kuttler, Rajendran, Wohlmuth and Scarabosio,
Theorem 1, for the weak model of `Domains.Biology.PopulationDynamics.SubdiffusiveTumour`.
This module states a target, not a Lean proof of existence, the energy bound or uniqueness.

## References

* M. Fritz, C. Kuttler, M. L. Rajendran, B. Wohlmuth and L. Scarabosio,
  "On a subdiffusive tumour growth model with fractional time derivative", IMA Journal of
  Applied Mathematics (2021), <https://doi.org/10.1093/imamat/hxab009>. Numbering follows
  arXiv:2006.10670v2, Section 4, Definition 1, Theorem 1 and equations (4.1)-(4.2).
-/

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.SubdiffusiveTumourWanted

open Domains.Biology.PopulationDynamics.SubdiffusiveTumour
open scoped ENNReal NNReal

/-- **Well-posedness of the time-fractional mechanically coupled tumour growth model.**
For a bounded connected Lipschitz planar domain `Ω`, measurable mixed Dirichlet boundary
pieces `Γu`, `Γψ ⊆ ∂Ω` of positive arc length, a time horizon `T > 0`, fractional order
`0 < α < 1`, shear modulus `G > 0`, Poisson ratio `0 < ν < 1/2`, positive coupling `λ`,
four positive uptake rates and positive chemotherapy degradation rate `Nχ`, assume (A2),
(A3) and (A5) (`Model.Assumptions`). The uptake functions are jointly continuous on `ℝ²`
with `0 ≤ f ≤ Cf`, `0 ≤ g ≤ Cg` and `Cf,Cg > 0`. All three mobilities are continuous on `Ω`
with values in `[M₀,Mmax]` for positive bounds, and `c > λ²(1 - 2ν)/(2Gν)`.
For every initial datum and volume/boundary source satisfying
(A1) and (A4) (`Data.Admissible`), there is a weak solution of the five equations with
the fractional initial trace, nutrient/chemotherapy initial traces and all mixed boundary
conditions of Definition 1 (`Model.IsWeakSolution`).

One positive constant, depending on the model and not on the initial data or sources,
bounds the sum of the five squared norms in (4.2) by the initial-data, volume-source and
boundary-flux squared norms plus the uptake bounds `Cf + Cg`. When the uptake functions
are globally Lipschitz, any two weak solutions agree in all five fields almost everywhere
on `(0,T) × Ω`.

The source writes `ν < 1/2` in Section 2; positivity is explicit here because (A5) divides
by `ν` and the energy estimate absorbs the mixed strain term using `Gν/(1 - 2ν)`.
Dirichlet nutrient and chemotherapy data have been lifted to zero as in the paragraph
before Remark 2. No positivity of arbitrary signed initial data or pointwise initial
condition on the rough tumour field is asserted.

Source: Fritz et al., arXiv:2006.10670v2, Definition 1, Theorem 1, (4.1)-(4.2), with the
standing conditions of Section 2; published version, doi:10.1093/imamat/hxab009. -/
theorem_wanted wellPosedness (P : Model) (hP : P.Assumptions) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Data, D.Admissible P →
      (∃ s : State, P.IsWeakSolution D s ∧
        P.energySize s ≤ ENNReal.ofReal C *
          (D.size P + ENNReal.ofReal P.Cf + ENNReal.ofReal P.Cg)) ∧
      ((∃ Lf Lg : ℝ≥0, 0 < Lf ∧ 0 < Lg ∧
        LipschitzWith Lf (fun z : ℝ × ℝ => P.f z.1 z.2) ∧
        LipschitzWith Lg (fun z : ℝ × ℝ => P.g z.1 z.2)) →
        ∀ s r : State, P.IsWeakSolution D s → P.IsWeakSolution D r → P.SameState s r)

end WantedExt.Biology.PopulationDynamics.SubdiffusiveTumourWanted
