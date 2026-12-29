/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.SeriesIdentifiability
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Analysis.Calculus.Jacobian

/-!
# Exhaustive series summaries and the identifiability tableau

`SystemsBiology.InputAffineModel.taylor_tests` proves the finite Taylor tests. Here the
full Taylor sequence concerns a fixed input with analytic observations. The generating
series instead compares responses across all smooth inputs. Neither finite test asserts
that a particular truncation must distinguish all distinguishable parameters.

## References

* [O.-T. Chis, J. R. Banga and E. Balsa-Canto, *Structural Identifiability of Systems Biology
  Models: A Critical Comparison of Methods* (Methods, pp. 2–3)][chis2011structural].
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace SystemsBiology.InputAffineModel

variable {n m p q : ℕ} (M : InputAffineModel n m p q)

/-- **Taylor summary for analytic observations.** Fix a smooth input `u` and two parameters
in `Θ`. Suppose each response at either parameter is analytic on its observation interval,
including one-sided analyticity at the endpoints. Equality of responses on every common
interval is equivalent to matching all their right derivatives at zero, including order zero.
The analyticity used for reconstruction is explicit, not inferred from smoothness of `u`.

Source: [Chis, Banga and Balsa-Canto (pp. 2–3, Taylor series approach,
Eqs. (6)–(7))][chis2011structural]. -/
theorem_wanted sameResponse_iff_forall_sameTaylorThrough
    (u : {u : ℝ → Fin m → ℝ // ContDiff ℝ ∞ u}) (θ θ' : M.Θ)
    (hθ : ∀ T y, M.IsResponse u θ T y → AnalyticOn ℝ y (Icc 0 T))
    (hθ' : ∀ T y, M.IsResponse u θ' T y → AnalyticOn ℝ y (Icc 0 T)) :
    M.SameResponse u θ θ' ↔ ∀ K, M.SameTaylorThrough u K θ θ'

/-- **Generating series as an exhaustive summary at `θ ∈ Θ`.** A competitor in `Θ` has the
same responses on every common interval for every smooth input exactly when the two full
families of iterated Lie derivatives at their respective initial states agree, including
the empty word. Consequently global identifiability is equivalent to uniqueness in this
coefficient fiber, and local identifiability to uniqueness in the fiber near `θ`. These
conditions are pointwise, not assertions about almost every parameter.

Source: [Chis, Banga and Balsa-Canto (pp. 2–3, Eqs. (2), (3), (5) and Generating series
approach, Eq. (9) and the paragraph following it)][chis2011structural]. -/
theorem_wanted generatingSeries_exhaustive (θ : M.Θ) :
    (∀ θ' : M.Θ, (∀ u, M.SameResponse u θ θ') ↔ M.generatingCoeff θ' = M.generatingCoeff θ) ∧
    (M.GloballyIdentifiableAt θ ↔
      ∀ θ' : M.Θ, M.generatingCoeff θ' = M.generatingCoeff θ → θ' = θ) ∧
    (M.LocallyIdentifiableAt θ ↔
      ∀ᶠ θ' : M.Θ in 𝓝 θ, M.generatingCoeff θ' = M.generatingCoeff θ → θ' = θ)

/-- **Finite generating-series and rank tests.** Select `r` word and output-component pairs.
If `θ ∈ Θ` is the only parameter in `Θ` with those coefficient values, it is globally
identifiable. If the `r × q` Jacobian of those coefficients at `θ` has rank `q`, then `θ`
is locally identifiable. The rank is that of the numerical Jacobian, not of its nonzero
pattern. For an empty selection the rank condition requires `q = 0`.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eq. (5); p. 3, Generating series approach
following Eq. (9), and Identifiability tableaus, first three paragraphs)][chis2011structural]. -/
theorem_wanted generatingSeries_tests (θ : M.Θ) {r : ℕ}
    (rows : Fin r → List (Option (Fin m)) × Fin p) :
    ((∀ θ' : M.Θ, M.seriesRows rows θ' = M.seriesRows rows θ → θ' = θ) →
      M.GloballyIdentifiableAt θ) ∧
    ((MetaMathlibExt.jacobianMatrix (M.seriesRows rows) θ.val).rank = q →
      M.LocallyIdentifiableAt θ)

end SystemsBiology.InputAffineModel
