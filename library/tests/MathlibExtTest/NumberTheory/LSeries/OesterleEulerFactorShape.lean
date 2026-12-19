/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerFactorShape

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleEulerFactorShape`. -/

open MetaMathlibExt.OesterleFundamentalIdentity

namespace OesterleEulerFactorShapeTest

#check @eulerFactor_eq_of_eulerFactorCoeff_eq_zero

/-- The constant coefficient is `1`. -/
example (α β α' β' : ℂ) : eulerFactorCoeff α β α' β' 0 = 1 := by
  simp [eulerFactorCoeff]

/-- Under (C2) for all four parameters, the polynomial factor of the second case has
`|a|, |b| ≤ √p`. -/
example {α β α' β' : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hα : ‖α p‖ ≤ √p) (hβ : ‖β p‖ ≤ √p)
    (hα' : ‖α' p‖ ≤ √p) (hβ' : ‖β' p‖ ≤ √p)
    (h : ∀ k, 3 ≤ k → eulerFactorCoeff (α p) (β p) (α' p) (β' p) k = 0) :
    ∃ a b : ℂ, ‖a‖ ≤ √p ∧ ‖b‖ ≤ √p ∧ ∀ s : ℂ, 1 / 2 < s.re →
      eulerFactor α β α' β' p s = eulerFactor (fun _ => a) (fun _ => b) 0 0 p s := by
  obtain ⟨a, b, ha, hb, hs⟩ := (eulerFactor_eq_of_eulerFactorCoeff_eq_zero hp hα' hβ').2 h
  have hbound : ∀ e : ℂ, (e = α p ∨ e = β p ∨ e = 0) → ‖e‖ ≤ √p := by
    rintro e (rfl | rfl | rfl)
    · exact hα
    · exact hβ
    · simp
  exact ⟨a, b, hbound a ha, hbound b hb, hs⟩

end OesterleEulerFactorShapeTest
