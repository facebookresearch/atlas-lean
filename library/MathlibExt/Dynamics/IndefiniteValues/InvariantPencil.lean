/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TernaryForms
public import MathlibExt.Dynamics.IndefiniteValues.QuarticRescaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Limits of forms under divergent shears

For a symmetric form, four quantities control the change in the bottom-right
entry under shear. Normalize them with weights four down to one. As the
original matrices approach `J` and the inverse scale tends to zero, the
rescaled formula gives the pencil member with parameter `drift w s` for
limiting normalized coefficients `w` and limiting time ratio `s`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private def coeffs (A : M3) : Fin 4 → ℝ := ![A 0 0, A 0 1, A 0 2 + A 1 1, A 1 2]

private theorem coeffs_ne_zero {A : M3} (hs : A.IsSymm) (hd : A.det = 1)
    (h : A ≠ pencil (A 2 2)) : coeffs A ≠ 0 := by
  intro he
  apply h
  exact eq_pencil hs hd (congrFun he 0) (congrFun he 1) (congrFun he 2) (congrFun he 3)

private def scaled (w : Fin 4 → ℝ) (u z r s : ℝ) : M3 :=
  let a := w 0 * u ^ 4
  let b := (w 0 * s + w 1) * u ^ 3
  let c := z + (w 0 * s ^ 2 / 2 + w 1 * s) * u ^ 2
  let d := -z + (w 0 * s ^ 2 + 2 * w 1 * s + w 2) * u ^ 2
  let e := (w 0 * s ^ 3 / 2 + 3 * w 1 * s ^ 2 / 2 + w 2 * s + w 3) * u
  !![a,b,c; b,d,e; c,e,r + drift w s]

private theorem scaled_eq {A : M3} (hs : A.IsSymm) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    scaled (dilate (coeffs A) t) t⁻¹ (A 0 2) (A 2 2) (x / t) = pull A (shear x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaled, drift, dilate, coeffs, pull, Matrix.mul_apply, shear,
      Fin.sum_univ_three, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] <;>
    field_simp <;> ring

private theorem scaled_zero (w : Fin 4 → ℝ) (s : ℝ) :
    scaled w 0 1 0 s = pencil (drift w s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaled, pencil]

private theorem scaled_continuous :
    Continuous fun p : (Fin 4 → ℝ) × ℝ × ℝ × ℝ × ℝ =>
      scaled p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [scaled, drift] <;> fun_prop

private theorem tendsto_coeffs {A : ℕ → M3}
    (hA : Filter.Tendsto A Filter.atTop (nhds J)) :
    Filter.Tendsto (coeffs ∘ A) Filter.atTop (nhds 0) := by
  have hc : Continuous coeffs := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [coeffs] <;> fun_prop
  have hj : coeffs J = 0 := by
    funext i
    fin_cases i <;> simp [coeffs, J, pencil]
  rw [← hj]
  exact (hc.tendsto _).comp hA

/-- Let symmetric determinant-one matrices tend to `J` from outside the pencil.
After passage to a subsequence there are positive scales tending to infinity
and a nonzero real `σ` with the following property. For each `b` with `σb ≥ 0`
there is a real `s` such that any sequence of shear parameters whose ratios
to the scales tend to `s` gives pullbacks tending to `pencil b`. -/
theorem shear_limits {A : ℕ → M3} (hA : Filter.Tendsto A Filter.atTop (nhds J))
    (hs : ∀ n, (A n).IsSymm) (hd : ∀ n, (A n).det = 1)
    (hne : ∀ n, A n ≠ pencil (A n 2 2)) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (σ : ℝ), StrictMono φ ∧ (∀ n, 0 < t n) ∧
      Filter.Tendsto t Filter.atTop Filter.atTop ∧ σ ≠ 0 ∧
      ∀ b : ℝ, 0 ≤ σ * b → ∃ s : ℝ, ∀ x : ℕ → ℝ,
        Filter.Tendsto (fun n => x n / t n) Filter.atTop (nhds s) →
        Filter.Tendsto (fun n => pull (A (φ n)) (shear (x n))) Filter.atTop (nhds (pencil b)) := by
  obtain ⟨φ, t, w, hφ, ht, ht', hw, hw'⟩ :=
    rescale_quartic (tendsto_coeffs hA) (fun n => coeffs_ne_zero (hs n) (hd n) (hne n))
  obtain ⟨σ, hσ, h⟩ := drift_ray hw
  refine ⟨φ, t, σ, hφ, ht, ht', hσ, fun b hb => ?_⟩
  obtain ⟨s, rfl⟩ := h b hb
  refine ⟨s, fun x hx => ?_⟩
  have h1 : Filter.Tendsto (fun n => A (φ n) 0 2) Filter.atTop (nhds 1) :=
    (((hA.comp hφ.tendsto_atTop).apply_nhds 0).apply_nhds 2)
  have h2 : Filter.Tendsto (fun n => A (φ n) 2 2) Filter.atTop (nhds 0) :=
    (((hA.comp hφ.tendsto_atTop).apply_nhds 2).apply_nhds 2)
  rw [← scaled_zero]
  have hc := hw'.prodMk_nhds (ht'.inv_tendsto_atTop.prodMk_nhds
    (h1.prodMk_nhds (h2.prodMk_nhds hx)))
  exact ((scaled_continuous.tendsto _).comp hc).congr fun n => scaled_eq (hs _) (ht n) _

end MathlibExt.Dynamics.IndefiniteValues
