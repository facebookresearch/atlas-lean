/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rescaling a ternary shear

The lower right entry of a sheared symmetric matrix has degree at most
four in time. For perturbations of `J` tending to zero and preserving its
determinant, a constant polynomial means only that entry can be nonzero.
If each polynomial is nonconstant, rescaling time and taking a subsequence
gives a limit supported on that entry, with nonconstant polynomial value.
-/

@[expose] public noncomputable section

open Filter Topology Matrix Polynomial

namespace MathlibExt.NumberTheory.TernaryShear

/-- Real matrices acting on ternary columns. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Upper triangular unipotent matrices with first superdiagonal `t`. -/
def U (t : ℝ) : Mat := !![1, t, t ^ 2 / 2; 0, 1, t; 0, 0, 1]

/-- A symmetric matrix specified by its upper triangle in row order. -/
def sym (a b c d e f : ℝ) : Mat := !![a, b, c; b, d, e; c, e, f]

/-- Matrix of the form twice the product of the outer coordinates minus
the square of the middle coordinate. -/
def J : Mat := sym 0 0 1 (-1) 0 0

/-- The matrix whose only possibly nonzero entry is `f` in the lower right. -/
def E (f : ℝ) : Mat := sym 0 0 0 0 0 f

/-- For symmetric `D`, the four combinations controlling powers of time
of degrees four through one in the sheared lower right entry. -/
def coefficients (D : Mat) : Fin 4 → ℝ :=
  ![D 0 0, D 0 1, D 0 2 + D 1 1, D 1 2]

/-- For `v = coefficients D` with `D` symmetric, the nonconstant terms in
the lower right entry under congruence by `U (-t)`. -/
def drift (v : Fin 4 → ℝ) : ℝ[X] :=
  C (v 0 / 4) * X ^ 4 - C (v 1) * X ^ 3 + C (v 2) * X ^ 2 - C (2 * v 3) * X

/-- For real coefficients `(a, b, c, d)`, the drift polynomial at `s` equals
`a s⁴ / 4 − b s³ + c s² − 2d s`. -/
theorem eval_drift (v : Fin 4 → ℝ) (s : ℝ) :
    (drift v).eval s = v 0 / 4 * s ^ 4 - v 1 * s ^ 3 + v 2 * s ^ 2 - 2 * v 3 * s := by
  simp [drift]

@[simp] private theorem eval_drift_zero (v : Fin 4 → ℝ) : (drift v).eval 0 = 0 := by
  simp [eval_drift]

private theorem zero_of_constant (v : Fin 4 → ℝ)
    (h : ∀ t : ℝ, (drift v).eval t = 0) : v = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  simp only [eval_drift] at h₁ h₂ h₃ h₄
  funext i
  fin_cases i
  · change v 0 = 0
    linarith
  · change v 1 = 0
    linarith
  · change v 2 = 0
    linarith
  · change v 3 = 0
    linarith

private theorem degree_drift {v : Fin 4 → ℝ} (h : v ≠ 0) : 0 < (drift v).degree := by
  by_contra! hn
  have hc := eq_C_of_degree_le_zero hn
  rw [coeff_zero_eq_eval_zero, eval_drift_zero, map_zero] at hc
  exact h (zero_of_constant _ (fun t => by rw [hc, eval_zero]))

private theorem recover {D : Mat} (h : D.IsSymm) :
    D = sym (D 0 0) (D 0 1) (D 0 2) (D 1 1) (D 1 2) (D 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h.apply _ _

private theorem no_drift (c f : ℝ) (hd : (J + sym 0 0 c (-c) 0 f).det = J.det) : c = 0 := by
  have hh : (1 + c) ^ 3 = (1 : ℝ) ^ 3 := by
    simp [J, sym, Matrix.det_fin_three] at hd
    linarith
  exact add_left_cancel (show 1 + c = 1 + 0 by
    simpa using (Odd.strictMono_pow (by decide : Odd 3)).injective hh)

/-- For a symmetric perturbation preserving the determinant of `J`, vanishing
of all four coefficients leaves just the lower right entry. -/
theorem eq_E_of_coefficients_eq_zero {D : Mat} (h : D.IsSymm)
    (hd : (J + D).det = J.det) (hz : coefficients D = 0) : D = E (D 2 2) := by
  have ha : D 0 0 = 0 := congrFun hz 0
  have hb : D 0 1 = 0 := congrFun hz 1
  have hc : D 0 2 + D 1 1 = 0 := congrFun hz 2
  have he : D 1 2 = 0 := congrFun hz 3
  have hr := recover h
  rw [ha, hb, he, show D 1 1 = -D 0 2 by linarith] at hr
  rw [hr] at hd
  have h0 := no_drift _ _ hd
  rw [h0, neg_zero] at hr
  exact hr

private def weight (i : Fin 4) : ℕ := 4 - i.val

private theorem weight_ne_zero (i : Fin 4) : weight i ≠ 0 := by
  unfold weight
  omega

private def root (v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  |v i| ^ ((weight i : ℝ)⁻¹)

private def scale (v : Fin 4 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (root v)

private def unit (v : Fin 4 → ℝ) (i : Fin 4) : ℝ := v i / scale v ^ weight i

private theorem scale_pos {v : Fin 4 → ℝ} (h : v ≠ 0) : 0 < scale v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi) _)
    (Finset.le_sup' (root v) (Finset.mem_univ i))

private theorem norm_unit {v : Fin 4 → ℝ} (h : v ≠ 0) : ‖unit v‖ = 1 := by
  have hp := scale_pos h
  have hr (i) : root v i ^ weight i = |v i| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (weight_ne_zero _)
  have hu (i) : ‖unit v i‖ = |v i| / scale v ^ weight i := by
    rw [Real.norm_eq_abs, unit, abs_div, abs_pow, abs_of_pos hp]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [hu, div_le_iff₀ (pow_pos hp _), one_mul, ← hr]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.le_sup' (root v) (Finset.mem_univ i)) _
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (root v)
    have he : scale v ^ weight i = |v i| := (congrArg (· ^ weight i) hi).trans (hr i)
    apply le_trans _ (norm_le_pi_norm (unit v) i)
    rw [hu, ← he, div_self (pow_ne_zero _ hp.ne')]

private theorem scale_zero : scale 0 = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (root 0)
  apply hi.trans
  simp only [root, Pi.zero_apply, abs_zero]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (weight_ne_zero i)))

private theorem continuous_scale : Continuous scale := by
  have h (i : Fin 4) : Continuous fun v : Fin 4 → ℝ => root v i :=
    (continuous_apply i).abs.rpow_const fun _ => Or.inr (by positivity)
  have he : scale = Finset.univ.sup' Finset.univ_nonempty (fun i v => root v i) := by
    funext v
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Continuous.finset_sup' Finset.univ_nonempty (fun i _ => h i)

private theorem continuous_coefficients : Continuous coefficients := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [coefficients] <;> fun_prop

private def expanded (v : Fin 4 → ℝ) (c f l s : ℝ) : Mat :=
  sym (v 0 * l ^ 4) ((v 1 - v 0 * s) * l ^ 3) (c + (v 0 * s ^ 2 / 2 - v 1 * s) * l ^ 2)
    ((v 2 + v 0 * s ^ 2 - 2 * v 1 * s) * l ^ 2 - c)
    ((v 3 - s * v 2 + 3 * v 1 * s ^ 2 / 2 - v 0 * s ^ 3 / 2) * l)
    (f - 2 * v 3 * s + v 2 * s ^ 2 - v 1 * s ^ 3 + v 0 * s ^ 4 / 4)

private theorem expand_shear (v : Fin 4 → ℝ) (c f l t : ℝ) :
    (U (-t))ᵀ * sym (v 0 * l ^ 4) (v 1 * l ^ 3) c (v 2 * l ^ 2 - c) (v 3 * l) f * U (-t) =
    expanded v c f l (l * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expanded, U, sym, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem rescale {D : Mat} (h : D.IsSymm) (hn : coefficients D ≠ 0) (t : ℝ) :
    (U (-t))ᵀ * D * U (-t) =
    expanded (unit (coefficients D)) (D 0 2) (D 2 2) (scale (coefficients D))
      (scale (coefficients D) * t) := by
  let v := coefficients D
  have hw (i) : unit v i * scale v ^ weight i = v i :=
    div_mul_cancel₀ _ (pow_ne_zero _ (scale_pos hn).ne')
  have ha : unit v 0 * scale v ^ 4 = D 0 0 := hw 0
  have hb : unit v 1 * scale v ^ 3 = D 0 1 := hw 1
  have hd : unit v 2 * scale v ^ 2 = D 0 2 + D 1 1 := hw 2
  have he : unit v 3 * scale v = D 1 2 := by simpa only [show weight 3 = 1 from rfl, pow_one]
    using (show unit v 3 * scale v ^ weight 3 = D 1 2 from hw 3)
  rw [← expand_shear, ha, hb, hd, he, add_sub_cancel_left, ← recover h]

private theorem expanded_limit {v : ℕ → Fin 4 → ℝ} {c f l t : ℕ → ℝ} {w : Fin 4 → ℝ} {s : ℝ}
    (hv : Tendsto v atTop (𝓝 w)) (hc : Tendsto c atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => expanded (v i) (c i) (f i) (l i) (t i)) atTop
      (𝓝 (E ((drift w).eval s))) := by
  have h : Continuous (fun z : (Fin 4 → ℝ) × ℝ × ℝ × ℝ × ℝ =>
      expanded z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [expanded, sym] <;> fun_prop
  have hw := hv.prodMk_nhds (hc.prodMk_nhds (hf.prodMk_nhds (hl.prodMk_nhds ht)))
  have he : E ((drift w).eval s) = expanded w 0 0 0 s := by
    simp [expanded, eval_drift, E]
    congr 1
    ring
  rw [he]
  exact (h.tendsto _).comp hw

/-- For a symmetric perturbation the lower right entry under congruence by
`U (-t)` changes by the polynomial extracted from that perturbation. -/
theorem shear_entry {D : Mat} (h : D.IsSymm) (t : ℝ) :
    ((U (-t))ᵀ * D * U (-t)) 2 2 = D 2 2 + (drift (coefficients D)).eval t := by
  simp [Matrix.mul_apply, U, Fin.sum_univ_three, eval_drift, coefficients,
    h.apply 0 1, h.apply 0 2, h.apply 1 2]
  ring

/-- If a symmetric perturbation preserves the determinant of `J` and the lower
right entry stays constant throughout the shear, only this entry can be nonzero. -/
theorem eq_E_of_constant {D : Mat} (h : D.IsSymm) (hd : (J + D).det = J.det)
    (hc : ∀ t, ((U (-t))ᵀ * D * U (-t)) 2 2 = D 2 2) : D = E (D 2 2) := by
  apply eq_E_of_coefficients_eq_zero h hd
  apply zero_of_constant
  intro t
  simpa only [shear_entry h, add_eq_left] using hc t

/-- For symmetric perturbations tending to zero, preserving the determinant of
`J` and never supported on the lower right entry alone, there are a subsequence,
positive scales tending to zero, and a single nonconstant polynomial vanishing at
zero. Along the subsequence, whenever scaled times converge to `s`, the sheared
perturbations converge to the lower right matrix with entry the polynomial at `s`. -/
theorem extract {D : ℕ → Mat} (h : Tendsto D atTop (𝓝 0)) (hs : ∀ i, (D i).IsSymm)
    (hd : ∀ i, (J + D i).det = J.det) (hn : ∀ i, D i ≠ E (D i 2 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l : ℕ → ℝ, (∀ i, 0 < l i) ∧ Tendsto l atTop (𝓝 0) ∧
      ∃ p : ℝ[X], 0 < p.degree ∧ p.eval 0 = 0 ∧
        ∀ (s : ℝ) (t : ℕ → ℝ), Tendsto (fun i => l i * t i) atTop (𝓝 s) →
          Tendsto (fun i => (U (-t i))ᵀ * D (φ i) * U (-t i)) atTop (𝓝 (E (p.eval s))) := by
  let v := fun i => coefficients (D i)
  have hv (i) : v i ≠ 0 :=
    fun he => hn i (eq_E_of_coefficients_eq_zero (hs i) (hd i) he)
  have hb (i) : unit (v i) ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_unit (hv i)]
  obtain ⟨w, hw, φ, hφ, hu⟩ := (isCompact_sphere (0 : Fin 4 → ℝ) 1).tendsto_subseq hb
  have hw' : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hz : coefficients 0 = 0 := by
    ext i
    fin_cases i <;> simp [coefficients]
  have hl : Tendsto (fun i => scale (v (φ i))) atTop (𝓝 0) := by
    have ht := ((continuous_scale.comp continuous_coefficients).tendsto 0).comp
      (h.comp hφ.tendsto_atTop)
    rw [Function.comp_apply, hz, scale_zero] at ht
    exact ht
  refine ⟨φ, hφ, _, fun i => scale_pos (hv (φ i)), hl, drift w, degree_drift hw',
    eval_drift_zero _, ?_⟩
  intro s t ht
  have hc (i j : Fin 3) : Tendsto (fun n => D (φ n) i j) atTop (𝓝 0) :=
    ((continuous_id (X := Mat)).matrix_elem i j |>.tendsto 0).comp (h.comp hφ.tendsto_atTop)
  simp only [rescale (hs _) (hv _)]
  exact expanded_limit hu (hc 0 2) (hc 2 2) hl ht

end MathlibExt.NumberTheory.TernaryShear
