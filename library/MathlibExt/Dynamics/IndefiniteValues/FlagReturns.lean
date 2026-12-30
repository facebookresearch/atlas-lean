/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.OrbitClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integral returns in a triangular subgroup

If a shear return close to the identity preserves the last-coordinate plane
and its pulled-back form lies in the pencil, it is upper triangular. An
integral trace forces its diagonal entries to equal one. For sufficiently
large return time the square of the integral displacement then produces a
nonzero null column.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- No nonzero integer column is null for the standard form in this frame. -/
def NoNull (y : M3) : Prop := ∀ z : Z3, quadForm (gram y) (realCol z) = 0 → z = 0

/-- The two entries testing whether a matrix maps the last-coordinate plane
into itself vanish. -/
def Flag (k : M3) : Prop := k 2 0 = 0 ∧ k 2 1 = 0

private theorem int_trace {y g γ : M3} (hy : y.det ≠ 0) (hγ : Change γ)
    (h : g * y = y * γ) (hl : 2 < g.trace) (hu : g.trace < 4) : g.trace = 3 := by
  have he : g.trace = γ.trace := by
    calc
      _ = (g * y * y⁻¹).trace := by
        rw [mul_assoc, Matrix.mul_nonsing_inv y (isUnit_iff_ne_zero.mpr hy), mul_one]
      _ = _ := by
        rw [h, Matrix.trace_mul_comm, ← mul_assoc,
          Matrix.nonsing_inv_mul y (isUnit_iff_ne_zero.mpr hy), one_mul]
  obtain ⟨a, -, rfl⟩ := hγ
  have he' : g.trace = (a.trace : ℝ) := by simp [he, Matrix.trace_fin_three]
  rw [he'] at hl hu ⊢
  have hl' : 2 < a.trace := by exact_mod_cast hl
  have hu' : a.trace < 4 := by exact_mod_cast hu
  exact_mod_cast (by omega : a.trace = 3)

private theorem zero_of_null_image {y g γ : M3} (hy : y.det ≠ 0) (hn : NoNull y)
    (hγ : Change γ) (he : g * y = y * γ) (h : ∀ v, quadForm J (((g - 1) ^ 2).mulVec v) = 0) :
    (g - 1) ^ 2 = 0 := by
  have he' : (g - 1) ^ 2 * y = y * (γ - 1) ^ 2 := by
    have hi : (g - 1) * y = y * (γ - 1) := by rw [sub_mul, he, mul_sub, one_mul, mul_one]
    rw [sq, mul_assoc, hi, ← mul_assoc, hi, mul_assoc, sq]
  obtain ⟨a, -, rfl⟩ := hγ
  let b := (a - 1) ^ 2
  have hb : y * (Int.castRingHom ℝ).mapMatrix b = (g - 1) ^ 2 * y := by
    rw [he', show b = (a - 1) ^ 2 from rfl, map_pow, map_sub, map_one]
  have hc (j : Fin 3) : y.mulVec (realCol (b.col j)) = ((g - 1) ^ 2).mulVec (y.col j) := by
    have eq := congrArg (fun m : M3 => m.col j) hb
    simp only [Matrix.col_mul_eq_mulVec_col] at eq
    exact eq
  have hz (j : Fin 3) : b.col j = 0 := by
    apply hn
    rw [gram, quadForm_congr, hc]
    exact h _
  have hb0 : b = 0 := by ext i j; exact congrFun (hz j) i
  rw [hb0, map_zero, mul_zero] at hb
  have hm := congrArg (· * y⁻¹) hb.symm
  rwa [mul_assoc, Matrix.mul_nonsing_inv y (isUnit_iff_ne_zero.mpr hy), mul_one, zero_mul] at hm

private theorem nonzero_shift {y g γ : M3} (hy : y.det ≠ 0) (hn : NoNull y)
    (hγ : Change γ) (he : g * y = y * γ) {s r : ℝ} (hs : s ≠ 0)
    (hg : g = !![1, s, r; 0, 1, s; 0, 0, 1]) : False := by
  have hsq : (g - 1) ^ 2 = (!![0,0,s ^ 2; 0,0,0; 0,0,0] : M3) := by
    rw [hg, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, sq]
  have hh := zero_of_null_image hy hn hγ he (by
    intro v
    rw [hsq, standard_value]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  rw [hsq] at hh
  exact (pow_ne_zero 2 hs) (congrArg (fun m : M3 => m 0 2) hh)

private theorem triangular {k : M3} {b : ℝ} (hf : Flag k)
    (hp : gram k = pencil b) (hpos : 0 < k 1 1) :
    k 1 0 = 0 ∧ k 0 0 * k 2 2 = 1 ∧ k 1 1 = 1 ∧ k 0 1 * k 2 2 = k 1 2 := by
  have h (i j) := congrArg (fun m : M3 => m i j) hp
  have h₀ := h 0 0
  have h₁ := h 1 1
  have h₂ := h 0 2
  have h₃ := h 1 2
  simp only [gram, pull, J, pencil, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, hf.1, Matrix.cons_val, zero_mul, add_zero,
    mul_zero, mul_neg, mul_one, zero_add, neg_mul, neg_eq_zero, mul_eq_zero, or_self, hf.2,
    neg_inj] at h₀ h₁ h₂ h₃
  have ha : k 1 0 = 0 := by nlinarith
  have hb : k 1 1 = 1 := by nlinarith
  exact ⟨ha, by nlinarith [congrArg (· * k 1 2) ha], hb,
    by nlinarith [congrArg (· * k 1 2) hb]⟩

/-- If an invertible frame has no nonzero integer null column, a return at
time at least one with trace in `(2,4)`, positive middle diagonal entry,
`(1,2)` entry below one, and Gram matrix in the pencil cannot preserve the
last-coordinate plane. The return uses an integral change on the right. -/
theorem no_flag_return {y k γ : M3} {b t : ℝ} (hy : y.det ≠ 0) (hn : NoNull y)
    (ht : 1 ≤ t) (hγ : Change γ) (he : k * y = shear t * y * γ)
    (hp : gram k = pencil b) (hl : 2 < k.trace) (hu : k.trace < 4)
    (hpos : 0 < k 1 1) (hs : k 1 2 < 1) : ¬ Flag k := by
  intro hf
  obtain ⟨h10, h02, h11, h12⟩ := triangular hf hp hpos
  let g := shear (-t) * k
  have hg : g * y = y * γ := by
    dsimp [g]
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, ← shear_add, neg_add_cancel, shear_zero, one_mul]
  have htr : g.trace = k.trace := by
    simp [g, shear, Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      h10, hf.1, hf.2]
  have h := int_trace hy hγ hg (htr.symm ▸ hl) (htr.symm ▸ hu)
  rw [htr, Matrix.trace_fin_three, h11] at h
  have hdiff : (k 0 0 - k 2 2) ^ 2 = 0 := by
    nlinarith [congrArg (fun a : ℝ => a ^ 2) (show k 0 0 + k 2 2 = 2 by linarith)]
  have hsame := sq_eq_zero_iff.mp hdiff
  have h00 : k 0 0 = 1 := by linarith
  have h22 : k 2 2 = 1 := by linarith
  rw [h22, mul_one] at h12
  apply nonzero_shift hy hn hγ hg (s := k 1 2 - t) (r := g 0 2) (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, shear, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h00, h10, h11,
      h12, h22, hf.1, hf.2,
      sub_eq_add_neg]

/-- Let `y` be an invertible frame without nonzero integer null columns in a
minimal shear family with compact representatives. Suppose `gram k` belongs
to the pencil for `k` near one with `k * y` in that family. Every neighborhood
of the identity then contains a return matrix outside the flag, with return
time at least any prescribed real bound. -/
theorem transverse_return {Y : Set M3} (hm : MinimalFamily Flow Y) (hr : Represented Y)
    {y : M3} (hy : y ∈ Y) (hd : y.det ≠ 0) (hn : NoNull y)
    (hp : ∀ᶠ k in nhds (1 : M3), k * y ∈ Y → ∃ b, gram k = pencil b)
    {U : Set M3} (hu : U ∈ nhds 1) (B : ℝ) :
    ∃ (k γ : M3) (t : ℝ), k ∈ U ∧ Change γ ∧ B ≤ t ∧
      k * y = shear t * y * γ ∧ ¬ Flag k := by
  have htr : Continuous (fun k : M3 => k.trace) := continuous_id.matrix_trace
  have hl : ∀ᶠ k in nhds (1 : M3), 2 < k.trace :=
    (htr.tendsto _).eventually_const_lt (by norm_num [Matrix.trace_fin_three])
  have hh : ∀ᶠ k in nhds (1 : M3), k.trace < 4 :=
    (htr.tendsto _).eventually_lt_const (by norm_num [Matrix.trace_fin_three])
  have hpos : ∀ᶠ k in nhds (1 : M3), 0 < k 1 1 :=
    ((show Continuous fun k : M3 => k 1 1 by fun_prop).tendsto _).eventually_const_lt (by simp)
  have hs : ∀ᶠ k in nhds (1 : M3), k 1 2 < 1 :=
    ((show Continuous fun k : M3 => k 1 2 by fun_prop).tendsto _).eventually_lt_const (by simp)
  have hc : Filter.Tendsto (fun f => f * y⁻¹) (nhds y) (nhds 1) := by
    have h := (show Continuous (fun f => f * y⁻¹) by fun_prop).tendsto y
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)] at h
  obtain ⟨t, γ, htb, hγ, hu', hp', hl', hh', hpos', hs'⟩ := shear_return hm hr hy
    (hc (Filter.inter_mem hu (hp.and (hl.and (hh.and (hpos.and hs)))))) (max B 1)
  let k := shear t * y * γ * y⁻¹
  have he : k * y = shear t * y * γ := by
    dsimp [k]
    rw [mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), mul_one]
  have hmem : k * y ∈ Y := he.symm ▸ hm.right (hm.left ⟨t, rfl⟩ hy) hγ
  obtain ⟨b, hb⟩ := hp' hmem
  exact ⟨k, γ, t, hu', hγ, (le_max_left _ _).trans htb, he, no_flag_return hd hn
    ((le_max_right _ _).trans htb) hγ he hb hl' hh' hpos' hs'⟩

end MathlibExt.Dynamics.IndefiniteValues
