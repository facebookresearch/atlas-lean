/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shell
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The phase of two shifted shells

Writing `q(u) = u (u + l)`, multiply the derivative of the phase difference by
`X q(u + e)`. The remaining factor is monotone in `u` for either sign of the shift `e`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Set Complex

/-- Real factor in the derivative of the phase difference, after removing the shifted
quadratic denominator. The parameter `l` is the reciprocal of the shell scale. -/
@[expose] public def shiftFactor (l t s e u : ℝ) : ℝ :=
  s - t * ((u + e) * (u + e + l)) / (u * (u + l))

variable {T X t s e l u : ℝ}

private def slopeFactor (l t e u : ℝ) : ℝ :=
  t * e * (u * (u + e) + (u + l) * (u + e + l)) / (u * (u + l)) ^ 2

private lemma deriv_factor (hl : 0 ≤ l) (hu : 0 < u) :
    HasDerivAt (shiftFactor l t s e) (slopeFactor l t e u) u := by
  have h := hasDerivAt_id' u
  have hn : u * (u + l) ≠ 0 := by positivity
  have h₁ := ((h.add_const e).mul ((h.add_const e).add_const l)).const_mul t
  have h₂ := h.mul (h.add_const l)
  unfold shiftFactor slopeFactor
  convert (h₁.div h₂ hn).const_sub s using 1
  simp only [Pi.mul_apply]
  ring

private lemma lower_slope (hT : 0 < T) (ht : T / 2 ≤ t) (hl : l ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (1 : ℝ) 4) (hv : u + e ∈ Icc (1 : ℝ) 4) :
    T * |e| / 800 ≤ |slopeFactor l t e u| := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  have hv0 : 0 < u + e := zero_lt_one.trans_le hv.1
  have ht0 : 0 < t := by linarith
  have hl0 := hl.1
  have hmax : u * (u + l) ≤ 4 * (4 + 1 : ℝ) :=
    mul_le_mul hu.2 (add_le_add hu.2 hl.2) (by positivity) (by norm_num)
  have hmin := mul_le_mul hu.1 hv.1 zero_le_one hu0.le
  have hm : 1 ≤ u * (u + e) + (u + l) * (u + e + l) := by
    linarith [show 0 ≤ (u + l) * (u + e + l) by positivity]
  rw [slopeFactor, abs_div, abs_mul, abs_mul, abs_of_pos ht0,
    abs_of_pos (zero_lt_one.trans_le hm), abs_of_nonneg (sq_nonneg (u * (u + l))),
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ T * |e| / 800 * (4 * (4 + 1 : ℝ)) ^ 2 := by gcongr
    _ = T / 2 * |e| * 1 := by ring
    _ ≤ _ := by gcongr

/-- If `T > 0`, `t ≥ T/2`, `l ∈ [0,1]` and both `u` and `u + e` lie in `[1,4]`,
then `|shiftFactor l t s e u| ≥ T |e| / 20 - |s - t|` for every `s`. -/
public lemma shiftFactor_separation (hT : 0 < T) (ht : T / 2 ≤ t)
    (hl : l ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (1 : ℝ) 4) (hv : u + e ∈ Icc (1 : ℝ) 4) :
    T * |e| / 20 - |s - t| ≤ |shiftFactor l t s e u| := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  have ht0 : 0 < t := by linarith
  have hl0 := hl.1
  have hm : 2 ≤ u + (u + e) + l := by linarith [hu.1, hv.1]
  have hmax : u * (u + l) ≤ 4 * (4 + 1 : ℝ) :=
    mul_le_mul hu.2 (add_le_add hu.2 hl.2) (by positivity) (by norm_num)
  have he : s - t - shiftFactor l t s e u = t * e * (u + (u + e) + l) / (u * (u + l)) := by
    unfold shiftFactor
    field_simp
    ring
  suffices T * |e| / 20 ≤ |s - t - shiftFactor l t s e u| by
    linarith [abs_sub (s - t) (shiftFactor l t s e u)]
  rw [he, abs_div, abs_mul, abs_mul, abs_of_pos ht0,
    abs_of_pos (by linarith : 0 < u + (u + e) + l),
    abs_of_pos (by positivity : 0 < u * (u + l)), le_div_iff₀ (by positivity)]
  calc
    _ ≤ T * |e| / 20 * (4 * (4 + 1 : ℝ)) := by gcongr
    _ = T / 2 * |e| * 2 := by ring
    _ ≤ _ := by gcongr

/-- Let `T > 0`, `t ≥ T/2` and `l ∈ [0,1]`. Suppose `x` and `x + e` lie in `[1,4]`
for every `x ∈ [a,b]`. For each `s` there is a function `D` giving the derivative of
`shiftFactor l t s e` throughout `[a,b]`. There `D` is continuous, either everywhere
nonnegative or everywhere nonpositive, and satisfies `|D x| ≥ T |e| / 800`. -/
public lemma shiftFactor_derivative {a b : ℝ} (hT : 0 < T) (ht : T / 2 ≤ t) (s : ℝ)
    (hl : l ∈ Icc (0 : ℝ) 1) (hu : ∀ x ∈ Icc a b, x ∈ Icc (1 : ℝ) 4)
    (hv : ∀ x ∈ Icc a b, x + e ∈ Icc (1 : ℝ) 4) :
    ∃ D : ℝ → ℝ, (∀ x ∈ Icc a b, HasDerivAt (shiftFactor l t s e) (D x) x) ∧
      ContinuousOn D (Icc a b) ∧ ((∀ x ∈ Icc a b, 0 ≤ D x) ∨ (∀ x ∈ Icc a b, D x ≤ 0)) ∧
      ∀ x ∈ Icc a b, T * |e| / 800 ≤ |D x| := by
  have hpos (x) (hx : x ∈ Icc a b) : 0 < x := zero_lt_one.trans_le (hu x hx).1
  have hl0 := hl.1
  have ht0 : 0 < t := by linarith
  refine ⟨slopeFactor l t e, fun x hx ↦ deriv_factor hl0 (hpos x hx), ?_, ?_,
    fun x hx ↦ lower_slope hT ht hl (hu x hx) (hv x hx)⟩
  · intro x hx
    have hx0 := hpos x hx
    apply ContinuousAt.continuousWithinAt
    unfold slopeFactor
    fun_prop (disch := positivity)
  · have hnum (x) (hx : x ∈ Icc a b) : 0 ≤ x * (x + e) + (x + l) * (x + e + l) := by
      have := hpos x hx
      have : 0 < x + e := zero_lt_one.trans_le (hv x hx).1
      positivity
    rcases le_total 0 e with he | he
    · exact Or.inl fun x hx ↦ div_nonneg (mul_nonneg (mul_nonneg ht0.le he) (hnum x hx))
        (sq_nonneg _)
    · exact Or.inr fun x hx ↦ div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht0.le he) (hnum x hx))
        (sq_nonneg _)

/-- Unit-modulus oscillatory factor in the overlap of two normalized shells. -/
@[expose] public def shiftWave (X t s e u : ℝ) : ℂ :=
  cexp (↑(t / X * logRatio X⁻¹ u - s / X * logRatio X⁻¹ (u + e)) * I)

/-- For `X > 0`, `u > 0` and `u + e > 0`, the derivative of `shiftWave X t s e` at `u`
is its value times the imaginary unit times
`shiftFactor X⁻¹ t s e u / (X (u + e) (u + e + X⁻¹))`. -/
public lemma hasDerivAt_shiftWave (hX : 0 < X) (hu : 0 < u) (hv : 0 < u + e) :
    HasDerivAt (shiftWave X t s e)
      (shiftWave X t s e u *
        (↑(shiftFactor X⁻¹ t s e u / (X * ((u + e) * (u + e + X⁻¹)))) * I)) u := by
  have hl := inv_pos.mpr hX
  have h₁ := (hasDerivAt_logRatio hl hu).const_mul (t / X)
  have h₂ := ((hasDerivAt_logRatio hl hv).comp u ((hasDerivAt_id' u).add_const e)).const_mul
    (s / X)
  have he : t / X * (-1 / (u * (u + X⁻¹))) -
      s / X * (-1 / ((u + e) * (u + e + X⁻¹)) * 1) =
      shiftFactor X⁻¹ t s e u / (X * ((u + e) * (u + e + X⁻¹))) := by
    unfold shiftFactor
    field_simp
    ring
  have h := (((h₁.sub h₂).ofReal_comp).mul_const I).cexp
  rw [he] at h
  exact h

end MetaMathlibExt.ZetaTwelfthMoment
