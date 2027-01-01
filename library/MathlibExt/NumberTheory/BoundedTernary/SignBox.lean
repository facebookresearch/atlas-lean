/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignProduct
public import MathlibExt.NumberTheory.BoundedTernary.Unweighted
import MathlibExt.NumberTheory.BoundedTernary.BoxEstimate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# A finite lower bound for a real character L-value

For `0 < s < 1`, let `ψ` be a sign character of level at most `Q ≥ 1`. Take `Y ≥ 1`,
`Y⁴ ≤ X` and `B ≥ X^(1-s)(1 + log X)`. If `Lψ(s) ≥ 0`, convolve `ψ` with the
constant sequence. Otherwise assume there exist sign characters `φ, θ` of levels
at most `Q` with `Lφ(s) = 0` and `θ = ψφ` pointwise on natural numbers. Include both
in the convolution in this case. Both cases give `1 - s ≤ B³ (Lψ(1) + 11 Q Y^(-s))`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.SignCharacter

open Real Finset ArithmeticFunction

variable {ψ φ θ : SignCharacter} {s Q B : ℝ} {X Y : ℕ}

private structure Factor (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop where
  one : f 1 = 1
  bounded : BoundedSums f Q
  small : ∀ m, |f m| ≤ 1

private lemma factor (h : ψ.q ≤ Q) : Factor ψ.seq Q := by
  refine ⟨by rw [seq_apply, value_one], fun m => ?_, fun m => ?_⟩
  · simp only [seq_apply]
    exact (ψ.bounded m).trans h
  · rw [seq_apply]
    exact ψ.abs_value _

private lemma identity (h : 1 ≤ Q) : Factor 1 Q := by
  refine ⟨by simp, fun m => ?_, fun m => ?_⟩
  · by_cases hm : 1 ≤ m
    · simpa [ArithmeticFunction.one_apply, hm] using h
    · simp [show m = 0 by omega]
      linarith
  · simp [ArithmeticFunction.one_apply]
    split <;> simp

private lemma Factor.bound {f : ArithmeticFunction ℝ} (hf : Factor f Q)
    (hY : 0 < Y) (hX : Y ≤ X) (hu : s ≤ 1)
    (hB : (X : ℝ) ^ (1 - s) * (1 + Real.log X) ≤ B) : |series f s Y| ≤ B :=
  (abs_series_le_mass f s Y).trans ((mass_mono f s hX).trans
    ((mass_harmonic f hf.small hu (hY.trans_le hX)).trans hB))

private lemma truncation (h : ψ.q ≤ Q) (hs : 0 < s)
    (hy : 0 < Y) {u : ℝ} (hu' : s ≤ u) :
    |ψ.L u - series ψ.seq u Y| ≤ 2 * Q * (Y : ℝ) ^ (-s) := by
  have hq : 0 < Q := (Nat.cast_pos.mpr ψ.pos).trans_le h
  have h' := ψ.remainder (Q := Q) (fun m => (ψ.bounded m).trans h) (hs.trans_le hu') Y
  have he : series ψ.seq u Y = series ψ.value u Y := by simp only [series, seq_apply]
  rw [he]
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hy' : 1 ≤ (Y : ℝ) := by exact_mod_cast hy
  exact (rpow_le_rpow_of_nonpos (by positivity) (by gcongr; omega) (by linarith :
    -u ≤ 0)).trans (rpow_le_rpow_of_exponent_le hy' (by linarith))

private lemma choose_factors (hq : 1 ≤ Q) (hψ : ψ.q ≤ Q)
    (hs : 0 < s) (hu : s < 1) (hy : 0 < Y) (hx : Y ≤ X) (hb : 1 ≤ B)
    (hB : (X : ℝ) ^ (1 - s) * (1 + Real.log X) ≤ B)
    (ha : 0 ≤ ψ.L s ∨ ∃ φ θ : SignCharacter,
      φ.q ≤ Q ∧ θ.q ≤ Q ∧ φ.L s = 0 ∧ ∀ m, θ.value m = ψ.value m * φ.value m) :
    ∃ g h : ArithmeticFunction ℝ, Factor g Q ∧ Factor h Q ∧
      (∀ m, 0 ≤ (ψ.coeff * g * h) m) ∧
      -(2 * Q * (Y : ℝ) ^ (-s) * B ^ 2) ≤ series ψ.seq s Y * series g s Y * series h s Y := by
  have he : 0 ≤ 2 * Q * (Y : ℝ) ^ (-s) := by positivity
  rcases ha with h | ⟨φ, θ, hφ, hθ, hz, hp⟩
  · refine ⟨1, 1, identity hq, identity hq, by simpa using ψ.coeff_nonneg, ?_⟩
    have h₁ : series (1 : ArithmeticFunction ℝ) s Y = 1 := by
      simp [series, ArithmeticFunction.one_apply, ite_mul, hy.ne']
    rw [h₁, mul_one, mul_one]
    have h₂ := (le_abs_self _).trans (truncation hψ hs hy le_rfl)
    linarith [le_mul_of_one_le_right he (one_le_pow₀ hb (n := 2))]
  · refine ⟨φ.seq, θ.seq, factor hφ, factor hθ, ψ.four_nonneg φ θ hp, ?_⟩
    have hφ' := truncation hφ hs hy le_rfl
    rw [hz, zero_sub, abs_neg] at hφ'
    have hψ' := (factor hψ).bound hy hx hu.le hB
    have hθ' := (factor hθ).bound hy hx hu.le hB
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hψ' hφ' (abs_nonneg _) (by positivity))
      hθ' (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma lower {g h : ArithmeticFunction ℝ} (hg : Factor g Q) (hh : Factor h Q)
    (hp : ∀ m, 0 ≤ (ψ.coeff * g * h) m) (hx : 0 < X) (s : ℝ) :
    1 ≤ series (ψ.coeff * g * h : ArithmeticFunction ℝ) s X := by
  have h := single_le_sum (s := Icc 1 X)
    (f := fun m => (ψ.coeff * g * h) m * (m : ℝ) ^ (-s))
    (fun i _ => mul_nonneg (hp i) (by positivity)) (mem_Icc.mpr ⟨le_rfl, hx⟩)
  simpa only [series, mul_apply_one, ψ.coeff_mul.1, hg.one, hh.one, Nat.cast_one, one_rpow,
    one_mul] using h

/-- Let `ψ` be a sign character of level at most `Q ≥ 1`, and let `0 < s < 1`.
Assume `Lψ(s) ≥ 0`, or suppose a sign character `φ` vanishes at `s` in the sense
that `Lφ(s) = 0` and the pointwise product is a sign character `θ`, both of level
at most `Q`. For `1 ≤ Y`, `Y⁴ ≤ X`, and `B ≥ X^(1 - s)(1+log X)`, one has
`1 - s ≤ B³ (Lψ(1) + 11 Q Y^(-s))`. -/
public theorem finite_lower (hq : 1 ≤ Q) (hψ : ψ.q ≤ Q)
    (hs : 0 < s) (hu : s < 1) (hy : 0 < Y) (hx : Y ^ 4 ≤ X)
    (hB : (X : ℝ) ^ (1 - s) * (1 + Real.log X) ≤ B)
    (ha : 0 ≤ ψ.L s ∨ ∃ φ θ : SignCharacter,
      φ.q ≤ Q ∧ θ.q ≤ Q ∧ φ.L s = 0 ∧ ∀ m, θ.value m = ψ.value m * φ.value m) :
    1 - s ≤ B ^ 3 * (ψ.L 1 + 11 * Q * (Y : ℝ) ^ (-s)) := by
  have hxy : Y ≤ X := (Nat.le_self_pow (by decide : 4 ≠ 0) Y).trans hx
  have hx₀ : 0 < X := hy.trans_le hxy
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hx₀
  have hlog := Real.log_nonneg hx₁
  have hw := one_le_rpow hx₁ (sub_nonneg.mpr hu.le)
  have h₁ : (X : ℝ) ^ (1 - s) ≤ B :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1 + Real.log X)).trans hB
  have hb := hw.trans h₁
  obtain ⟨g, h, hg, hh, hp, ht⟩ := choose_factors hq hψ hs hu hy hxy hb hB ha
  have hm (f : ArithmeticFunction ℝ) (hf : ∀ i, |f i| ≤ 1) : mass f s X ≤ B :=
    (mass_harmonic _ hf hu.le hx₀).trans hB
  have mz : mass (↑zeta : ArithmeticFunction ℝ) s X ≤ B := by
    apply hm
    intro m
    by_cases hm : m = 0 <;> simp [hm, zeta_apply]
  have hf := factor hψ
  have hmain := box_estimate hs.le hu hy hx hq hf.bounded hg.bounded hh.bounded
    (hm _ hf.small) (hm _ hg.small) (hm _ hh.small) mz (lower hg hh hp hx₀ s)
  have hlog' : (X : ℝ) ^ (1-(1 : ℝ)) * (1 + Real.log X) ≤ B := by
    rw [sub_self, rpow_zero]
    exact (mul_le_mul_of_nonneg_right hw (by linarith)).trans hB
  have hL : |series ψ.seq 1 Y| ≤ ψ.L 1 + 2 * Q * (Y : ℝ) ^ (-s) := by
    have ht := truncation hψ hs hy hu.le
    rw [abs_sub_comm] at ht
    linarith [abs_sub_abs_le_abs_sub (series ψ.seq 1 Y) (ψ.L 1), abs_of_pos ψ.L_one_pos]
  have htop : (X : ℝ) ^ (1 - s) * (series ψ.seq 1 Y * series g 1 Y * series h 1 Y) ≤
      B ^ 3 * (ψ.L 1 + 2 * Q * (Y : ℝ) ^ (-s)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (X : ℝ) ^ (1 - s))]
    have h₀ := ψ.L_one_pos
    exact (mul_le_mul h₁ (mul_le_mul (mul_le_mul hL (hg.bound hy hxy le_rfl hlog')
      (abs_nonneg _) (by positivity)) (hh.bound hy hxy le_rfl hlog') (abs_nonneg _)
        (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨hd, hd'⟩ := discrepancy_bounds hs.le hu hx₀
  have hbot := mul_le_mul_of_nonpos_left ht hd'
  have h₀ : 0 ≤ 2 * Q * (Y : ℝ) ^ (-s) * B ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hd h₀, mul_le_mul_of_nonneg_left h₀
    (sub_nonneg.mpr hb)]

end MathlibExt.NumberTheory.BoundedTernary.SignCharacter
