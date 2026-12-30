/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.EgyptianLeastStart.UniformLift
import Mathlib.Tactic

/-!
# Scales of the prime cover

Write `T` for the logarithm of the truncation bound. The length multiplier
is `T log log T / (log T)²`. Start the random prime interval just above
`T²`, and end it where the logarithm is about one thousandth of this
multiplier times `log T`.
-/

open Real Filter

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- Length multiplier at logarithmic parameter `T`. -/
@[expose] public def stretch (T : ℝ) : ℝ := T * log (log T) / (log T) ^ 2

/-- Lower endpoint of the random prime interval. -/
@[expose] public def siftStart (T : ℝ) : ℕ := ⌈T ^ 2⌉₊

/-- Upper endpoint of the random prime interval. -/
@[expose] public def siftEnd (T : ℝ) : ℕ := ⌈exp (stretch T * log T / 1000)⌉₊

/-- The multiplier grows without bound. -/
public theorem tendsto_stretch : Tendsto stretch atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [EgyptianLeastStart.scaled_log_pow_le a 2,
    eventually_gt_atTop 1, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1]
    with t h ht hl
  have h' := log_pos ht
  exact (le_div_iff₀ (by positivity : 0 < (log t) ^ 2)).mpr
    (h.trans (le_mul_of_one_le_right (by linarith) hl))

/-- The parameter satisfies `T ≥ 2`, `log T ≥ 1`, `log log T ≥ 1`, `200 log T ≤ T`, and
`stretch T ≥ 3000`. -/
public structure LargeScale (T : ℝ) : Prop where
  two : 2 ≤ T
  first : 1 ≤ log T
  second : 1 ≤ log (log T)
  ratio : 200 * log T ≤ T
  length : 3000 ≤ stretch T

/-- Every sufficiently large parameter satisfies `LargeScale`. -/
public theorem eventually_largeScale : ∀ᶠ T : ℝ in atTop, LargeScale T := by
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    EgyptianLeastStart.scaled_log_pow_le 200 1, tendsto_stretch.eventually_ge_atTop 3000]
    with T ht hl hll hr hs
  exact ⟨ht, hl, hll, by simpa using hr, hs⟩

variable {T : ℝ}

/-- Under `LargeScale`, the multiplier times `log T` is at most `T`. -/
public lemma LargeScale.mul_log_le (H : LargeScale T) : stretch T * log T ≤ T := by
  have hl := zero_lt_one.trans_le H.first
  have ht : 0 < T := by linarith [H.two]
  unfold stretch
  field_simp
  exact log_le_self hl.le

/-- Under `LargeScale`, the multiplier is at most `T`. -/
public lemma LargeScale.stretch_le (H : LargeScale T) : stretch T ≤ T :=
  (le_mul_of_one_le_right (by linarith [H.length]) H.first).trans H.mul_log_le

/-- Under `LargeScale`, the lower endpoint is at least `T²` and its logarithm
is at most `3 log T`. -/
public theorem LargeScale.start_bounds (H : LargeScale T) :
    T ^ 2 ≤ (siftStart T : ℝ) ∧ log (siftStart T) ≤ 3 * log T := by
  have ht := H.two
  have hl : T ^ 2 ≤ (siftStart T : ℝ) := Nat.le_ceil _
  have hu : (siftStart T : ℝ) ≤ T ^ 3 := by
    refine (Nat.ceil_lt_add_one (sq_nonneg T)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg T)]
  have hx := log_le_log (lt_of_lt_of_le (by positivity : 0 < T ^ 2) hl) hu
  rw [log_pow] at hx
  exact ⟨hl, by simpa using hx⟩

/-- Under `LargeScale`, the logarithm of the upper endpoint lies between
`stretch T * log T / 1000` and twice that quantity. -/
public theorem LargeScale.end_bounds (H : LargeScale T) :
    stretch T * log T / 1000 ≤ log (siftEnd T) ∧
    log (siftEnd T) ≤ stretch T * log T / 500 := by
  let a := stretch T * log T / 1000
  have ha : 1 ≤ a := by
    unfold a
    nlinarith [H.length, H.first]
  have h₁ : exp a ≤ (siftEnd T : ℝ) := Nat.le_ceil _
  have h₂ : (siftEnd T : ℝ) ≤ exp (a + a) := by
    refine (Nat.ceil_lt_add_one (exp_pos a).le).le.trans ?_
    rw [exp_add]
    nlinarith [add_one_le_exp a]
  have hp := (exp_pos _).trans_le h₁
  exact ⟨(le_log_iff_exp_le hp).mpr h₁, ((log_le_iff_le_exp hp).mpr h₂).trans_eq
    (by unfold a; ring)⟩

/-- For positive `R` with `LargeScale (log R)`, the lower endpoint exceeds one and is at
most the upper endpoint, which is at most `R`. -/
public theorem LargeScale.endpoints {R : ℕ} (hR : 0 < R) (H : LargeScale (log R)) :
    1 < siftStart (log R) ∧ siftStart (log R) ≤ siftEnd (log R) ∧ siftEnd (log R) ≤ R := by
  let T := log R
  have hl := H.start_bounds
  have he := H.end_bounds
  have ht := H.two
  have hu : 1 < (siftStart T : ℝ) := by unfold T; nlinarith [hl.1]
  have hz : 0 < (siftEnd T : ℝ) :=
    (exp_pos _).trans_le (Nat.le_ceil (exp (stretch T * log T / 1000)))
  refine ⟨by exact_mod_cast hu, ?_, ?_⟩
  · have h : log (siftStart T) ≤ log (siftEnd T) :=
      hl.2.trans (le_trans (by nlinarith [H.length, H.first]) he.1)
    exact_mod_cast (log_le_log_iff (zero_lt_one.trans hu) hz).mp h
  · have h : log (siftEnd T) ≤ log R := he.2.trans (by linarith [H.mul_log_le])
    exact_mod_cast (log_le_log_iff hz (by positivity : 0 < (R : ℝ))).mp h

end

end MathlibExt.NumberTheory.GapCover
