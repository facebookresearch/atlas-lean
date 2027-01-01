/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SparseMoment
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Approximating the sparse moment curve by step densities

Proposition 1.4 of Rosen, Scholten and Vinzant,
[arXiv:2012.14467v1](https://arxiv.org/abs/2012.14467v1): after subtracting the minimum
exponent, one breakpoint suffices at either endpoint and two suffice at every interior point,
hence at every point of `[0,1]`.
These are upper bounds in the closure; the approximants are nonnegative interval pulses.
-/

public section

namespace SparseMoment

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def pulse (l r c x : ℝ) : ℝ :=
  if (l = 0 ∨ ¬ x ≤ l) ∧ x ≤ r then c else 0

private theorem pulse_mem {l r c : ℝ} {k : ℕ} (cuts : Finset ℝ)
    (hs : (cuts : Set ℝ) ⊆ Ioo 0 1) (hk : cuts.card ≤ k) (hc : 0 ≤ c)
    (hl : l ≤ 0 ∨ l ∈ cuts) (hr : 1 ≤ r ∨ r ∈ cuts) : pulse l r c ∈ stepDensities k := by
  refine ⟨fun x _ => by unfold pulse; split <;> positivity, cuts, hs, hk, ?_⟩
  intro x hx y hy he
  have h₁ : (l = 0 ∨ ¬ x ≤ l) ↔ (l = 0 ∨ ¬ y ≤ l) := by
    rcases hl with hl | h
    · rcases hl.eq_or_lt with rfl | hl
      · simp
      · exact iff_of_true (Or.inr (not_le.mpr (by linarith [hx.1])))
          (Or.inr (not_le.mpr (by linarith [hy.1])))
    · rw [he l h]
  have h₂ : x ≤ r ↔ y ≤ r := by
    rcases hr with hr | h
    · exact iff_of_true (hx.2.trans hr) (hy.2.trans hr)
    · exact he r h
  simp only [pulse, h₁, h₂]

private theorem moment_pulse (A : Finset ℕ) (a : A) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (c : ℝ) :
    densityMoment A (pulse l r c) a =
      (r ^ (a.val + 1) - l ^ (a.val + 1)) / (a.val + 1 : ℝ) * c := by
  let g := (Ioc l r).indicator fun x : ℝ => x ^ a.val * c
  have heg : densityMoment A (pulse l r c) a = ∫ x in (0 : ℝ)..1, g x := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have h : (l = 0 ∨ ¬ x ≤ l) ↔ l < x := by
      rw [not_le]; exact ⟨fun h => h.elim (fun e => e ▸ hx.1) id, Or.inr⟩
    simp only [pulse, h, ← Set.mem_Ioc]
    by_cases hm : x ∈ Ioc l r <;> simp [g, hm]
  rw [heg]
  dsimp only [g]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc hl hr), ← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_mul_const, integral_pow]

private theorem primitive_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n+1) / ((n : ℝ) + 1)) (t ^ n) t := by
  convert (hasDerivAt_pow (n+1) t).div_const ((n : ℝ) + 1) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

/-- At the right endpoint a single break suffices. The normalized densities on `(l,1]`
approach the all-ones moment vector as `l` increases to one (Proposition 1.4). -/
theorem one_mem_stepMoments_one (A : Finset ℕ) : (1 : A → ℝ) ∈ stepMoments A 1 := by
  let f (l : ℝ) := pulse l 1 (1 - l)⁻¹
  apply mem_closure_of_tendsto (f := fun l => densityMoment A (f l)) (b := 𝓝[<] 1)
  · apply tendsto_pi_nhds.mpr
    intro a
    have hd := (primitive_deriv a.val 1).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
    simp only [one_pow] at hd
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with l (hl : l < 1) (hp : 0 < l)
    rw [show densityMoment A (f l) a = _ from moment_pulse A a hp.le hl.le le_rfl _,
      slope_comm, slope_def_field]
    ring
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with l (hl : l < 1) (hp : 0 < l)
    exact ⟨f l, pulse_mem {l} (by simpa using And.intro hp hl) (by simp)
      (inv_nonneg.mpr (sub_nonneg.mpr hl.le)) (Or.inr (by simp)) (Or.inl le_rfl), rfl⟩

/-- At zero a pulse on `[0,r]` of height `(min A + 1) / r^(min A + 1)` recovers the shifted
curve with one breakpoint, even when the unshifted curve vanishes there (Proposition 1.4). -/
theorem zero_pow_sub_min'_mem_stepMoments_one (A : Finset ℕ) (hA : A.Nonempty) :
    (fun a : A => (0 : ℝ) ^ (a.val - A.min' hA)) ∈ stepMoments A 1 := by
  let b := A.min' hA
  let f (r : ℝ) := pulse 0 r (((b : ℝ) + 1) / r ^ (b+1))
  apply mem_closure_of_tendsto (f := fun r => densityMoment A (f r)) (b := 𝓝[>] 0)
  · apply tendsto_pi_nhds.mpr
    intro a
    have hle : b ≤ a.val := A.min'_le _ a.property
    have hh : Continuous (fun r : ℝ => (((b : ℝ) + 1) / (a.val + 1 : ℝ)) * r ^ (a.val - b)) :=
      continuous_const.mul (continuous_id.pow _)
    have h0 : (((b : ℝ) + 1) / (a.val + 1 : ℝ)) * 0 ^ (a.val - b) = 0 ^ (a.val - b) := by
      rcases hle.eq_or_lt with he | hh
      · simp [he, show (a.val : ℝ) + 1 ≠ 0 by positivity]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hh)]
    rw [← h0]
    apply (hh.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r (hp : 0 < r) (hr : r < 1)
    rw [show densityMoment A (f r) a = _ from moment_pulse A a le_rfl hp.le hr.le _]
    have he : a.val + 1 = (a.val - b) + (b+1) := by omega
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [he, pow_add]
    field_simp
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r (hp : 0 < r) (hr : r < 1)
    exact ⟨f r, pulse_mem {r} (by simpa using And.intro hp hr) (by simp)
      (by positivity) (Or.inl le_rfl) (Or.inr (by simp)), rfl⟩

/-- Every point `t ∈ [0,1]` of the shifted moment curve is approximated using only two
breakpoints. The interior case is Proposition 1.4: the density is a rescaled pulse on `(t,r]`,
with `r` decreasing to `t`. At `t = 0` and `t = 1` the one-breakpoint approximants of
`zero_pow_sub_min'_mem_stepMoments_one` and `one_mem_stepMoments_one` already suffice. -/
theorem pow_sub_min'_mem_stepMoments_two (A : Finset ℕ) (hA : A.Nonempty) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (fun a : A => t ^ (a.val - A.min' hA)) ∈ stepMoments A 2 := by
  have hmono : stepMoments A 1 ⊆ stepMoments A 2 :=
    closure_mono (image_mono fun _ ⟨hf, cuts, hs, hk, he⟩ =>
      ⟨hf, cuts, hs, hk.trans (by norm_num), he⟩)
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact hmono (zero_pow_sub_min'_mem_stepMoments_one A hA)
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · convert hmono (one_mem_stepMoments_one A) using 1
    funext a
    simp
  have ht : t ∈ Ioo 0 1 := ⟨h0, h1⟩
  let b := A.min' hA
  let f (r : ℝ) := pulse t r ((r - t)⁻¹ * (t ^ b)⁻¹)
  apply mem_closure_of_tendsto (f := fun r => densityMoment A (f r)) (b := 𝓝[>] t)
  · apply tendsto_pi_nhds.mpr
    intro a
    have hd := ((primitive_deriv a.val t).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).mul_const
      (t ^ b)⁻¹
    have hpow : t ^ a.val * (t ^ b)⁻¹ = t ^ (a.val - b) :=
      (pow_sub₀ t ht.1.ne' (A.min'_le _ a.property)).symm
    rw [← hpow]
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with r (hr : t < r) (hr' : r < 1)
    rw [show densityMoment A (f r) a = _ from moment_pulse A a ht.1.le hr.le hr'.le _]
    rw [slope_def_field]
    ring
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with r (hr : t < r) (hr' : r < 1)
    refine ⟨f r, pulse_mem {t, r} ?_ (Finset.card_insert_le _ _ |>.trans (by simp))
      (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
        (inv_nonneg.mpr (pow_nonneg ht.1.le _))) (Or.inr (by simp)) (Or.inr (by simp)), rfl⟩
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ht
    · exact ⟨ht.1.trans hr, hr'⟩

end SparseMoment
