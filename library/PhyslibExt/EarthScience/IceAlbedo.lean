/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.BudykoSellersEnergyBalance
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-linear ice albedo

A temperature-dependent albedo for the zero-dimensional Budyko–Sellers model.

## i. Overview

The ice-covered and ice-free states have constant albedos. Between the two temperature
thresholds, albedo falls linearly as the temperature rises.

## ii. Key results

- `IceAlbedo.rules` gives the three branches, their range, and the regularity of the profile.
- `IceAlbedo.exists_model` realizes it in the zero-dimensional Budyko–Sellers model.
- `IceAlbedo.benchmark` evaluates the transition for thresholds of $-10$ and $10$ °C.

## iii. Table of contents

- A. Ice-albedo profile
- B. Energy balance and benchmark

## iv. References

The credits for the parameterization are given with `IceAlbedo.profile`.
-/

@[expose] public section

noncomputable section

open Set EarthScience

namespace IceAlbedo

/-! ## A. Ice-albedo profile -/

/-- The magnitude $s=(a-b)/(f-i)$ of the transition slope for temperatures $i<f$ and
albedos $0\le b<a\le 1$. The signed slope of albedo against temperature is $-s$.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783)
(not read; unverified).

Source: G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017),
Section 2.4 (Sections 2.4.1–2.4.2),
[DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844) (not read; unverified). -/
def slope (i f a b : ℝ) : ℝ := (a - b) / (f - i)

/-- **Piecewise-linear ice-albedo profile.** Let $i<f$ be real temperature thresholds and
$0\le b<a\le 1$ the ice-free and ice-covered albedos, respectively. The albedo is $a$ for
$T\le i$, $a-s(T-i)$ for $i<T<f$, and $b$ for $T\ge f$, where $s=(a-b)/(f-i)$.
The real-valued function is written using the temperature clamped to $[i,f]$. Its range
bound and the agreement of the formulas at the endpoints are proved in `rules`.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783)
(not read; unverified).

Source: G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017),
Section 2.4 (Sections 2.4.1–2.4.2),
[DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844) (not read; unverified). -/
def profile (i f a b T : ℝ) : ℝ := a - slope i f a b * (min f (max i T) - i)

variable {i f a b : ℝ}

/-- For $i<f$ and $0\le b<a\le 1$, put $s=(a-b)/(f-i)>0$. The profile is continuous,
nonincreasing, globally $s$-Lipschitz, and valued in $[b,a]\subseteq[0,1]$. It equals
$a$ through $i$ and $b$ from $f$ onwards. The formula $a-s(T-i)$ holds on $[i,f]$,
but the negative derivative $-s$ is asserted only on $(i,f)$. -/
lemma rules (hi : i < f) (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 1) :
    let s := slope i f a b
    let α := profile i f a b
    0 < s ∧ -s < 0 ∧ Continuous α ∧ LipschitzWith s.toNNReal α ∧ Antitone α ∧
    (∀ T, α T ∈ Icc b a ∧ α T ∈ Icc 0 1) ∧
    (∀ T ≤ i, α T = a) ∧ (∀ T ∈ Icc i f, α T = a - s * (T - i)) ∧
    (∀ T ≥ f, α T = b) ∧ (∀ T ∈ Ioo i f, HasDerivAt α (-s) T) := by
  intro s α
  have hs : 0 < s := div_pos (sub_pos.mpr hba) (sub_pos.mpr hi)
  have cold (T : ℝ) (h : T ≤ i) : α T = a := by
    simp [α, profile, max_eq_left h, min_eq_right hi.le]
  have transition (T : ℝ) (h : T ∈ Icc i f) : α T = a - s * (T - i) := by
    simp only [α, profile, max_eq_right h.1, min_eq_right h.2, s]
  have warm (T : ℝ) (h : f ≤ T) : α T = b := by
    simp only [α, profile, slope, max_eq_right (hi.le.trans h), min_eq_left h,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hi.ne'), sub_sub_cancel]
  have anti : Antitone α := by
    intro x y h
    have hxy := min_le_min_left f (max_le_max_left i h)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy i) hs.le) a
  have lip : LipschitzWith s.toNNReal α := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (a - s • (min f (max i x) - i)) (a - s • (min f (max i y) - i)) ≤ _
    rw [dist_sub_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hs.le,
      Real.coe_toNNReal _ hs.le]
    apply mul_le_mul_of_nonneg_left _ hs.le
    simpa using ((LipschitzWith.id.const_max i).const_min f).dist_le_mul x y
  refine ⟨hs, neg_neg_of_pos hs, lip.continuous, lip, anti, ?_, cold, transition, warm, ?_⟩
  · intro T
    have lower := anti (le_max_right f T)
    have upper := anti (min_le_right i T)
    rw [warm _ (le_max_left _ _)] at lower
    rw [cold _ (min_le_left _ _)] at upper
    exact ⟨⟨lower, upper⟩, hb.trans lower, upper.trans ha⟩
  · intro T hT
    have hd : HasDerivAt (fun x ↦ a - s * (x - i)) (-s) T := by
      simpa only [mul_one] using (((hasDerivAt_id' T).sub_const i).const_mul s).const_sub a
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with x hx
    exact transition x ⟨hx.1.le, hx.2.le⟩

/-! ## B. Energy balance and benchmark -/

/-- For $i<f$ and $0\le b<a\le 1$, the profile is the albedo of a zero-dimensional
`EarthScience.BudykoSellersModel` with any prescribed positive heat capacity, solar constant,
outgoing intercept and outgoing slope. The three albedo conditions of
`EarthScience.BudykoSellersModel.mk` follow from `rules`. -/
lemma exists_model (hi : i < f) (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 1)
    {C S A B : ℝ} (hC : 0 < C) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) :
    ∃ m : BudykoSellersModel, m.albedo = profile i f a b ∧ m.heatCapacity = C ∧
      m.solarConstant = S ∧ m.outgoingIntercept = A ∧ m.outgoingSlope = B := by
  obtain ⟨_, _, hc, _, hm, hr, _⟩ := rules hi hb hba ha
  exact ⟨⟨C, hC, S, hS, A, hA, B, hB, profile i f a b, fun T ↦ (hr T).2, hc, hm⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- For thresholds $-10$ and $10$ °C and albedos $0.6$ and $0.3$, the slope magnitude is
$0.015$ per kelvin. The albedo is $0.45-0.015T$ throughout $[-10,10]$. -/
lemma benchmark : slope (-10) 10 0.6 0.3 = 0.015 ∧
    ∀ T ∈ Icc (-10 : ℝ) 10, profile (-10) 10 0.6 0.3 T = 0.45 - 0.015 * T := by
  obtain ⟨_, _, _, _, _, _, _, transition, _⟩ := rules (i := -10) (f := 10) (a := 0.6)
    (b := 0.3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs : slope (-10) 10 0.6 0.3 = 0.015 := by norm_num [slope]
  refine ⟨hs, fun T hT ↦ ?_⟩
  rw [transition T hT, hs]
  ring

end IceAlbedo
