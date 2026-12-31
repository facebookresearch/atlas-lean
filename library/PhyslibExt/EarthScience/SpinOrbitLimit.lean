/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import PhyslibExt.EarthScience.SpinOrbitDynamics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PhyslibExt.EarthScience.SpinOrbitEscape
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak-torque spin–orbit capture limit

At fixed positive torque ratio, the capture fraction tends to the capped Goldreich–Peale law.

## i. Overview

Scale time by the positive resonance frequency ω. For physical torque
εω² and drag εω/q, the dimensionless drag is ε/q. In units of ω²ε/q
the entry interval has width πq + 2 and the limiting round-trip threshold is 4.
The trajectory estimates apply away from shrinking neighborhoods of
the endpoints and threshold. Inner and outer interval bounds therefore
determine the limiting fraction, including the transition case πq = 2.

## ii. Key results

* `EarthScience.SpinOrbit.capture_limit` gives the capped capture law.

## iii. Table of contents

* A. Rescaling the physical equation
* B. Comparing the captured set with intervals
* C. Squeezing the capture fraction

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  the weak-torque limit for uniformly sampled positive energy offsets.
-/

namespace EarthScience.SpinOrbit

open Real Set Filter MeasureTheory
open scoped Topology

/-! ## A. Rescaling the physical equation -/

/-- For $L=\pi a+2b\omega>0$, the volume of captured offsets in $(0,L]$
divided by $L$. The formula gives zero for $L\le 0$. -/
@[expose] public noncomputable def captureFraction (ω a b : ℝ) : ℝ :=
  (volume {δ | δ ∈ Ioc 0 (π * a + 2 * b * ω) ∧ IsCapturedAt ω a b δ}).toReal /
    (π * a + 2 * b * ω)

variable {ω q ε δ r : ℝ}

private lemma normalized (hω : 0 < ω) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ)
    {γ w : ℝ → ℝ} (hx : γ 0 = -(π / 2)) (hv : w 0 = √(2 * δ))
    (h : Solves ω (ε * ω ^ 2) (ε * ω / q) γ w) :
    Crossing q (ε / q) (δ / (ω ^ 2 * (ε / q)))
      (fun t => γ (t / ω) + π / 2) (fun t => w (t / ω) / ω) := by
  have dt (t : ℝ) := (hasDerivAt_id' t).div_const ω
  refine ⟨⟨hq, by positivity, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t
    refine (((h.1 (t / ω)).comp t (dt t)).add_const (π / 2)).congr_deriv ?_
    ring
  · intro t
    refine (((h.2 (t / ω)).comp t (dt t)).div_const ω).congr_deriv ?_
    rw [sin_add, cos_add, sin_pi_div_two, cos_pi_div_two, sin_two_mul]
    field_simp
    ring
  · simp [hx]
  · simp only [zero_div, hv]
    positivity
  · unfold level
    simp only [zero_div, hx, neg_add_cancel, sin_zero, hv, div_pow,
      sq_sqrt (show 0 ≤ 2 * δ by positivity)]
    field_simp
    ring

private lemma inside (hω : 0 < ω) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ)
    (p : Interior q (ε / q) (δ / (ω ^ 2 * (ε / q))) r)
    (hd : δ / (ω ^ 2 * (ε / q)) < 4 - margin r) :
    IsCapturedAt ω (ε * ω ^ 2) (ε * ω / q) δ := by
  intro γ w hx hv dx dv
  have h := normalized hω hq hε hδ hx hv ⟨dx, dv⟩
  refine ⟨π / 2, fun t ht => ?_⟩
  have hi := h.trapped p hd (ω * t) (mul_nonneg hω.le ht)
  rw [show ω * t / ω = t by field_simp] at hi
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

private lemma outside (hω : 0 < ω) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ)
    (p : Interior q (ε / q) (δ / (ω ^ 2 * (ε / q))) r)
    (hd : 4 + margin r < δ / (ω ^ 2 * (ε / q))) :
    ¬ IsCapturedAt ω (ε * ω ^ 2) (ε * ω / q) δ := by
  intro hcap
  obtain ⟨γ, w, hx, hv, h⟩ :=
    exists_solution ω (ε * ω ^ 2) (ε * ω / q) 0 (-(π / 2)) (√(2 * δ))
  obtain ⟨B, hB⟩ := hcap γ w hx hv h.1 h.2
  obtain ⟨t, ht, he⟩ := (normalized hω hq hε hδ hx hv h).escapes p hd (-B)
  linarith [(abs_le.mp (hB (t / ω) (div_nonneg ht hω.le))).1, pi_pos]

/-! ## B. Comparing the captured set with intervals -/

-- The outer bound is the union of the main interval and a short interval
-- at the upper endpoint. Only monotonicity and subadditivity are needed.
private lemma interval_comparison {C W m : ℝ} (hC : 0 < C) (hW : 0 < W) (hm : 0 < m)
    (P : ℝ → Prop)
    (hin : ∀ δ > 0, m < δ / C → δ / C < W - m → δ / C < 4 - m → P δ)
    (hout : ∀ δ > 0, 4 + m < δ / C → δ / C < W - m → ¬ P δ) :
    (volume {δ | δ ∈ Ioc 0 (C * W) ∧ P δ}).toReal / (C * W) ∈
      Icc ((min 4 W - 2 * m) / W) ((min 4 W + 2 * m) / W) := by
  let A := {δ | δ ∈ Ioc 0 (C * W) ∧ P δ}
  let D := min 4 W
  have hD : 0 < D := lt_min (by norm_num) hW
  have hi : Ioo (C * m) (C * (D - m)) ⊆ A := by
    intro δ hδ
    have hp := (mul_pos hC hm).trans hδ.1
    have hd : m < δ / C := (lt_div_iff₀ hC).mpr (by linarith [hδ.1])
    have he : δ / C < D - m := (div_lt_iff₀ hC).mpr (by linarith [hδ.2])
    have h₁ := min_le_left (4 : ℝ) W
    have h₂ := min_le_right (4 : ℝ) W
    unfold D at he
    have hw : δ / C < W - m := by linarith
    exact ⟨⟨hp, by linarith [(div_lt_iff₀ hC).mp hw, mul_pos hC hm]⟩,
      hin δ hp hd hw (by linarith)⟩
  have ho : A ⊆ Icc 0 (C * (D + m)) ∪ Icc (C * (W - m)) (C * W) := by
    rintro δ ⟨⟨hp, hle⟩, hδ⟩
    rcases le_or_gt (C * (W - m)) δ with h | h
    · exact Or.inr ⟨h, hle⟩
    refine Or.inl ⟨hp.le, ?_⟩
    unfold D
    rcases le_total 4 W with h₁ | h₁
    · rw [min_eq_left h₁]
      by_contra! h₂
      exact hout δ hp ((lt_div_iff₀ hC).mpr (by linarith))
        ((div_lt_iff₀ hC).mpr (by linarith)) hδ
    · rw [min_eq_right h₁]
      linarith [mul_pos hC hm]
  have hfinite : volume A ≠ ⊤ :=
    measure_ne_top_of_subset (show A ⊆ Ioc 0 (C * W) from fun _ h => h.1) (by simp)
  change volume.real A / (C * W) ∈ Icc ((D - 2 * m) / W) ((D + 2 * m) / W)
  constructor
  · have h := measureReal_mono hi hfinite
    rw [volume_real_Ioo] at h
    rw [← mul_div_mul_left (D - 2 * m) W hC.ne']
    exact div_le_div_of_nonneg_right (by linarith [(le_max_left _ _).trans h]) (mul_pos hC hW).le
  · have hfin : volume (Icc 0 (C * (D + m)) ∪ Icc (C * (W - m)) (C * W)) ≠ ⊤ :=
      (measure_union_lt_top (by simp) (by simp)).ne
    have h := (measureReal_mono ho hfin).trans (measureReal_union_le _ _)
    rw [volume_real_Icc_of_le (mul_pos hC (add_pos hD hm)).le,
      volume_real_Icc_of_le (mul_le_mul_of_nonneg_left (sub_le_self W hm.le) hC.le)] at h
    rw [← mul_div_mul_left (D + 2 * m) W hC.ne']
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hC hW).le

/-! ## C. Squeezing the capture fraction -/

/-- A common speed tolerance for the passage estimates. It tends to zero
with the torque at every fixed positive torque ratio q. -/
@[expose] public noncomputable def speedTolerance (q ε : ℝ) : ℝ :=
  √(2 * (ε / q) * (π * q + 2)) + ε / q * (q + 2) ^ 2 * π ^ 2

private lemma interior_conditions (hq : 0 < q) (hε : 0 < ε)
    (h₁ : speedTolerance q ε ≤ 1) {d : ℝ} (hl : margin (speedTolerance q ε) < d)
    (hu : d < π * q + 2 - margin (speedTolerance q ε)) :
    Interior q (ε / q) d (speedTolerance q ε) := by
  have hh : 0 < speedTolerance q ε := by unfold speedTolerance; positivity
  refine ⟨hh, h₁, ?_, ?_, hl, hu⟩
  · calc
      _ = √(2 * (ε / q) * (π * q + 2)) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  · unfold speedTolerance at *
    linarith [sqrt_nonneg (2 * (ε / q) * (π * q + 2))]

/-- For $\omega,q,\varepsilon>0$, write $r$ for `speedTolerance q ε` and put
$W=\pi q+2$. If $r\le 1$, the capture fraction for torque $\varepsilon\omega^2$ and drag
$\varepsilon\omega/q$ differs from $\min(4,W)/W$ by at most $2(3+2\pi)r/W$. -/
public lemma capture_estimate (hω : 0 < ω) (hq : 0 < q) (hε : 0 < ε)
    (h₁ : speedTolerance q ε ≤ 1) :
    let W := π * q + 2
    let R := 2 * ((3 + 2 * π) * speedTolerance q ε)
    captureFraction ω (ε * ω ^ 2) (ε * ω / q) ∈
      Icc ((min 4 W - R) / W) ((min 4 W + R) / W) := by
  have hC : 0 < ω ^ 2 * (ε / q) := by positivity
  have hW : 0 < π * q + 2 := by positivity
  have hm : 0 < margin (speedTolerance q ε) := by unfold margin speedTolerance; positivity
  have hwidth : π * (ε * ω ^ 2) + 2 * (ε * ω / q) * ω =
      ω ^ 2 * (ε / q) * (π * q + 2) := by
    field_simp
  unfold captureFraction
  rw [hwidth]
  apply interval_comparison hC hW hm
  · intro δ hδ hd hu hl
    exact inside hω hq hε hδ (interior_conditions hq hε h₁ hd hu) hl
  · intro δ hδ hd hu
    exact outside hω hq hε hδ (interior_conditions hq hε h₁ (by linarith) hu) hd

/-- For fixed $\omega,q>0$, as $\varepsilon\to 0^+$ the capture fraction for
torque $\varepsilon\omega^2$ and drag $\varepsilon\omega/q$ tends to
$\min(1,4/(\pi q+2))$, including the value one at $\pi q=2$. -/
public theorem capture_limit (hω : 0 < ω) (hq : 0 < q) :
    Tendsto (fun ε => captureFraction ω (ε * ω ^ 2) (ε * ω / q))
      (𝓝[>] 0) (𝓝 (if π * q ≤ 2 then 1 else 2 / (1 + π * q / 2))) := by
  let W := π * q + 2
  let R (ε : ℝ) := 2 * ((3 + 2 * π) * speedTolerance q ε)
  have hW : 0 < W := by unfold W; positivity
  have hvalue : min 4 W / W = (if π * q ≤ 2 then 1 else 2 / (1 + π * q / 2)) := by
    split
    · rw [min_eq_right (by unfold W; linarith), div_self hW.ne']
    · rw [min_eq_left (by unfold W; linarith)]
      unfold W
      field_simp
      ring
  rw [← hvalue]
  have hc : Continuous (speedTolerance q) := by unfold speedTolerance; fun_prop
  have htol : Tendsto (speedTolerance q) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (speedTolerance q) (𝓝[>] 0) (𝓝 (speedTolerance q 0)) :=
      hc.continuousWithinAt
    simpa [speedTolerance] using ht
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R] using (htol.const_mul (3 + 2 * π)).const_mul 2
  have hl : Tendsto (fun ε => (min 4 W - R ε) / W) (𝓝[>] 0) (𝓝 (min 4 W / W)) := by
    simpa using ((tendsto_const_nhds (x := min 4 W)).sub hR).div_const W
  have hu : Tendsto (fun ε => (min 4 W + R ε) / W) (𝓝[>] 0) (𝓝 (min 4 W / W)) := by
    simpa using ((tendsto_const_nhds (x := min 4 W)).add hR).div_const W
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), captureFraction ω (ε * ω ^ 2) (ε * ω / q) ∈
      Icc ((min 4 W - R ε) / W) ((min 4 W + R ε) / W) := by
    filter_upwards [self_mem_nhdsWithin, htol.eventually (gt_mem_nhds zero_lt_one)]
      with ε hε hsmall
    exact capture_estimate hω hq hε hsmall.le
  exact hl.squeeze' hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end EarthScience.SpinOrbit
