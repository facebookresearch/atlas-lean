/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HeatDuhamelDerivatives
public import Domains.Biology.CancerGenomics.DetectionDelay.Spatial
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One step of the heat iteration

Apply the whole-line heat results to bounded spatial data. All three spatial orders
are bounded by the time integral of a common majorant. A change of variable in the
Gaussian integral preserves oddness about any specified point.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.PDE MathlibExt.Analysis.PDE.HeatKernel

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {D T : ℝ} {f : ℝ → ℝ → ℝ}

private theorem value_bound (D : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    {m : ℝ → ℝ} (hm : Continuous m) (hb : ∀ s ∈ Icc 0 T, ∀ y, |f s y| ≤ m s) (x : ℝ) :
    |heatDuhamel D f t x| ≤ ∫ s in (0 : ℝ)..t, m s := by
  rw [heatDuhamel, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ (hm.intervalIntegrable ..)
  filter_upwards with s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs]
  exact abs_heatSolution_le (continuousOn_univ.mp (hf.uncurry_left _ hs')) (hb s hs') _ _

private theorem growth {m : ℝ → ℝ} (hm : Continuous m)
    (hb : ∀ s ∈ Icc 0 T, ∀ y, |f s y| ≤ m s) : HeatWholeLine.HasExpGrowthOnStrip f T := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hm.continuousOn
  exact HeatWholeLine.HasExpGrowthOnStrip.of_bounded
    ⟨L, fun s hs y => (hb s hs y).trans (hL ⟨s, hs, rfl⟩)⟩

/-- For positive diffusivity, a nonnegative time horizon and `Spatial T f`, a continuous
time bound on the data through order two gives a bound by its integral on the Duhamel
potential through the same order. The potential has continuous spatial derivatives
on the strip and satisfies the inhomogeneous heat equation at interior times. -/
theorem Spatial.duhamel (hf : Spatial T f) (hD : 0 < D) (hT : 0 ≤ T)
    {m : ℝ → ℝ} (hm : Continuous m) (hb : ∀ s ∈ Icc 0 T, SpatialBound f s (m s)) :
    Spatial T (heatDuhamel D f) ∧
    (∀ t ∈ Icc 0 T, SpatialBound (heatDuhamel D f) t (∫ s in (0 : ℝ)..t, m s)) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => heatDuhamel D f s x)
      (f t x + D * deriv (deriv (heatDuhamel D f t)) x) t := by
  let g := fun t => deriv (f t)
  let h := fun t => deriv (g t)
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ) := hf.first
  have hh : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ) := hf.second
  have h₀ (s) (hs : s ∈ Icc 0 T) (y) : |f s y| ≤ m s := (hb s hs y).1
  have h₁ (s) (hs : s ∈ Icc 0 T) (y) : |g s y| ≤ m s := (hb s hs y).2.1
  have h₂ (s) (hs : s ∈ Icc 0 T) (y) : |h s y| ≤ m s := (hb s hs y).2.2
  have g₀ := growth hm h₀
  have g₁ := growth hm h₁
  have g₂ := growth hm h₂
  have d₁ (s) (hs : s ∈ Icc 0 T) (x) : HasDerivAt (f s) (g s x) x :=
    (hf.diff s hs x).hasDerivAt
  have d₂ (s) (hs : s ∈ Icc 0 T) (x) : HasDerivAt (g s) (h s x) x :=
    (hf.diff' s hs x).hasDerivAt
  have p₁ {t} (ht : t ∈ Icc 0 T) := heatDuhamel_hasDerivAt_space hD.le hf.value hg g₀ g₁ d₁ ht
  have p₂ {t} (ht : t ∈ Icc 0 T) :=
    heatDuhamel_hasDerivAt_space_two hD.le hf.value hg hh g₀ g₁ g₂ d₁ d₂ ht
  refine ⟨⟨heatDuhamel_continuousOn hT hf.value g₀ D,
    heatDuhamel_deriv_continuousOn hD.le hT hf.value hg g₀ g₁ d₁,
    heatDuhamel_deriv_two_continuousOn hD.le hT hf.value hg hh g₀ g₁ g₂ d₁ d₂,
    fun _ ht x => (p₁ ht x).differentiableAt, fun _ ht x => (p₂ ht x).differentiableAt⟩, ?_, ?_⟩
  · intro t ht x
    refine ⟨value_bound D ht hf.value hm h₀ x, ?_, ?_⟩
    · rw [(p₁ ht x).deriv]
      exact value_bound D ht hg hm h₁ x
    · rw [(p₂ ht x).deriv]
      exact value_bound D ht hh hm h₂ x
  · intro t ht x
    rw [(p₂ (mem_Icc_of_Ioo ht) x).deriv]
    exact heatDuhamel_hasDerivAt_time hD hf.value hg hh g₀ g₁ g₂ d₁ d₂ ht x

private theorem heat_odd {g : ℝ → ℝ} {c : ℝ} (h : ∀ x, g (c - x) = -g x) (t x : ℝ) :
    heatSolution g t (c - x) = -heatSolution g t x := by
  rw [heatSolution_rescaled_all, heatSolution_rescaled_all, ← integral_neg]
  rw [← integral_neg_eq_self (fun y => heatKernel ℝ 1 y * g (c - x - √t * y))]
  apply integral_congr_ae
  filter_upwards with y
  rw [show c - x - √t * -y = c - (x - √t * y) by ring, h]
  simp [heatKernel_real]

/-- The Duhamel potential preserves the reflection identity `f s (c - x) = -f s x`
when the source has it for all times and spatial arguments. -/
theorem duhamel_odd {c : ℝ} (hf : ∀ s x, f s (c - x) = -f s x) (D t x : ℝ) :
    heatDuhamel D f t (c - x) = -heatDuhamel D f t x := by
  rw [heatDuhamel, heatDuhamel, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ => heat_odd (hf s) _ _

end

end Domains.Biology.CancerGenomics.DetectionDelay
