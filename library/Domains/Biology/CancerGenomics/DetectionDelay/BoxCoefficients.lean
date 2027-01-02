/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.Gauge
public import Domains.Biology.CancerGenomics.DetectionDelay.Spatial
public import Domains.Biology.CancerGenomics.DetectionDelay.Reflection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflected coefficients for the backward equation

Fold the argument of the potential in a sufficiently narrow strip to achieve a
prescribed uniform error. Use an odd source cutoff supported where the fold is still
the identity. Both coefficients have a common spatial period and bounded derivatives
through order two on the finite time strip.
-/

open Real Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {f : ℝ → ℝ} {η σ n δ : ℝ} {z χ : ℝ → ℝ}

private def coeff (f : ℝ → ℝ) (η σ n : ℝ) (z : ℝ → ℝ) (s y : ℝ) :=
  potential f η σ (n - s) (z y)

private def forcing (f : ℝ → ℝ) (η σ n : ℝ) (z χ : ℝ → ℝ) (s y : ℝ) :=
  weight f η σ (n - s) (z y) * χ y

private theorem coeff_spatial (hf : ContDiff ℝ 1 f) (η σ n : ℝ) (hz : ContDiff ℝ 2 z) :
    Spatial n (coeff f η σ n z) := by
  let p := fun s => (f (n - s), deriv f (n - s))
  have hp : Continuous p := (hf.continuous.comp (continuous_const.sub continuous_id)).prodMk
    (hf.continuous_deriv_one.comp (continuous_const.sub continuous_id))
  let G := fun q : (ℝ × ℝ) × ℝ =>
    -(-q.1.2 * exp (-z q.2) / σ ^ 2) - σ ^ 2 / 2 * (-q.1.1 * exp (-z q.2) / σ ^ 2) -
      σ ^ 2 / 2 * ((q.1.1 * exp (-z q.2) - η - σ ^ 2 / 2) / σ ^ 2) ^ 2
  have hG : ContDiff ℝ 2 G := by
    unfold G
    fun_prop
  exact Spatial.family hG hp n

private theorem forcing_spatial (hf : ContDiff ℝ 1 f) (η σ n : ℝ) (hz : ContDiff ℝ 2 z)
    (hχ : ContDiff ℝ 2 χ) : Spatial n (forcing f η σ n z χ) := by
  let p := fun s => (f (n - s), (0 : ℝ))
  have hp : Continuous p := (hf.continuous.comp (continuous_const.sub continuous_id)).prodMk
    continuous_const
  let G := fun q : (ℝ × ℝ) × ℝ =>
    exp ((-q.1.1 * exp (-z q.2) - (η + σ ^ 2 / 2) * z q.2) / σ ^ 2) * χ q.2
  have hG : ContDiff ℝ 2 G := by unfold G; fun_prop
  exact Spatial.family hG hp n

/-- Reversed-time coefficients for a box of width and time horizon `n`. The coefficient
`V` is even at `-n` and `0`, and the forcing `H` is odd there. Both fields have
uniform spatial bounds through order two. In the physical box `H` has the exact
cutoff source and `V` approximates the potential within `ε`. On the core
`[-n+1/n,-1/n]` the cutoff is one and `V` agrees with the potential. -/
structure BoxData (f : ℝ → ℝ) (η σ n ε : ℝ) (χ : ℝ → ℝ) (V H : ℝ → ℝ → ℝ) : Prop where
  regular : Spatial n V ∧ Spatial n H
  bounded : ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc 0 n, SpatialBound V s M ∧ SpatialBound H s M
  symmetry : ∀ s y, (V s (-y) = V s y ∧ H s (-y) = -H s y) ∧
    (V s (-2 * n - y) = V s y ∧ H s (-2 * n - y) = -H s y)
  cutoff : Continuous χ ∧ ∀ y ∈ Icc (-n) 0, χ y ∈ Icc (0 : ℝ) 1
  source : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, H (n - t) y = weight f η σ t y * χ y
  error : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, |potential f η σ t y - V (n - t) y| ≤ ε
  core : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n + 1 / n) (-(1 / n)),
    χ y = 1 ∧ V (n - t) y = potential f η σ t y

private theorem common_bound {V H : ℝ → ℝ → ℝ} (hn : 0 < n) (hv : Spatial n V)
    (hh : Spatial n H) (hp : ∀ t, Function.Periodic (V t) (2 * n))
    (hq : ∀ t, Function.Periodic (H t) (2 * n)) :
    ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc 0 n, SpatialBound V s M ∧ SpatialBound H s M := by
  obtain ⟨A, ha, hA⟩ := hv.periodic_bound (by positivity : 0 < 2 * n) (fun t _ => hp t)
  obtain ⟨B, hb, hB⟩ := hh.periodic_bound (by positivity : 0 < 2 * n) (fun t _ => hq t)
  have mono {U : ℝ → ℝ → ℝ} {s a b : ℝ} (h : SpatialBound U s a) (hab : a ≤ b) :
      SpatialBound U s b := fun y => ⟨(h y).1.trans hab, (h y).2.1.trans hab, (h y).2.2.trans hab⟩
  exact ⟨max A B, ha.trans (le_max_left ..), fun s hs =>
    ⟨mono (hA s hs) (le_max_left ..), mono (hB s hs) (le_max_right ..)⟩⟩

private theorem controlled_size (hf : ContDiff ℝ 1 f) (η σ : ℝ) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, δ < n / 4 ∧ δ ≤ 1 / n ∧
    ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, ∀ z ∈ Icc (-n) 0, |z - y| ≤ δ / 2 →
      |potential f η σ t y - potential f η σ t z| ≤ ε := by
  have hc := (gauge_continuity hf η σ).2.2.2.2.1
  let K := Icc 0 n ×ˢ Icc (-n) 0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε he
  obtain ⟨δ, hd, hd'⟩ := exists_between (show (0 : ℝ) < min r (min (n / 4) (1 / n)) by positivity)
  obtain ⟨hdr, hdn⟩ := lt_min_iff.mp hd'
  obtain ⟨hn₁, hn₂⟩ := lt_min_iff.mp hdn
  refine ⟨δ, hd, hn₁, hn₂.le, fun t ht y hy z hz hyz => ?_⟩
  have hi : dist (t, y) (t, z) < r := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hr) (by
      change dist y z < r
      rw [dist_comm, Real.dist_eq]
      linarith)
  exact (Real.dist_eq _ _).symm.le.trans (h _ ⟨ht, hy⟩ _ ⟨ht, hz⟩ hi).le

/-- For `C¹` input, every positive width `n` and every positive tolerance `ε`, there
are reversed-time fields and a cutoff with the regularity, symmetry, and approximation
properties of `BoxData`. -/
theorem exists_boxData (hf : ContDiff ℝ 1 f) (η σ : ℝ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∃ χ V H, BoxData f η σ n ε χ V H := by
  obtain ⟨δ, hd, hdn, hδ, hcontrol⟩ := controlled_size hf η σ hn he
  obtain ⟨z, _, hz⟩ := exists_fold hn (half_pos hd) (by linarith)
  obtain ⟨_, χ, hχ⟩ := exists_fold hn hd hdn
  let V := coeff f η σ n z
  let H := forcing f η σ n z χ
  have hv : Spatial n V := coeff_spatial hf η σ n hz.smooth
  have hh : Spatial n H := forcing_spatial hf η σ n hz.smooth hχ.smooth'
  have hp (s) : Function.Periodic (V s) (2 * n) := by
    intro y
    simp only [V, coeff, hz.periodic y]
  have hq (s) : Function.Periodic (H s) (2 * n) := by
    intro y
    simp only [H, forcing, hz.periodic y, hχ.periodic' y]
  have hs (s y) : V s (-y) = V s y ∧ H s (-y) = -H s y := by
    simp only [V, H, coeff, forcing, hz.even, hχ.odd, mul_neg, and_self]
  refine ⟨χ, V, H, ⟨hv, hh⟩, common_bound hn hv hh hp hq, ?_,
    ⟨hχ.smooth'.continuous, fun y hy => (hχ.inside y hy).2.2⟩, ?_, ?_, ?_⟩
  · intro s y
    refine ⟨hs s y, ?_⟩
    rw [show -2 * n - y = -y - 2 * n by ring, (hp s).sub_eq, (hq s).sub_eq]
    exact hs s y
  · intro t _ y hy
    unfold H forcing
    rw [sub_sub_cancel]
    by_cases h : χ y = 0
    · simp [h]
    rw [(hz.core y (hχ.support y hy h)).1]
  · intro t ht y hy
    unfold V coeff
    rw [sub_sub_cancel]
    exact hcontrol _ ht _ hy _ (hz.inside y hy).1 (hz.inside y hy).2.1
  · intro t _ y hy
    have he : y ∈ Icc (-n + δ) (-δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have he' : y ∈ Icc (-n + δ / 2) (-(δ / 2)) := ⟨by linarith [he.1], by linarith [he.2]⟩
    refine ⟨(hχ.core _ he).2, ?_⟩
    unfold V coeff
    rw [sub_sub_cancel, (hz.core y he').1]

end

end Domains.Biology.CancerGenomics.DetectionDelay
