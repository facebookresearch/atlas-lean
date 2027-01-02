/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.HopfRinow

/-!
# Tests for the Hopf–Rinow theorem

The Euclidean plane satisfies the hypotheses of the theorem, hence is geodesically complete. The
open unit interval, with its usual distance, is not geodesically complete.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.HopfRinow

open MathlibExt.Geometry.HopfRinowWanted.Geometry

-- The hypotheses of the theorem hold for finite-dimensional inner product spaces.
theorem isGeodesicallyComplete_of_innerProductSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : IsGeodesicallyComplete F := by
  have : IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) := by
    obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, F)) (n := ∞)
      (F := F) (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)
    exact ⟨g, hg.continuous, h⟩
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  exact (hopf_rinow 𝓘(ℝ, F) F).2 inferInstance

example : IsGeodesicallyComplete (EuclideanSpace ℝ (Fin 2)) :=
  isGeodesicallyComplete_of_innerProductSpace _

-- Constant curves are geodesics, of speed `0`.
example {M : Type*} [EMetricSpace M] (p : M) : IsGeodesic fun _ : ℝ ↦ p :=
  ⟨0, fun _ ↦ ⟨1, one_pos, fun _ _ _ _ ↦ by simp⟩⟩

/-- The path `t ↦ t` in the open unit interval. -/
noncomputable def inclusion (t : ℝ) : Ioo (0 : ℝ) 1 :=
  if h : t ∈ Ioo (0 : ℝ) 1 then ⟨t, h⟩ else ⟨1 / 2, by norm_num⟩

theorem coe_inclusion {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (inclusion t : ℝ) = t := by
  simp [inclusion, ht]

-- The path `t ↦ t` on `(0, 1)` does not extend to a geodesic of the open unit interval.
example : ¬ IsGeodesicallyComplete (Ioo (0 : ℝ) 1) := by
  intro h
  have hdist (s t : ℝ) : edist s t = ENNReal.ofReal |t - s| := by
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
  obtain ⟨γ, ⟨c, hc⟩, hγ⟩ := h 0 1 inclusion one_pos ⟨1, fun t _ ↦ ⟨1, one_pos, fun s t hs ht ↦ by
    have hs' : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [Subtype.edist_eq, coe_inclusion hs', coe_inclusion ht', hdist, ENNReal.coe_one, one_mul]⟩⟩
  obtain ⟨δ, hδ, H⟩ := hc 1
  -- the value of the extension at `1` would be `1`
  have key (s t : ℝ) (hs : |s - 1| < δ) (ht : |t - 1| < δ) :
      |(γ s : ℝ) - γ t| = c * |t - s| := by
    have := H s t hs ht
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg c),
      ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)] at this
    exact this
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  have near (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : |1 - θ * ε - 1| < δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    nlinarith
  have val (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : (γ (1 - θ * ε) : ℝ) = 1 - θ * ε := by
    have hmem : 1 - θ * ε ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    rw [hγ _ hmem, coe_inclusion hmem]
  have a₁ := val (1 / 2) (by norm_num) (by norm_num)
  have a₂ := val (1 / 4) (by norm_num) (by norm_num)
  have n₁ := near (1 / 2) (by norm_num) (by norm_num)
  have n₂ := near (1 / 4) (by norm_num) (by norm_num)
  have n₀ : |(1 : ℝ) - 1| < δ := by simpa using hδ
  have k₀ := key _ _ n₁ n₂
  have k₁ := key _ _ n₁ n₀
  have k₂ := key _ _ n₂ n₀
  rw [a₁, a₂] at k₀
  rw [a₁] at k₁
  rw [a₂] at k₂
  have e₀ : (1 : ℝ) - 1 / 4 * ε - (1 - 1 / 2 * ε) = 1 / 4 * ε := by ring
  rw [abs_sub_comm, e₀, abs_of_pos (by positivity)] at k₀
  have hc1 : (c : ℝ) = 1 := by
    have : (c : ℝ) * (1 / 4 * ε) = 1 * (1 / 4 * ε) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  rw [hc1, one_mul, sub_sub_cancel, abs_of_pos (a := 1 / 2 * ε) (by positivity)] at k₁
  rw [hc1, one_mul, sub_sub_cancel, abs_of_pos (a := 1 / 4 * ε) (by positivity)] at k₂
  have hlt : (γ 1 : ℝ) < 1 := (γ 1).2.2
  rcases abs_cases (1 - 1 / 2 * ε - (γ 1 : ℝ)) with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
    rcases abs_cases (1 - 1 / 4 * ε - (γ 1 : ℝ)) with ⟨h₂, _⟩ | ⟨h₂, _⟩ <;> linarith

end MathlibExtTest.Geometry.HopfRinow
