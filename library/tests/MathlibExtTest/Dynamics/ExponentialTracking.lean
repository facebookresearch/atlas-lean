/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ExponentialTracking

/-!
# Tests for the exponential tracking sets of a periodic orbit

* For `σ = -1` the half-line `σ t ≥ 0` is `t ≤ 0`.
* A point whose trajectory is the periodic solution shifted by `θ` lies in the fiber of phase `θ`;
  a point outside `U` lies in no fiber; a point that stays at a positive distance from the shifted
  solution is in no fiber of that phase, whatever the rate.
* The fiber of a phase in `[0, T)` lies in the whole-orbit set, and every fiber lies in the set of
  points whose distance to the orbit tends to `0`.
-/

namespace MathlibExtTest.Dynamics.ExponentialTracking

open Set Filter TopologicalSpace
open scoped Manifold Topology
open MathlibExt.Dynamics
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem (E)

variable {n : ℕ} {U : Opens (E n)} {f : E n → E n} {x₀ : U}

-- For `σ = -1` the half-line `σ t ≥ 0` is `t ≤ 0`.
example (t : ℝ) : 0 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t ↔ t ≤ 0 := by
  push_cast; constructor <;> intro h <;> linarith

-- A point whose trajectory is the periodic solution shifted by the phase `θ` on the half-line,
-- such as a point of the orbit at that phase, lies in the fiber.
example (σ : ℤˣ) (θ : ℝ) (x : E n) (hx : x ∈ U)
    (hdom : ∀ t : ℝ, 0 ≤ ((σ : ℤ) : ℝ) * t → (t, (⟨x, hx⟩ : U)) ∈ maximalMFlowDomain
      (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y)))
    (htrack : ∀ t : ℝ, 0 ≤ ((σ : ℤ) : ℝ) * t →
      (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
        (t, ⟨x, hx⟩) : E n) =
      maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
        (t + θ, x₀)) :
    x ∈ fixedPhaseTrackingSet U f x₀ σ θ := by
  refine ⟨hx, hdom, 1, one_pos, 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simp [htrack t ht]

-- Points outside `U` lie in no fiber.
example (σ : ℤˣ) (θ : ℝ) (x : E n) (hx : x ∉ U) : x ∉ fixedPhaseTrackingSet U f x₀ σ θ :=
  fun ⟨h, _⟩ => hx h

-- A point that stays at distance at least `δ > 0` from the shifted solution on the half-line is not
-- in the fiber: the weight `e^{c |t|}` makes the supremum infinite.
example (σ : ℤˣ) (θ δ : ℝ) (hδ : 0 < δ) (x : E n) (hx : x ∈ U)
    (haway : ∀ t : ℝ, 0 ≤ ((σ : ℤ) : ℝ) * t → δ ≤
      ‖(maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
          (t, ⟨x, hx⟩) : E n) -
        (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
          (t + θ, x₀) : E n)‖) :
    x ∉ fixedPhaseTrackingSet U f x₀ σ θ := by
  rintro ⟨hx', -, c, hc, B, hB⟩
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have habs : |((σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have key : ∀ s : ℝ, 0 ≤ s → δ * (1 + c * s) ≤ B := by
    intro s hs
    have ht : 0 ≤ ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * s) := by rw [← mul_assoc, hσ, one_mul]; exact hs
    have h1 := hB ⟨_, ht, rfl⟩
    have h2 := haway _ ht
    have habs' : |((σ : ℤ) : ℝ) * s| = s := by rw [abs_mul, habs, one_mul, abs_of_nonneg hs]
    simp only [habs'] at h1
    have h3 : 1 + c * s ≤ Real.exp (c * s) := by linarith [Real.add_one_le_exp (c * s)]
    calc δ * (1 + c * s) ≤ ‖_‖ * Real.exp (c * s) := by
          apply mul_le_mul h2 h3 (by positivity) (norm_nonneg _)
      _ = _ := mul_comm _ _
      _ ≤ B := h1
  have hB0 : δ ≤ B := by simpa using key 0 le_rfl
  have hs : 0 ≤ B / (δ * c) := div_nonneg (hδ.le.trans hB0) (by positivity)
  have h := key _ hs
  have he : δ * (1 + c * (B / (δ * c))) = δ + B := by field_simp
  linarith

-- The fiber of a phase in `[0, T)` lies in the whole-orbit set.
example (σ : ℤˣ) {θ T : ℝ} (hθ : θ ∈ Ico 0 T) :
    fixedPhaseTrackingSet U f x₀ σ θ ⊆ wholeOrbitTrackingSet U f x₀ σ T :=
  subset_biUnion_of_mem (u := fun θ => fixedPhaseTrackingSet U f x₀ σ θ) hθ

-- Exponential tracking at a phase implies that the distance to the orbit tends to `0`.
example (σ : ℤˣ) (θ : ℝ) : fixedPhaseTrackingSet U f x₀ σ θ ⊆ orbitApproachSet U f x₀ σ := by
  rintro x ⟨hx, hdom, c, hc, B, hB⟩
  refine ⟨hx, hdom, ?_⟩
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have habs : |((σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have hbound : ∀ s : ℝ, 0 ≤ s → Metric.infDist
      (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
        (((σ : ℤ) : ℝ) * s, ⟨x, hx⟩) : E n)
      (range fun t : ℝ ↦ (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U)
        (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y)) (t, x₀) : E n)) ≤
        B * Real.exp (-(c * s)) := by
    intro s hs
    have ht : 0 ≤ ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * s) := by rw [← mul_assoc, hσ, one_mul]; exact hs
    have h1 := hB ⟨_, ht, rfl⟩
    have habs' : |((σ : ℤ) : ℝ) * s| = s := by rw [abs_mul, habs, one_mul, abs_of_nonneg hs]
    simp only [habs'] at h1
    refine (Metric.infDist_le_dist_of_mem (mem_range_self (((σ : ℤ) : ℝ) * s + θ))).trans ?_
    rw [dist_eq_norm, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  have hlim : Tendsto (fun s : ℝ => B * Real.exp (-(c * s))) atTop (𝓝 0) := by
    have : Tendsto (fun s : ℝ => -(c * s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => Metric.infDist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs using hbound s hs

end MathlibExtTest.Dynamics.ExponentialTracking
