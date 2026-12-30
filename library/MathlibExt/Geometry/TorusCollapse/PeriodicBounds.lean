/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Lattice
public import MathlibExt.Geometry.TorusCollapse.MetricSegment
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds from periodicity

On a compact set of representatives, estimate the derivative of the
metric on unit vectors and the reciprocal of the squared length on the
same sphere. This argument does not require the sphere to be nonempty.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem compact_bounds (G : SmoothMetric V) {K : Set V} (hk : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ‖G.g x‖ ≤ B ∧ ‖(G.g x).inverse‖ ≤ B ∧
      (∀ v, ‖v‖ ^ 2 ≤ B * G.sq x v) ∧
      ∀ u v w, ‖fderiv ℝ G.g x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖ := by
  let := FiniteDimensional.proper ℝ V
  let S := K ×ˢ Metric.sphere (0 : V) 1
  have hs : IsCompact S := hk.prod (isCompact_sphere _ _)
  obtain ⟨a, ha⟩ := hk.exists_bound_of_continuousOn (f := G.g)
    G.smooth.continuous.continuousOn
  obtain ⟨b, hb⟩ := hk.exists_bound_of_continuousOn (f := fun x => (G.g x).inverse)
    (smooth_inverse G.smooth G.pos).continuous.continuousOn
  have hpos (p : V × V) (hp : p ∈ S) : 0 < G.sq p.1 p.2 := by
    have hn : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2
    exact G.pos _ _ (by intro e; simp [e] at hn)
  have hr : ContinuousOn (fun p => (G.sq p.1 p.2)⁻¹) S :=
    G.continuous_sq.continuousOn.inv₀ fun p hp => (hpos p hp).ne'
  obtain ⟨c, hc⟩ := hs.exists_bound_of_continuousOn hr
  have hd : Continuous (fun p : V × V => fderiv ℝ G.g p.1 p.2) :=
    ((G.smooth.fderiv_right (m := 1) (by simp)).continuous.comp continuous_fst).clm_apply
      continuous_snd
  obtain ⟨d, hd'⟩ := hs.exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ G.g p.1 p.2) hd.continuousOn
  obtain ⟨B, hB⟩ := (((((Set.finite_singleton d).insert c).insert b).insert a).insert 1).bddAbove
  refine ⟨B, hB (by simp), fun x hx => ⟨(ha x hx).trans (hB (by simp)),
    (hb x hx).trans (hB (by simp)), fun v => ?_, fun u v w => ?_⟩⟩
  · by_cases hv : v = 0
    · simp [hv, sq]
    let u := ‖v‖⁻¹ • v
    have hu : (x,u) ∈ S := ⟨hx, by simp [u, norm_smul, hv]⟩
    have he : 1 ≤ B * G.sq x u := by
      have hlt : (G.sq x u)⁻¹ ≤ B := (le_abs_self _).trans ((hc (x,u) hu).trans (hB (by simp)))
      rwa [← one_div, div_le_iff₀ (hpos _ hu)] at hlt
    have hi : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
    have hh := G.sq_smul x u ‖v‖
    rw [hi] at hh
    rw [hh]
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖v‖)]
  · by_cases hu : u = 0
    · subst u
      simp only [map_zero, zero_apply, norm_zero, mul_zero, zero_mul, le_refl]
    let z := ‖u‖⁻¹ • u
    have hz : (x,z) ∈ S := ⟨hx, by simp [z, norm_smul, hu]⟩
    have he : ‖fderiv ℝ G.g x z‖ ≤ B := (hd' (x,z) hz).trans (hB (by simp))
    have hi : ‖u‖ • z = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
    calc
      _ = ‖fderiv ℝ G.g x (‖u‖ • z) v w‖ := by rw [hi]
      _ = ‖u‖ * ‖fderiv ℝ G.g x z v w‖ := by
        rw [map_smul, smul_apply, smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖u‖ * (B * ‖v‖ * ‖w‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ((fderiv ℝ G.g x z).le_opNorm₂ v w).trans (by gcongr)
      _ = _ := by ring

variable {n : ℕ} (G : SmoothMetric E(n))

/-- The metric forms are invariant under all integer translations. -/
@[expose] public def Periodic : Prop :=
  ∀ x (k : Fin n → ℤ), G.g (x + shift k) = G.g x

variable {G}

/-- A smooth periodic metric on Euclidean space satisfies the uniform
bounds, with a constant allowed to depend on the metric. -/
public theorem Periodic.bounds (h : G.Periodic) : ∃ B, G.Bounds B := by
  obtain ⟨B, hB, hb⟩ := compact_bounds G (isCompact_closedBall 0 (Real.sqrt n))
  have hp (x : E(n)) : ‖G.g x‖ ≤ B ∧ ‖(G.g x).inverse‖ ≤ B ∧
      (∀ v, ‖v‖ ^ 2 ≤ B * G.sq x v) ∧
      ∀ u v w, ‖fderiv ℝ G.g x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖ := by
    obtain ⟨k, hk⟩ := lattice_representative x
    have hg : G.g (x - shift k) = G.g x := by simpa [sub_eq_add_neg] using h x (-k)
    have hd : fderiv ℝ G.g (x - shift k) = fderiv ℝ G.g x := by
      have he : G.g ∘ (fun z => z - shift k) = G.g := by
        funext z
        simpa [sub_eq_add_neg] using h z (-k)
      have ha := (G.smooth.differentiable (by simp) (x - shift k)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (shift k))
      simpa [he] using ha.fderiv.symm
    have ht := hb _ hk
    simp only [sq, hg, hd] at ht
    exact ht
  exact ⟨B, hB, fun x => (hp x).2.2.1, fun x => (hp x).1,
    fun x => (hp x).2.1, fun x => (hp x).2.2.2⟩

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
