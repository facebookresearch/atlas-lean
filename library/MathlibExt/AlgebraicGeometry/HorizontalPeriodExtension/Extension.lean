/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.LimitFrame

/-!
# Holomorphic extension of the untwisted filtration

When the deck difference has zero `b`th power, extend each untwisted level in complex
coordinates and use continuity to preserve inclusions at zero. Transport back along the
given linear equivalence to identify the normalization with the finite exponential in
the original complexification.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

/-- At a point of the open unit disk, an analytic frame of size `k` in
a complex Banach space gives a holomorphic frame of that size on a ball
contained in the disk. -/
theorem FramedAt.ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {k : ℕ}
    {U : ℂ → Submodule ℂ F} {t : ℂ} (h : FramedAt k U t) (ht : ‖t‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball t ε ⊆ {u : ℂ | ‖u‖ < 1} ∧
      ∃ s : Fin k → ℂ → F, (∀ i, DifferentiableOn ℂ (s i) (Metric.ball t ε)) ∧
        ∀ u ∈ Metric.ball t ε, IsFrame (U u) (fun i => s i u) := by
  obtain ⟨s, ds, hs⟩ := h
  have he : ∀ᶠ u in nhds t, ∀ i, DifferentiableAt ℂ (s i) u :=
    Filter.eventually_all.mpr fun i =>
      (ds i).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hb : ∀ᶠ u in nhds t, ‖u‖ < 1 := continuousAt_id.norm.eventually (gt_mem_nhds ht)
  obtain ⟨ε, hp, h⟩ := Metric.mem_nhds_iff.mp (hb.and (he.and hs))
  exact ⟨ε, hp, fun _ hu => (h hu).1, s, fun i _ hu => ((h hu).2.1 i).differentiableWithinAt,
    fun _ hu => (h hu).2.2⟩

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

/-- At any point of the punctured open unit disk the descended levels
decrease with the index, for every truncation order. -/
theorem descended_anti (b : ℕ) {t : ℂ} (ht : t ≠ 0) (hu : ‖t‖ < 1) :
    Antitone (fun p => descended H b p t) :=
  fun _ _ h => Submodule.map_mono (level_anti H (lift_positive ht hu) h)

/-- If the deck difference has zero `b`th power, transporting the descended
level back from coordinates gives the prescribed exponential twist at every
lift of the exponential map. -/
theorem normalized_level {b : ℕ} (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (p : ℤ) (z : ℂ) :
    (descended H b p (Complex.exp (2 * Real.pi * Complex.I * z))).map e.symm.toLinearMap =
      (H.F z p).map (truncatedExp C (truncatedComplexLog C e H b) b (-z)) := by
  rw [show Complex.exp (2 * Real.pi * Complex.I * z) = Function.Periodic.qParam 1 z by
    simp [Function.Periodic.qParam], descended_q H hT, untwisted, level, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  ext1 x
  change e.symm (e (truncatedExp C (truncatedComplexLog C e H b) b (-z) (e.symm (e x)))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

namespace WantedExt.AlgebraicGeometry.LimitingHodgeStructuresWanted

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

/-- The normalized untwisted period filtration extends holomorphically to
zero for a polarized variation with unipotent deck operator. -/
public theorem unipotent_period_extension
    (V : ModuleCat.{0} ℚ)
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    Nonempty (PeriodExtension C e H b) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  choose U frame eq outside using
    MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.extend_level H hT
  let F := fun t p => (U p t).map e.symm.toLinearMap
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht p
    obtain ⟨ε, hp, hball, s, ds, hs⟩ := (frame p t ht).ball ht
    refine ⟨ε, hp, hball, _, s, ds, fun u hu => ⟨(hs u hu).independent, ?_⟩⟩
    change ((U p u).map e.symm.toLinearMap).map e.toLinearMap = _
    rw [← Submodule.map_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by
      ext1; simp, Submodule.map_id]
    exact (hs u hu).span
  · intro p q hpq
    apply Submodule.map_mono
    apply (frame q 0 (by simp)).le_zero (frame p 0 (by simp))
    have he : ∀ᶠ t in nhds (0 : ℂ), ‖t‖ < 1 :=
      continuousAt_id.norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht hu
    rw [eq q t ht hu, eq p t ht hu]
    exact MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.descended_anti H (n + 1) ht hu hpq
  · intro z hz p
    have h : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 := by
      simpa [Function.Periodic.qParam] using Function.Periodic.norm_qParam_lt_one zero_lt_one hz
    unfold F
    rw [eq p _ (Complex.exp_ne_zero _) h]
    exact MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.normalized_level H hT p z
  · intro t ht p
    simp [F, outside p t ht]

end WantedExt.AlgebraicGeometry.LimitingHodgeStructuresWanted
