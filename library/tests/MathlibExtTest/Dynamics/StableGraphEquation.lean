/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.StableGraphEquation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set StableGraphEquation
open MathlibExt.Analysis.ODE.LinearFlow
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem

private theorem at_one (x : Fin 1 → ℂ) : x ∈ (1 : Module.End ℂ (Fin 1 → ℂ)).maxGenEigenspace 1 :=
  (Module.End.mem_maxGenEigenspace ..).mpr ⟨1, by simp⟩

-- The identity generator has eigenvalue one. Its stable space is zero, not the whole space.
private noncomputable def model : Family 1 1 where
  nPos := le_rfl
  mPos := le_rfl
  D := Set.univ
  nonempty := Set.univ_nonempty
  δ := 1
  radius := zero_lt_one
  B _ := 1
  hyp _ μ hμ := by
    change μ ∈ ((1 : E 1 →ₗ[ℝ] E 1).charpoly.map (algebraMap ℝ ℂ)).roots at hμ
    rw [LinearMap.charpoly_one, finrank_euclideanSpace_fin, pow_one, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one] at hμ
    have hr : (Polynomial.X - 1 : Polynomial ℂ).roots = {1} := by
      simpa using Polynomial.roots_X_sub_C (1 : ℂ)
    rw [hr, Multiset.mem_singleton] at hμ
    simp [hμ]
  A _ := 1
  extension _ _ := rfl
  S _ := 0
  proj _ _ := rfl
  stable _ x := by
    have h : side (1 : Module.End ℂ (Fin 1 → ℂ)) (fun a ↦ a < 0) = ⊥ := by
      refine eq_bot_iff.mpr (iSup_le fun μ y hy ↦ ?_)
      rw [Submodule.mem_bot]
      have hμ : μ.val ≠ 1 := by
        intro he
        exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) (by simpa [he] using μ.property)
      exact Submodule.disjoint_def.mp ((1 : Module.End ℂ (Fin 1 → ℂ)).disjoint_genEigenspace
        hμ ⊤ ⊤) y hy (at_one y)
    change (0 : E 1) = x ↔ embed x ∈ side 1 (fun a ↦ a < 0)
    rw [h, Submodule.mem_bot]
    constructor
    · rintro rfl; funext i; simp [embed]
    · intro he
      symm
      ext i
      exact Complex.ofReal_eq_zero.mp (congrFun he i)
  unstable _ x := by
    refine iff_of_true rfl ?_
    exact Submodule.mem_iSup_of_mem (⟨1, by simp⟩ : {μ : ℂ // 0 < μ.re}) (at_one (embed x))
  b _ := 0
  prescribed _ := rfl
  G _ _ v := -v
  cont _ := continuous_snd.neg.continuousOn
  zero _ _ _ := neg_zero

private def param : model.D := ⟨0, trivial⟩

-- A constant curve on the boundary has a nonzero correction, even though the datum is zero.
example : let v : E 1 := EuclideanSpace.single 0 1
    solution model param (fun _ ↦ v) ∧ ‖correction model param (fun _ ↦ v)‖ = 1 := by
  intro v
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single]
  have hpast (t : ℝ) : past model param (fun _ ↦ v) t = fun _ ↦ 0 := by
    funext s
    simp [past, model, linearFlow]
  have htail (t : ℝ) : IntegrableOn (future model param (fun _ ↦ v) t) (Ici t) ∧
      (∫ s in Ici t, future model param (fun _ ↦ v) t s) = -v := by
    have hf : future model param (fun _ ↦ v) t = fun s ↦ Real.exp (t - s) • -v := by
      funext s
      change linearFlow 1 (t - s) (-v - 0) = _
      have h : (t - s) • (1 : E 1 →L[ℝ] E 1) = algebraMap ℝ (E 1 →L[ℝ] E 1) (t - s) := rfl
      rw [sub_zero, linearFlow, h, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
      exact ContinuousLinearMap.algebraMap_apply _ _
    simp_rw [hf, sub_eq_add_neg, Real.exp_add]
    constructor
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_exp_neg_Ioi t).integrable.const_mul (Real.exp t)).smul_const (-v)
    · rw [integral_Ici_eq_integral_Ioi, integral_smul_const, integral_const_mul,
        integral_exp_neg_Ioi, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hz : solution model param (fun _ ↦ v) := by
    refine ⟨continuousOn_const, fun _ _ ↦ ?_, fun t _ ↦ ⟨?_, (htail t).1, ?_⟩⟩
    · simpa [Metric.mem_closedBall, model] using hv.le
    · rw [hpast]; exact intervalIntegrable_const
    · rw [graphMap, hpast, intervalIntegral.integral_zero, (htail t).2]
      simp [linearFlow, model]
  refine ⟨hz, ?_⟩
  obtain ⟨_, _, _, hc, _, _⟩ := rules model param _ hz
  rw [hc, (htail 0).2, neg_neg, hv]
