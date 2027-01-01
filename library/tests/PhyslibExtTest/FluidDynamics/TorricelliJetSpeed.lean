/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.TorricelliJetSpeed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for Torricelli's theorem

A freely falling jet satisfies all hypotheses: `u x = (0, 0, -2 √(-x₃))` with zero pressure, `g = 2`
and the streamline `γ t = (0, 0, -t ^ 2)` on `0 < t < 1`. It starts at rest at height `0` and
reaches depth `1` with speed `√(2 * 2 * 1) = 2`.
-/

open Filter Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

private noncomputable def u : E → E := fun x => (-2 * √(-x 2)) • EuclideanSpace.single 2 1
private noncomputable def γ : ℝ → E := fun t => (-t ^ 2) • EuclideanSpace.single 2 1

private lemma γ_two (t : ℝ) : γ t 2 = -t ^ 2 := by simp [γ]

private lemma u_γ {t : ℝ} (ht : 0 ≤ t) : u (γ t) = (-2 * t) • EuclideanSpace.single 2 1 := by
  simp [u, γ_two, Real.sqrt_sq ht]

private lemma hasFDerivAt_u {t : ℝ} (ht : 0 < t) :
    HasFDerivAt u ((t⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (γ t) := by
  have h : HasFDerivAt (fun x : E => x 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (γ t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h1 := ((h.neg.sqrt (by simp [γ_two, ht.ne'])).const_mul (-2)).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine h1.congr_fderiv ?_
  ext x i
  simp [γ_two, Real.sqrt_sq ht.le]
  field_simp

example : (2 : ℝ) = √(2 * 2 * 1) := by
  have hs : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hs' : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  have hspeed (l : Filter ℝ) (hl : Set.Ioo (0 : ℝ) 1 ∈ l) (a : ℝ) (ha : Tendsto id l (𝓝 a)) :
      Tendsto (fun t => ‖u (γ t)‖) l (𝓝 (2 * a)) :=
    (ha.const_mul 2).congr' (eventually_of_mem hl fun t ht => by
      simp [u_γ ht.1.le, norm_smul, abs_of_pos ht.1])
  have hheight (l : Filter ℝ) (a : ℝ) (ha : Tendsto id l (𝓝 a)) :
      Tendsto (fun t => γ t 2) l (𝓝 (-a ^ 2)) := by
    simpa only [γ_two, id] using (ha.pow 2).neg
  refine FluidDynamics.torricelli_jet_speed u (fun _ => 0) 1 2 one_pos γ (Set.Ioo 0 1) isOpen_Ioo
    isPreconnected_Ioo (fun t ht => ?_) (fun t ht => (hasFDerivAt_u ht.1).differentiableAt)
    (fun _ _ => differentiableAt_const _) (fun t ht => ?_) 0 1 2 (𝓝[>] 0) (𝓝[<] 1) hs hs'
    tendsto_const_nhds ?_ ?_ tendsto_const_nhds ?_ ?_
  · change HasDerivWithinAt γ (u (γ t)) _ t
    rw [u_γ ht.1.le]
    have h : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    exact (h.smul_const _).hasDerivWithinAt
  · rw [(hasFDerivAt_u ht.1).fderiv, u_γ ht.1.le]
    have := ht.1.ne'
    simp [inner_smul_left, inner_smul_right]
    field_simp
    ring
  · simpa using hspeed _ hs 0 (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using hheight _ 0 (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using hspeed _ hs' 1 (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using hheight _ 1 (tendsto_id.mono_left nhdsWithin_le_nhds)
