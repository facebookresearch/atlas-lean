/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.JumpFlow.Construction
import MathlibExt.Probability.Process.JumpFlow.Densities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for jump flows

* The telegraph process: the two states of `Bool` do not move between jumps, and a jump at rate one
  exchanges them. The expected sign of the state at time `t` is the initial sign times `exp (-2 t)`.
* Growth and halving: a point of the line moves to the right at unit speed, and a jump at rate one
  halves it. Its semigroup on densities is strongly continuous.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Process.JumpFlow

private def telegraph : JumpFlow Bool where
  flow _ z := z
  rate _ := 1
  jump := not
  bound := 1
  measurable_flow := measurable_snd
  measurable_rate := measurable_const
  measurable_jump := measurable_from_top
  rate_nonneg _ := zero_le_one
  rate_le _ := le_rfl
  continuousOn_rate_flow _ := continuousOn_const
  flow_zero _ := rfl
  flow_add _ _ _ _ _ := rfl

private def sign (z : Bool) : ℝ := if z then 1 else -1

private lemma measurable_sign : Measurable sign := measurable_from_top

private lemma abs_sign_le (z : Bool) : |sign z| ≤ 1 := by cases z <;> simp [sign]

private lemma hazard_telegraph (z : Bool) {t : ℝ} (ht : 0 ≤ t) : telegraph.hazard z t = t := by
  simp [JumpFlow.hazard, telegraph, ht]

-- The first jump occurs by time `t` with probability `1 - exp (-t)`.
example (z : Bool) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, telegraph.density z s = 1 - Real.exp (-t) := by
  rw [telegraph.integral_density, hazard_telegraph z ht]

-- The expected sign, from the uniqueness of the solution of the renewal equation.
private lemma expect_sign (z : Bool) {t : ℝ} (ht : 0 ≤ t) :
    telegraph.expect sign t z = sign z * Real.exp (-2 * t) := by
  refine telegraph.eq_of_renewal (T := t) (M := 1)
    (g := fun t z => Real.exp (-telegraph.hazard z t) * sign z) (u := telegraph.expect sign)
    (v := fun t z => sign z * Real.exp (-2 * t))
    (telegraph.measurable_expect measurable_sign measurable_fst measurable_snd) ?_
    (fun s _ y => telegraph.abs_expect_le abs_sign_le s y) (fun s hs y => ?_)
    (fun s _ y => telegraph.expect_eq measurable_sign abs_sign_le s y) (fun s hs y => ?_)
    t ⟨ht, le_rfl⟩ z
  · have := measurable_sign
    change Measurable fun q : ℝ × Bool => sign q.2 * Real.exp (-2 * q.1)
    fun_prop
  · have h1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (abs_sign_le y)).trans h1
  · have h1 : ∀ x ∈ Ioc 0 s, telegraph.density y x * (sign (telegraph.jump (telegraph.flow x y)) *
        Real.exp (-2 * (s - x))) = -sign y * Real.exp (-2 * s) * Real.exp x := by
      intro x hx
      have h2 : sign (telegraph.jump (telegraph.flow x y)) = -sign y := by
        cases y <;> simp [telegraph, sign]
      have h3 : telegraph.density y x = Real.exp (-x) := by
        rw [JumpFlow.density, hazard_telegraph y hx.1.le]
        simp [telegraph]
      rw [h2, h3, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioc h1, integral_const_mul,
      ← intervalIntegral.integral_of_le hs.1, integral_exp, hazard_telegraph y hs.1]
    have h4 : Real.exp (-2 * s) * Real.exp s = Real.exp (-s) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.exp_zero]
    linear_combination (sign y) * h4

-- The Chapman–Kolmogorov equation gives back the functional equation of the exponential.
example {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    telegraph.expect (telegraph.expect sign t) s true = Real.exp (-2 * s) * Real.exp (-2 * t) := by
  rw [← telegraph.expect_add measurable_sign abs_sign_le hs ht, expect_sign _ (add_nonneg hs ht),
    ← Real.exp_add]
  simp [sign]
  ring_nf

-- The Dynkin formula: the expected sign has the derivative `-2` times the expected sign.
example {t : ℝ} (ht : 0 ≤ t) :
    telegraph.expect sign t true =
      1 + ∫ s in Ioc 0 t, telegraph.expect (fun z => -2 * sign z) s true := by
  have h := telegraph.expect_eq_add_integral (φ := sign) (D := fun _ => 0) measurable_sign
    measurable_const abs_sign_le (by simp) (fun z => continuousOn_const (c := sign z))
    (fun z t _ => hasDerivAt_const t (sign z)) ht true
  have h1 : (fun z => (0 : ℝ) + telegraph.rate z * (sign (telegraph.jump z) - sign z)) =
      fun z => -2 * sign z := by
    ext z
    cases z <;> simp [telegraph, sign] <;> norm_num
  rw [h1] at h
  simpa [sign] using h

-- A process that realizes the telegraph flow from the state `true` exists, and the expected sign
-- of its state at time `t` is `exp (-2 t)`.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω)
    (ξ : ℝ≥0 → Ω → Bool) (T : ℕ → Ω → ℝ≥0∞), telegraph.IsRealization 𝓕 P ξ T ∧
      ∀ t : ℝ≥0, ∫ ω, sign (ξ t ω) ∂P = Real.exp (-2 * t) := by
  obtain ⟨Ω, mΩ, P, 𝓕, ξ, T, hP, hR, -, -, hlaw, -⟩ :=
    telegraph.exists_isRealization (Measure.dirac true) (S := univ) (fun _ _ _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (by simp)
  refine ⟨Ω, mΩ, P, 𝓕, ξ, T, hR, fun t => ?_⟩
  have h1 : ∫ ω, sign (ξ t ω) ∂P = ∫ z, sign z ∂(P.map (ξ t)) :=
    (integral_map (hR.measurable_eval t).aemeasurable measurable_sign.aestronglyMeasurable).symm
  rw [h1, hR.map_eval_eq t, hlaw, Measure.dirac_bind (Kernel.measurable _)]
  exact (expect_sign true t.coe_nonneg).trans (by simp [sign])

-- Every map is nonsingular for the counting measure, so the flow acts on densities; the action
-- preserves probability densities.
private lemma nonsingular_telegraph : telegraph.Nonsingular (Measure.count : Measure Bool) := by
  have h : ∀ f : Bool → Bool, QuasiMeasurePreserving f Measure.count Measure.count := fun f =>
    ⟨measurable_from_top.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs => by
      rw [Measure.count_eq_zero_iff.1 hs, measure_empty]⟩
  exact ⟨fun _ _ => h _, h _⟩

example (t : ℝ≥0) (f : Lp ℝ 1 (Measure.count : Measure Bool))
    (hf : ∀ᵐ z ∂(Measure.count : Measure Bool), 0 ≤ f z) :
    ‖JumpFlow.semigroup nonsingular_telegraph t f‖ = ‖f‖ :=
  JumpFlow.norm_semigroup_of_nonneg nonsingular_telegraph t hf

/-! ### Growth and halving -/

private noncomputable def halving : JumpFlow ℝ where
  flow t x := x + t
  rate _ := 1
  jump x := x / 2
  bound := 1
  measurable_flow := by
    change Measurable fun q : ℝ × ℝ => q.2 + q.1
    fun_prop
  measurable_rate := measurable_const
  measurable_jump := by fun_prop
  rate_nonneg _ := zero_le_one
  rate_le _ := le_rfl
  continuousOn_rate_flow _ := continuousOn_const
  flow_zero x := add_zero x
  flow_add s t _ _ x := by ring

private lemma nonsingular_halving : halving.Nonsingular volume := by
  refine ⟨fun t _ => (measurePreserving_add_right volume t).quasiMeasurePreserving, ?_⟩
  have h : halving.jump = fun x : ℝ => (2 : ℝ)⁻¹ * x := funext fun x => div_eq_inv_mul x 2
  rw [h]
  refine ⟨by fun_prop, ?_⟩
  rw [Real.map_volume_mul_left (by norm_num)]
  exact Measure.smul_absolutelyContinuous

-- The flow is a translation, so the semigroup on densities is strongly continuous.
example (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Continuous fun t => JumpFlow.semigroup nonsingular_halving t f :=
  JumpFlow.continuous_semigroup nonsingular_halving volume (Ψ := id) (Θ := id) measurable_id
    measurable_id 1 (by rw [Measure.map_id]) (ae_of_all _ fun _ => rfl)
    (fun t _ => ae_of_all _ fun x => by simp [halving]) f

end MathlibExtTest.Probability.Process.JumpFlow
