/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SmallEquilibriumBranch
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A zero cytokine response and a singular size velocity

Use a unit ball with constant spatial coefficients, no potential, and activation equal to
mass. On the size interval `(0,1)`, the velocity need not extend continuously to zero.
The branch must still apply to the normalized eigenfunction `2 z` of first moment `2/3`.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
open WantedExt.Biology.SmallTumourEquilibriumWanted

noncomputable section
namespace DomainsTest.Biology.SmallEquilibriumBranch

private def rho (x : Space 1) := ‖x‖ ^ 2 - 1

private def model : ImmuneModel 1 where
  Ω := ball 0 1
  ν x := ‖gradient rho x‖⁻¹ • gradient rho x
  D := fun _ => 1
  K := fun _ => 1
  χ := fun _ => 1
  θ := fun _ => 1
  δ := fun _ => 1
  S := fun _ => 1
  S_r := fun _ => 1
  σ := fun _ => 0
  Φ := fun _ => 0
  f := fun _ => 0
  g := id
  ψ := fun _ => 0
  γ := 1
  γ_r := 1
  k_r := 1
  k_c := 1
  τ := 1

private lemma regular : RegularDomain model.Ω model.ν := by
  have h0 : (0 : Space 1) ∈ ball 0 1 := mem_ball_self one_pos
  refine ⟨isOpen_ball, (convex_ball (0 : Space 1) 1).isConnected ⟨_, h0⟩,
    (isCompact_closedBall _ _).closure_of_subset ball_subset_closedBall, ?_⟩
  intro x hx
  change x ∈ frontier (ball 0 1) at hx
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
  refine ⟨univ, isOpen_univ, mem_univ _, rho,
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, by simp [rho, hx], ?_, ?_, rfl⟩
  · intro h
    have he : fderiv ℝ rho x x = 0 := by rw [← inner_gradient_left, h, inner_zero_left]
    unfold rho at he
    rw [fderiv_sub_const, fderiv_norm_sq_apply, two_smul, add_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hx] at he
    norm_num at he
  · ext y
    simp [model, rho, sub_neg, sq_lt_one_iff_abs_lt_one]

private lemma admissible : Admissible model := by
  have h0 : (0 : Space 1) ∈ model.Ω := mem_ball_self one_pos
  refine ⟨one_pos, regular, ⟨⟨1, one_pos, ?_⟩, ?_, rfl, rfl, rfl, by simp [model]⟩,
    ?_, ⟨1, one_pos, fun _ _ => ⟨le_rfl, le_rfl⟩⟩, fun x _ => by simp [model],
    ⟨0, h0, by
      have he := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
      simp [model, he]⟩,
    ⟨0, h0, one_pos⟩, one_pos, one_pos, zero_le_one, zero_le_one, one_pos⟩
  · intro h hh
    simp [model] at hh
    rcases hh with rfl | rfl | rfl <;> fun_prop
  · intro h hh
    simp [model] at hh
    rcases hh with rfl | rfl | rfl
    · exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
    · exact ⟨monotone_id.monotoneOn _, fun _ hx => hx⟩
    · exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  · intro h hh
    simp [model] at hh
    rcases hh with rfl | rfl <;> exact contDiffOn_const

private lemma potential : IsPotential model := by
  refine ⟨contDiffOn_const, ?_, ?_⟩
  · intro x _; simp [model, fluxDivergence, gradient]
  · intro x _; simp [model, gradientWithin]

private def growth (l : ℝ) : GrowthFragmentation where
  b := 1
  V z := l * (1 - z ^ 2) / (2 * z)
  Q := 0

private lemma moment : (∫ z in Ioo (0 : ℝ) 1, z * (2 * z)) = 2 / 3 := by
  simp_rw [show ∀ z : ℝ, z * (2 * z) = 2 * z ^ 2 by intro z; ring]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private lemma eigenpair {l : ℝ} (hl : 0 < l) :
    PrincipalEigenpair (growth l) l (fun z => 2 * z) := by
  have hV (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (growth l).V z := by
    have h := hz.1.ne'
    unfold growth
    dsimp
    fun_prop (disch := positivity)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo 0 1) :=
    (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨one_pos, fun z hz => (hV z hz).differentiableWithinAt, ?_, by fun_prop,
    by fun_prop, by simp, fun z hz => mul_pos (by norm_num) hz.1,
    hi (by fun_prop), ?_, hi (by fun_prop), ?_, ?_⟩
  · intro z hz
    change z ∈ Ioo (0 : ℝ) 1 at hz
    change 0 ≤ l * (1 - z ^ 2) / (2 * z)
    exact div_nonneg (mul_nonneg hl.le (by nlinarith [hz.1, hz.2]))
      (mul_nonneg (by norm_num) hz.1.le)
  · change (∫ z in Ioo (0 : ℝ) 1, 2 * z) = 1
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  · exact lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 2 / 3) moment.symm
  · intro z hz
    have he : (fun y => (growth l).V y * (2 * y)) =ᶠ[𝓝 z] (fun y => l * (1 - y ^ 2)) := by
      filter_upwards [lt_mem_nhds hz.1] with y hy
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_of_gt hy))
    rw [he.deriv_eq, deriv_const_mul _ (by fun_prop), deriv_const_sub]
    simp [growth]

example : ∃ r > (0 : ℝ), ∀ l ∈ Ioo 0 r, ∃ μ > (0 : ℝ), ∃ C R,
    Stationary model μ l C R 0 ∧
    EquilibriumPhase model (growth l) μ (fun z => μ / (2 / 3) * (2 * z)) C R 0 := by
  obtain ⟨r, _, hr, _, b, _, hs, he⟩ := smallTumour_equilibrium_exists _ model admissible potential
  refine ⟨r, hr, fun l hl => ?_⟩
  have hm : MassConserving (growth l) := by intro u _ _ _; simp [growth]
  obtain ⟨C, R, I, h, h'⟩ := he (growth l) l _ hm (eigenpair hl.1) hl
  have hi : I = 0 := by simpa [model] using h.2.2.2.2.2.2.2.1
  subst I
  rw [show (growth l).b = 1 from rfl, moment] at h'
  exact ⟨b l, (hs l hl).1.1, C, R, h, h'⟩

end DomainsTest.Biology.SmallEquilibriumBranch
