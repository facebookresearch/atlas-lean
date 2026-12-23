/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.MultistationarityDegreeUniqueness
import Domains.Biology.GlobalDeterminantCriterion.Flow
import Domains.Biology.Dynamics.Logistic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The field `(x + 1)(3 - x)` tests uniqueness with a singular positive nonequilibrium. -/

noncomputable section

open Filter Set Topology
open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
open MathlibExt.Biology.Dynamics.Logistic

namespace DomainsTest.Biology.Biophysics.MultistationarityDegreeUniqueness

private def system : ReactionSystem 1 2 where
  α := fun _ => ![0, 1]
  β := fun _ => ![1, 0]
  v := fun x => ![3 + 2 * x 0, x 0 ^ 2]

private abbrev W : Matrix (Fin 0) (Fin 1) ℝ := 0
private abbrev piv : Fin 0 → Fin 1 := Fin.elim0

private theorem field (x : Fin 1 → ℝ) (i : Fin 1) : system.f x i = (x 0 + 1) * (3 - x 0) := by
  simp [ReactionSystem.f, ReactionSystem.N, system, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem admissible : system.Admissible := by
  refine ⟨contDiff_pi.mpr ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [system] <;> fun_prop
  · intro x hx j
    fin_cases j <;> simp [system] <;> positivity [hx 0]
  · intro x _ j i hi ha
    fin_cases i
    fin_cases j <;> simp_all [system]

private theorem rank_N : system.N.rank = 1 := by
  change system.N.rank = Fintype.card (Fin 1)
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
  intro x
  refine ⟨![x 0, 0], ?_⟩
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, system, ReactionSystem.N]

private theorem conservation : IsRowReducedConservation system.N W piv := by
  refine ⟨linearIndependent_empty_type, Subsingleton.elim _ _, ?_,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  intro w hw
  have h0 : w 0 = 0 := by simpa [system, ReactionSystem.N] using hw 0
  have hw0 : w = 0 := funext fun i => (congrArg w (Subsingleton.elim i 0)).trans h0
  rw [hw0]
  exact Submodule.zero_mem _

private theorem det_M (x : Fin 1 → ℝ) : (system.M W piv x).det = 2 - 2 * x 0 := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have hp := pr.hasFDerivAt (x := x)
  have hq := (hp.add_const 1).mul ((hasFDerivAt_const (𝕜 := ℝ) (3 : ℝ) x).sub hp)
  have hf := hasFDerivAt_pi.mpr (fun _ : Fin 1 => hq)
  have he : system.f = fun y (_ : Fin 1) => (pr y + 1) * (3 - pr y) :=
    funext fun y => funext (field y)
  change HasFDerivAt (fun y (_ : Fin 1) => (pr y + 1) * (3 - pr y)) _ x at hf
  rw [Matrix.det_fin_one, ReactionSystem.M, dite_eq_right (by simp), he, hf.fderiv]
  simp [pr]
  ring

-- Translating the field by `u = x + 1` gives `u' = 4u(1 - u/4)`.
private theorem dissipative : system.Dissipative W := by
  intro c _
  refine ⟨Icc (0 : Fin 1 → ℝ) (fun _ => 4), fun x hx => ⟨hx.1, Subsingleton.elim _ _⟩,
    isCompact_Icc, ?_⟩
  intro x hx
  have ha : 0 < x 0 + 1 := by linarith [hx.1 0]
  let u := logistic 4 4 (x 0 + 1)
  let sol (t : ℝ) (_ : Fin 1) := u t - 1
  have hsol : system.IsTrajectory x sol := by
    constructor
    · ext i
      fin_cases i
      simp [sol, u, logistic_zero]
    · intro t ht
      apply hasDerivAt_pi.mpr
      intro i
      have hd := hasDerivAt_logistic (r := 4) (K := 4) (x₀ := x 0 + 1) (t := t) (by norm_num)
        (logistic_denom_pos (by norm_num) ha (Or.inl (mul_nonneg (by norm_num) ht))).ne'
      apply (hd.sub_const 1).congr_deriv
      rw [field]
      change 4 * u t * (1 - u t / 4) = (u t - 1 + 1) * (3 - (u t - 1))
      ring
  refine ⟨⟨sol, hsol⟩, ?_⟩
  intro y hy
  have hu : Tendsto u atTop (𝓝 4) := tendsto_logistic_atTop (by norm_num) ha
  filter_upwards [hu.eventually (Ioo_mem_nhds (show 1 < (4 : ℝ) by norm_num)
    (show (4 : ℝ) < 5 by norm_num)), eventually_ge_atTop (0 : ℝ)] with t h ht
  rw [ReactionSystem.IsTrajectory.eq_of_isTrajectory admissible hy hsol ht]
  exact ⟨fun _ => sub_nonneg.mpr h.1.le, fun _ => by change u t - 1 ≤ 4; linarith [h.2]⟩

-- The global determinant criterion does not apply: `x = 1` is positive and singular.
example : (fun _ => 1) ∈ posClassSet W 0 ∧ (system.M W piv (fun _ => 1)).det = 0 ∧
    system.f (fun _ => 1) ≠ 0 := by
  refine ⟨⟨fun _ => zero_lt_one, Subsingleton.elim _ _⟩, by rw [det_M]; norm_num, ?_⟩
  intro h
  have hz := congrFun h 0
  norm_num [field] at hz

-- The equilibrium-only hypothesis suffices, with no assumptions on the test system.
example : (∃! x, x ∈ posClassSet W 0 ∧ system.f x = 0) ∧
    ∀ x ∈ posClassSet W 0, system.f x = 0 → system.Nondegenerate x := by
  apply existsUnique_equilibrium system admissible W piv conservation 0
    ⟨fun _ => 1, fun _ => zero_lt_one, Subsingleton.elim _ _⟩ dissipative
  · rintro x _ ⟨i, hi⟩ hz
    have hx : x 0 = 0 := (congrArg x (Subsingleton.elim 0 i)).trans hi
    have h0 := congrFun hz 0
    norm_num [field, hx] at h0
  · intro x hx hz
    have h0 := congrFun hz 0
    change system.f x 0 = 0 at h0
    rw [field] at h0
    have hx3 : x 0 = 3 := by
      have hp : 0 < x 0 + 1 := by linarith [hx.1 0]
      linarith [(mul_eq_zero.mp h0).resolve_left hp.ne']
    rw [rank_N, det_M, hx3, pow_one]
    exact sign_neg (by norm_num)

end DomainsTest.Biology.Biophysics.MultistationarityDegreeUniqueness
