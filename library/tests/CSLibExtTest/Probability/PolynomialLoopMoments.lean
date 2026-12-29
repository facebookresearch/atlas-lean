/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.PolynomialLoopMoments
import Mathlib.Tactic.NormNum

open scoped BigOperators ENNReal
open MvPolynomial

namespace Cslib.Probability

private def two : Fin 1 → ℚ := fun _ ↦ 2

private noncomputable def constantLoop : PolynomialLoop 1 where
  initUpdate := fun _ ↦ C 2
  Branch := PUnit.{1}
  countable_branch := inferInstance
  branch := fun _ ↦
    { update := X
      guard := none
      weight := 1
      weight_pos := zero_lt_one
      weight_le_one := le_rfl }
  normalized := by
    intro x
    simp [PolynomialBranch.mass]

private theorem step_constantLoop (x : Fin 1 → ℚ) : constantLoop.step x = PMF.pure x := by
  have h : (fun i : constantLoop.Branch ↦ fun j ↦ ((constantLoop.branch i).update j).eval x) =
      Function.const constantLoop.Branch x := by
    funext i j
    change eval x (X j) = x j
    simp only [eval_X]
  let choices : PMF constantLoop.Branch := ⟨_, constantLoop.normalized x⟩
  change choices.map _ = PMF.pure x
  rw [h]
  exact PMF.map_const choices x

private theorem law_constantLoop_succ (n : ℕ) : constantLoop.law (n + 1) = PMF.pure two := by
  induction n with
  | zero =>
    change constantLoop.law 1 = PMF.pure (fun _ ↦ 2)
    simp [PolynomialLoop.law, constantLoop]
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by rfl, PolynomialLoop.law, ih, PMF.pure_bind, step_constantLoop]

-- The initialization is a transition and must not overwrite the time-zero valuation.
example : constantLoop.law 0 = PMF.pure 0 := by rw [PolynomialLoop.law]
example : constantLoop.law 1 = PMF.pure two := law_constantLoop_succ 0

private theorem momentTerm_eq_ite {n : ℕ} {x : Fin 1 → ℚ} (h : constantLoop.law n = PMF.pure x)
    (a : MomentExponent 1 1) : constantLoop.momentTerm n a =
      fun y ↦ if y = x then ∏ i, (x i : ℝ) ^ a.val i else 0 := by
  classical
  funext y
  by_cases hy : y = x <;> simp [PolynomialLoop.momentTerm, h, PMF.pure_apply, hy]

private theorem constantLoop_moments : constantLoop.HasMomentsThrough 1 := by
  intro n a
  cases n with
  | zero =>
    rw [momentTerm_eq_ite (x := 0) (by rw [PolynomialLoop.law])]
    exact (hasSum_ite_eq _ _).summable
  | succ n =>
    rw [momentTerm_eq_ite (law_constantLoop_succ n)]
    exact (hasSum_ite_eq _ _).summable

private theorem moment_constantLoop_pure {n : ℕ} {x : Fin 1 → ℚ}
    (h : constantLoop.law n = PMF.pure x) (a : MomentExponent 1 1) :
    constantLoop.moment constantLoop_moments n a = ∏ i, (x i : ℝ) ^ a.val i := by
  rw [PolynomialLoop.moment_eq_tsum, momentTerm_eq_ite h]
  exact tsum_ite_eq _ _

-- Degree zero has no moment variable; polynomial constants are still available.
example : IsEmpty (MomentExponent 1 0) :=
  ⟨fun a ↦ (not_lt_of_ge a.property.2) a.property.1⟩

private def linearExponent : MomentExponent 1 1 := ⟨fun _ ↦ 1, by simp⟩

-- Positive membership has degree two in a first-order moment. Its two roots are the
-- time-zero valuation and the valuation reached after initialization.
example : X linearExponent * (X linearExponent - C 2) ∈
    constantLoop.momentInvariantIdeal constantLoop_moments := by
  rw [PolynomialLoop.mem_momentInvariantIdeal_iff]
  intro n
  cases n with
  | zero =>
    norm_num [moment_constantLoop_pure (x := 0) (by rw [PolynomialLoop.law]), linearExponent]
  | succ n =>
    norm_num [moment_constantLoop_pure (law_constantLoop_succ n), two, linearExponent]
    change (2 : ℂ) - algebraMap (algebraicClosure ℚ ℂ) ℂ 2 = 0
    rw [map_ofNat, sub_self]

-- Negative membership must see both the initial valuation and the post-initialization law.
example : X linearExponent ∉ constantLoop.momentInvariantIdeal constantLoop_moments := by
  intro h
  have h₁ := (constantLoop.mem_momentInvariantIdeal_iff constantLoop_moments _).mp h 1
  norm_num [moment_constantLoop_pure (law_constantLoop_succ 0), two, linearExponent] at h₁

example : X linearExponent - C 2 ∉ constantLoop.momentInvariantIdeal constantLoop_moments := by
  intro h
  have h₀ := (constantLoop.mem_momentInvariantIdeal_iff constantLoop_moments _).mp h 0
  norm_num [moment_constantLoop_pure (x := 0) (by rw [PolynomialLoop.law]), linearExponent] at h₀

private noncomputable def nonnegativeBranch : PolynomialBranch 1 where
  update := X
  guard := some ⟨0, X 0, .le⟩
  weight := 1
  weight_pos := zero_lt_one
  weight_le_one := le_rfl

-- A disabled branch contributes zero, not its declared weight.
example : nonnegativeBranch.mass 0 = 1 ∧ nonnegativeBranch.mass (fun _ ↦ -1) = 0 := by
  norm_num [nonnegativeBranch, PolynomialBranch.mass, PolynomialGuard.Holds]

private noncomputable def halfBranch (i : Fin 2) : PolynomialBranch 1 where
  update := fun _ ↦ C (if i = 0 then 1 else -1)
  guard := none
  weight := 1 / 2
  weight_pos := by norm_num
  weight_le_one := by norm_num

private noncomputable def fairLoop : PolynomialLoop 1 where
  initUpdate := fun _ ↦ C 2
  Branch := Fin 2
  countable_branch := inferInstance
  branch := halfBranch
  normalized := by
    intro x
    convert (hasSum_fintype (fun i : Fin 2 ↦ (halfBranch i).mass x)) using 1
    norm_num [Fin.sum_univ_two, halfBranch, PolynomialBranch.mass]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by simp)).symm

-- The second transition uses the actual weights and updates, rather than reusing the
-- point mass at the initialized valuation or treating a reachable outcome as certain.
example : fairLoop.law 2 (fun _ ↦ 1) = 1 / 2 := by
  have hInit : fairLoop.law 1 = PMF.pure two := by
    change fairLoop.law 1 = PMF.pure (fun _ ↦ 2)
    simp [PolynomialLoop.law, fairLoop]
  rw [PolynomialLoop.law, hInit, PMF.pure_bind]
  let choices : PMF (Fin 2) := ⟨fun i ↦ (halfBranch i).mass two, fairLoop.normalized two⟩
  change choices.map (fun i j ↦ ((halfBranch i).update j).eval two) (fun _ ↦ 1) = 1 / 2
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [halfBranch, PolynomialBranch.mass, choices, funext_iff, PMF]
  rfl

end Cslib.Probability
