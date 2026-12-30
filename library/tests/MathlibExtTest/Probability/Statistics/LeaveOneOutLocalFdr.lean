/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LeaveOneOutLocalFdr
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the leave-one-out corrected estimators of the local false discovery rate

* One feature: the likelihood of the other features is the empty product `1`, so every pair
  `(θ, π₀)` with `π₀ ∈ [0, 1]` is an MDL estimate, and every `θ` is a leave-one-out estimate at
  every leave-zero-out null proportion.
* Two features, parameters in `Bool` (`false` is the null parameter) and statistics in `Fin 3`:
  the null mass function is `1/3` at each point and the alternative one is `(1/6, 1/6, 2/3)`.
  The statistics are `t = (2, 0)`, so feature `0` looks affected and feature `1` null.
  * The likelihood of `(true, π₀)` is `(2 - π₀)(1 + π₀) / 18`, largest at `π₀ = 1/2` with value
    `1/8`, above the value `1/9` of the null parameter: `(true, 1/2)` is the only leave-zero-out
    estimate, and it gives feature `1` the local false discovery rate `2/3`.
  * Without feature `1` the likelihood of `(true, π₀)` is `(2 - π₀) / 3`: `(true, 0)` is the only
    MDL estimate for feature `1`, and it gives feature `1` the local false discovery rate `0`.
    It stays an MDL estimate when the statistic of feature `1` changes.
  * `(true, 1/2)` is a leave-one-out estimate for feature `1`.
  * The labelled likelihood is largest at `θ = true` with feature `0` labelled affected and
    feature `1` null, with value `2/9 = exp (-codelength sum)`; so `true` minimizes the codelength
    sum and `false` does not.
* Every two-groups model gives the plug-in local false discovery rate of its own densities.
-/

@[expose] public section

open Finset
open MathlibExt.Probability.Statistics.TwoGroupsTesting
open MathlibExt.Probability.Statistics.LeaveOneOutLocalFdr

namespace MathlibExtTest.Probability.Statistics.LeaveOneOutLocalFdr

/-! ### One feature -/

/-- **One feature, MDL.** With a single feature, every `(θ, π₀)` with `π₀ ∈ [0, 1]` is an MDL
estimate for it. -/
example {Θ X : Type*} (g : Θ → X → ℝ) (θ₀ θ : Θ) (t : Fin 1 → X) {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1) : IsMDLEstimate g θ₀ t 0 θ π₀ :=
  ⟨hπ₀, fun θ' π₀' _ => by simp [mixtureLikelihood]⟩

/-- **One feature, leave-one-out.** With a single feature, every `θ` is a leave-one-out estimate
at a leave-zero-out null proportion. -/
example {Θ X : Type*} (g : Θ → X → ℝ) (θ₀ θ θ'' : Θ) (t : Fin 1 → X) {π₀ : ℝ}
    (h : IsL0OEstimate g θ₀ t θ'' π₀) : IsL1OEstimate g θ₀ t 0 θ π₀ :=
  ⟨⟨θ'', h⟩, fun θ' => by simp [mixtureLikelihood]⟩

/-! ### Two features where the leave-zero-out and MDL estimates differ -/

/-- Null mass function `1/3` on `Fin 3` (parameter `false`) and alternative `(1/6, 1/6, 2/3)`
(parameter `true`). -/
private noncomputable def gEx (θ : Bool) (x : Fin 3) : ℝ :=
  if θ then (if x = 2 then 2 / 3 else 1 / 6) else 1 / 3

/-- The statistics `(2, 0)` of two features. -/
private def tEx : Fin 2 → Fin 3 := ![2, 0]

private theorem gEx_pos (θ : Bool) (j : Fin 2) : 0 < gEx θ (tEx j) := by
  unfold gEx
  split_ifs <;> norm_num

private theorem likelihood_univ (θ : Bool) (p : ℝ) :
    mixtureLikelihood gEx false tEx univ θ p =
      if θ then (2 - p) * (1 + p) / 18 else 1 / 9 := by
  cases θ <;> simp [mixtureLikelihood, Fin.prod_univ_two, gEx, tEx] <;> ring

private theorem likelihood_erase_one (θ : Bool) (p : ℝ) :
    mixtureLikelihood gEx false tEx (univ.erase 1) θ p = if θ then (2 - p) / 3 else 1 / 3 := by
  have h : (univ.erase (1 : Fin 2)) = {0} := by decide
  cases θ <;> simp [mixtureLikelihood, h, gEx, tEx] <;> ring

/-- **Leave-zero-out estimate.** `(true, 1/2)` is a leave-zero-out estimate. -/
private theorem isL0OEstimate_example : IsL0OEstimate gEx false tEx true (1 / 2) := by
  refine ⟨by norm_num, fun θ' p _ => ?_⟩
  rw [likelihood_univ, likelihood_univ]
  cases θ' <;> simp <;> nlinarith [sq_nonneg (2 * p - 1)]

/-- **Only leave-zero-out estimate.** `(true, 1/2)` is the only leave-zero-out estimate. -/
private theorem isL0OEstimate_example_iff (θ : Bool) (p : ℝ) :
    IsL0OEstimate gEx false tEx θ p ↔ θ = true ∧ p = 1 / 2 := by
  refine ⟨fun ⟨_, hmax⟩ => ?_, fun ⟨hθ, hp⟩ => hθ ▸ hp ▸ isL0OEstimate_example⟩
  have h := hmax true (1 / 2) (by norm_num)
  rw [likelihood_univ, likelihood_univ] at h
  cases θ
  · norm_num at h
  · simp only [ite_true] at h
    have hsq : (2 * p - 1) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact ⟨rfl, by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hsq]⟩

/-- **MDL estimate.** `(true, 0)` is an MDL estimate for feature `1`. -/
private theorem isMDLEstimate_example : IsMDLEstimate gEx false tEx 1 true 0 := by
  refine ⟨by norm_num, fun θ' p hp => ?_⟩
  rw [likelihood_erase_one, likelihood_erase_one]
  cases θ' <;> simp <;> linarith [hp.1]

/-- **Only MDL estimate.** `(true, 0)` is the only MDL estimate for feature `1`. -/
private theorem isMDLEstimate_example_iff (θ : Bool) (p : ℝ) :
    IsMDLEstimate gEx false tEx 1 θ p ↔ θ = true ∧ p = 0 := by
  refine ⟨fun ⟨hp, hmax⟩ => ?_, fun ⟨hθ, hp⟩ => hθ ▸ hp ▸ isMDLEstimate_example⟩
  have h := hmax true 0 (by norm_num)
  rw [likelihood_erase_one, likelihood_erase_one] at h
  cases θ
  · norm_num at h
  · simp only [ite_true] at h
    exact ⟨rfl, by linarith [hp.1]⟩

/-- **The two estimates of the local false discovery rate of feature `1` differ.** Every
leave-zero-out estimate gives feature `1` the value `2/3`, and every MDL estimate for feature `1`
gives it `0`. -/
example (θ θ' : Bool) (p p' : ℝ) (h : IsL0OEstimate gEx false tEx θ p)
    (h' : IsMDLEstimate gEx false tEx 1 θ' p') :
    mixtureLocalFdr gEx false θ p (tEx 1) = 2 / 3 ∧
      mixtureLocalFdr gEx false θ' p' (tEx 1) = 0 := by
  obtain ⟨rfl, rfl⟩ := (isL0OEstimate_example_iff θ p).1 h
  obtain ⟨rfl, rfl⟩ := (isMDLEstimate_example_iff θ' p').1 h'
  constructor
  · norm_num [mixtureLocalFdr, gEx, tEx]
  · simp [mixtureLocalFdr]

/-- **The MDL estimate ignores the statistic of its feature.** `(true, 0)` stays an MDL estimate
for feature `1` when that feature's statistic becomes `2`. -/
example : IsMDLEstimate gEx false (Function.update tEx 1 2) 1 true 0 :=
  (isMDLEstimate_update gEx false tEx 1 2 true 0).2 isMDLEstimate_example

/-- **Leave-one-out estimate.** `(true, 1/2)` is a leave-one-out estimate for feature `1`. -/
example : IsL1OEstimate gEx false tEx 1 true (1 / 2) := by
  refine ⟨⟨true, isL0OEstimate_example⟩, fun θ' => ?_⟩
  rw [likelihood_erase_one, likelihood_erase_one]
  cases θ' <;> norm_num

/-! ### The codelength minimizer -/

private theorem labelledLikelihood_le (θ : Bool) (b : Fin 2 → Bool) :
    labelledLikelihood gEx false tEx θ b ≤ 2 / 9 := by
  simp only [labelledLikelihood, Fin.prod_univ_two]
  cases θ <;> cases h0 : b 0 <;> cases h1 : b 1 <;> norm_num [gEx, tEx]

private theorem labelledLikelihood_affected_null :
    labelledLikelihood gEx false tEx true ![false, true] = 2 / 9 := by
  norm_num [labelledLikelihood, Fin.prod_univ_two, gEx, tEx]

/-- **Largest labelled likelihood.** The largest labelled likelihood of `true` is `2/9`, which is
therefore `exp (-codelength sum)`. -/
example : Real.exp (-∑ j, min (-Real.log (gEx true (tEx j))) (-Real.log (gEx false (tEx j)))) =
    2 / 9 :=
  (isGreatest_labelledLikelihood (fun j => gEx_pos true j) (fun j => gEx_pos false j)).unique
    ⟨⟨![false, true], labelledLikelihood_affected_null⟩, by
      rintro _ ⟨b, rfl⟩
      exact labelledLikelihood_le true b⟩

/-- **Codelength minimizer.** `true` minimizes the codelength sum. -/
example : IsCodelengthMinimizer gEx false tEx true :=
  (isCodelengthMinimizer_iff (fun θ j => gEx_pos θ j) true).2
    ⟨![false, true], fun θ' b' => labelledLikelihood_affected_null ▸ labelledLikelihood_le θ' b'⟩

/-- **Not a codelength minimizer.** The null parameter `false` does not minimize the codelength
sum. -/
example : ¬ IsCodelengthMinimizer gEx false tEx false := by
  rw [isCodelengthMinimizer_iff (fun θ j => gEx_pos θ j)]
  rintro ⟨b, hb⟩
  have h := hb true ![false, true]
  rw [labelledLikelihood_affected_null] at h
  simp only [labelledLikelihood, Fin.prod_univ_two, ite_self] at h
  norm_num [gEx, tEx] at h

/-! ### Two-groups models -/

/-- **Two-groups models.** The plug-in local false discovery rate of the densities of a two-groups
model is the model's local false discovery rate. -/
example (M : TwoGroupsModel) (x : ℝ) :
    mixtureLocalFdr (fun b : Bool => if b then M.f₁ else M.f₀) false true M.π₀ x =
      M.localFdr x :=
  mixtureLocalFdr_eq_localFdr (g := fun b : Bool => if b then M.f₁ else M.f₀) (θ₀ := false)
    (θ := true) M rfl rfl rfl x

end MathlibExtTest.Probability.Statistics.LeaveOneOutLocalFdr
