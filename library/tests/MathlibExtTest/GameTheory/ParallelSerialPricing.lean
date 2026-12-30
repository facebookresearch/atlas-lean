/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ParallelSerialPricing
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.NormNum

/-!
# Tests for pricing with two parallel paths and independent serial providers

With two providers on the free path and one on the congestible path, both path flows are one
half. The free path charges a total of one half; the other charges one quarter and incurs one
quarter in latency. The resulting surplus is seven eighths, while the optimum is one.
-/

namespace MathlibExtTest.GameTheory.ParallelSerialPricing

open MathlibExt.GameTheory.SelfishRouting Set

private abbrev n (i : Bool) : ℕ := if i then 0 else 1

private noncomputable abbrev delay (i : Bool) (_ : Fin (n i + 1)) (t : ℝ) : ℝ :=
  if i then t / 2 else 0

private noncomputable abbrev toll (i : Bool) (_ : Fin (n i + 1)) : ℝ := 1 / 4

private theorem equilibrium :
    IsStrictSerialEquilibrium delay 1 1 toll (fun _ => 1 / 2) := by
  convert (strictSerialEquilibrium_twoPaths 1).1 using 1
  · funext i j
    cases i <;> norm_num [toll]
  · funext i
    cases i <;> norm_num

example : serialPrice toll false = 1 / 2 ∧ serialLatency delay true (1 / 2) = 1 / 4 := by
  norm_num [serialPrice, serialLatency, toll, delay, n]

example : serialDeviation toll false 1 (3 / 4) false = 1 ∧
    serialDeviation toll false 1 (3 / 4) true = 1 / 4 := by
  norm_num [serialDeviation, serialPrice, toll, n]

example : pricedSocialSurplus (serialLatency delay) 1 (fun _ => 1 / 2) = 7 / 8 := by
  norm_num [pricedSocialSurplus, serialLatency, delay, n]

/-- **Half-surplus comparison on a three-link network.** With two free serial links in parallel
with one link of delay $t/2$, flows of $1/2$ on both paths give at least half the surplus of
every feasible flow at unit demand and reservation utility. -/
public theorem twoPathComparison (y : Bool → ℝ) (hy : y ∈ pricedFeasible 1) :
    let L := fun (i : Bool) (t : ℝ) => if i then t / 2 else 0
    pricedSocialSurplus L 1 y ≤ 2 * pricedSocialSurplus L 1 (fun _ => 1 / 2) := by
  have hL : serialLatency delay = fun i t => if i then t / 2 else 0 := by
    funext i t
    dsimp only [serialLatency]
    cases i <;> simp [delay, n]
  dsimp only
  rw [← hL]
  apply strictSerialSurplus_half equilibrium (by norm_num) _ _ _ _ hy
  · intro i j
    cases i
    · exact convexOn_const _ (convex_Ici _)
    · refine ⟨convex_Ici _, ?_⟩
      intro u _ v _ a b _ _ _
      change (a * u + b * v) / 2 ≤ a * (u / 2) + b * (v / 2)
      exact le_of_eq (by ring)
  · intro i j u _ v _ huv
    cases i
    · exact le_rfl
    · exact div_le_div_of_nonneg_right huv (by norm_num)
  · intro i j
    cases i <;> norm_num [delay]
  · intro i j
    cases i
    · exact (differentiable_const _).differentiableOn
    · exact (differentiable_id.div_const _).differentiableOn

example : IsSerialEquilibrium (n := fun _ : Bool => 1) (fun _ _ _ => 0) 1 1
    (fun _ _ => 1) (fun _ => 0) := weakSerialSurplus_zero.1

example : ∃ (k : Bool → ℕ) (ℓ : (i : Bool) → Fin (k i + 1) → ℝ → ℝ)
    (p : (i : Bool) → Fin (k i + 1) → ℝ) (x : Bool → ℝ),
    IsStrictSerialEquilibrium ℓ 1 1 p x ∧ (∑ i, x i) = 1 ∧
      pricedSocialSurplus (serialLatency ℓ) 1 x < 51 / 100 := by
  obtain ⟨k, ℓ, p, x, y, -, he, hx, -, -, hone, hlt⟩ :=
    strictSerialSurplus_half_tight (ε := 1 / 100) (by norm_num)
  refine ⟨k, ℓ, p, x, he, hx, ?_⟩
  linarith [show _ < _ from hlt, hone]

/-- **A delay with a corner at zero.** For one link of latency $|t|$, unit demand, and reservation
utility $2$, unit price and flow form a strict equilibrium. The half-surplus comparison applies
although this extension of the latency to negative flows is not differentiable at zero. -/
public theorem absDelayComparison (y : Unit → ℝ) (hy : y ∈ pricedFeasible 1) :
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
      pricedSocialSurplus (fun _ : Unit => abs) 2 y ≤
        2 * pricedSocialSurplus (fun _ : Unit => abs) 2 (fun _ => 1) := by
  let ℓ := fun (_ : Unit) (_ : Fin 1) => (abs : ℝ → ℝ)
  let p := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)
  have hL : serialLatency (n := fun _ => 0) ℓ = fun _ => abs := by
    funext i t
    change (∑ _ : Fin 1, |t|) = |t|
    simp
  have hP : serialPrice (n := fun _ => 0) p = fun _ => 1 := by
    funext i
    change (∑ _ : Fin 1, (1 : ℝ)) = 1
    simp
  have hm : MonotoneOn (abs : ℝ → ℝ) (Ici 0) := fun _ hu _ hv huv => by
    simpa [abs_of_nonneg hu, abs_of_nonneg hv] using huv
  have he : IsStrictSerialEquilibrium (n := fun _ => 0) ℓ 1 2 p (fun _ => 1) := by
    refine ⟨fun _ _ => zero_le_one, ?_, ?_⟩
    · rw [hL, hP]
      apply isPricedWardrop_of_level (L := 2) (fun _ => continuous_abs.continuousOn) (fun _ => hm)
      all_goals norm_num
    intro i j q hq hne z hz
    obtain ⟨-, -, -, hz0, -, hused, -⟩ := isPricedWardrop_iff.mp hz
    change q ≠ 1 at hne
    change q * z i < 1 * 1
    rcases (hz0 i).eq_or_lt with hzero | hpos
    · simp [← hzero]
    have hcap := (hused i hpos).2
    dsimp only [serialDeviation] at hcap
    rw [hL, hP, Function.update_self] at hcap
    have hbound : z i ≤ 2 - q := by simpa [p, abs_of_pos hpos, le_sub_iff_add_le] using hcap
    nlinarith [mul_le_mul_of_nonneg_left hbound hq, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  refine ⟨not_differentiableAt_abs_zero, ?_⟩
  rw [← hL]
  apply strictSerialSurplus_half he (by norm_num) _ (fun _ _ => hm) (fun _ _ => abs_zero) _ hy
  · exact fun _ _ => (convexOn_id (convex_Ici _)).congr fun _ ht => (abs_of_nonneg ht).symm
  · exact fun _ _ => differentiable_id.differentiableOn.congr fun _ ht => abs_of_nonneg ht

end MathlibExtTest.GameTheory.ParallelSerialPricing
