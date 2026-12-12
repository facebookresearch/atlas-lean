/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.RewindingBoundedAtoms
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for rewinding with bounded challenge atoms

We enumerate the outcomes for biased challenges, for fresh randomized answers from a shared
state, and for deterministic but state-dependent challenges with a uniform marginal law.
The theorem clients use challenge-dependent acceptance and a continuous shared state,
respectively.
-/

namespace Cslib.Crypto.FrameworkTests.RewindingBoundedAtoms

open Cslib.Crypto.Framework Cslib.Probability.PMF MeasureTheory
open scoped ENNReal NNReal

private noncomputable def biased (s : Bool) : PMF Bool :=
  PMF.ofFintype (fun t => ((if t = s then 3 / 4 else 1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.coe_one, ← ENNReal.ofNNReal_finsetSum]
    congr 1
    cases s <;> norm_num [Fintype.sum_bool])

local notation "coin" => uniformOfFintype Bool

private theorem biased_mass (s t : Bool) :
    (biased s t).toReal = if t = s then 3 / 4 else 1 / 4 := by
  cases s <;> cases t <;> norm_num [biased, PMF.ofFintype_apply]

private theorem coin_mass (b : Bool) : (coin b).toReal = 1 / 2 := by
  norm_num [uniformOfFintype_apply]

private theorem winProb_map_bool (p : PMF Bool) (f : Bool → Bool) :
    winProb (p.map f) = ∑ b, (p b).toReal * (if f b then 1 else 0) := by
  rw [← PMF.bind_pure_comp, winProb_bind, tsum_fintype]
  simp only [Function.comp_apply, winProb_pure]

private theorem winProb_coin : winProb coin = 1 / 2 := by
  calc
    winProb coin = winProb ((coin).map id) := congrArg winProb (PMF.map_id coin).symm
    _ = 1 / 2 := by norm_num [winProb_map_bool, Fintype.sum_bool, coin_mass]

-- These games test the sampled answers directly, before pushing them forward to success bits.
private noncomputable def oneGame (X : PMF Bool) (C answer : Bool → PMF Bool)
    (ok : Bool → Bool → Bool) : PMF Bool :=
  X.bind fun s => (C s).bind fun _ => (answer s).map (ok s)

private noncomputable def twoGame (X : PMF Bool) (C answer : Bool → PMF Bool)
    (ok : Bool → Bool → Bool) : PMF Bool :=
  X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
    (answer s).bind fun a => (answer s).map fun a' => ok s a && ok s a' && decide (t ≠ t')

-- All challenges pass. Only the two off-diagonal pairs contribute, each with mass 3/16.
example : winProb (oneGame (PMF.pure true) biased (fun _ => PMF.pure true) (fun _ a => a)) = 1 ∧
    winProb (twoGame (PMF.pure true) biased (fun _ => PMF.pure true) (fun _ a => a)) = 3 / 8 := by
  norm_num [oneGame, twoGame, PMF.pure_bind, PMF.pure_map, winProb_bind, tsum_fintype,
    Fintype.sum_bool, biased_mass]

-- Only the true state can pass. In that state both independent answer coins must be true,
-- so the pair probability is (1/2) * (3/8) * (1/4), not (1/2) * (3/8) * (1/2).
example : winProb (oneGame coin biased (fun _ => coin) (· && ·)) = 1 / 4 ∧
    winProb (twoGame coin biased (fun _ => coin) (· && ·)) = 3 / 64 := by
  norm_num [oneGame, twoGame, winProb_map_bool, winProb_bind, tsum_fintype,
    Fintype.sum_bool, biased_mass, coin_mass]

-- A uniform marginal does not bound the conditional atoms: the challenge equals the shared state.
-- Both trials always pass, but the pair never has distinct challenges.
example : (∀ t : Bool, (((coin).bind PMF.pure) t).toReal ≤ 1 / 2) ∧
    winProb (oneGame coin PMF.pure (fun _ => PMF.pure true) (fun _ a => a)) = 1 ∧
    winProb (twoGame coin PMF.pure (fun _ => PMF.pure true) (fun _ a => a)) = 0 := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simp [PMF.bind_pure]
  · simp [oneGame, PMF.pure_map, PMF.bind_const]
  · simp [twoGame, PMF.pure_bind, PMF.pure_map, PMF.bind_const]

-- The uniform, deterministic case is sharp: two fair challenges differ half the time.
example : winProb ((coin).bind fun t => (coin).map fun t' => decide (t ≠ t')) = 1 / 2 := by
  norm_num [winProb_bind, winProb_map_bool, tsum_fintype, Fintype.sum_bool, coin_mass]

private noncomputable def accept (t : Bool) : PMF Bool := if t then PMF.pure true else coin

private noncomputable def acceptOnce : PMF Bool := (coin).bind accept

private noncomputable def acceptTwice : PMF Bool :=
  (coin).bind fun t => (coin).bind fun t' =>
    (accept t).bind fun b => (accept t').map fun b' => b && b' && decide (t ≠ t')

-- The two challenges have respective success probabilities 1/2 and 1.
-- The mean is (1/2 + 1)/2, and each ordering of the distinct pair contributes 1/8.
private theorem accept_probs : winProb acceptOnce = 3 / 4 ∧ winProb acceptTwice = 1 / 4 := by
  norm_num [acceptOnce, acceptTwice, accept, winProb_bind, winProb_map_bool, tsum_fintype,
    Fintype.sum_bool, coin_mass, PMF.pure_bind, winProb_coin]

example : (3 / 4 : ℝ) ^ 2 - 1 / 2 * (3 / 4) ≤ 1 / 4 ∧
    (3 / 4 : ℝ) ≤ 1 / 2 + Real.sqrt (1 / 4) := by
  have h := sq_sub_mul_le_winProb_rewind_of_atom_le (Measure.dirac ())
    (fun _ => coin) (fun _ => accept) (1 / 2) (fun _ => measurable_const)
    (fun _ => measurable_const) (Filter.Eventually.of_forall fun _ t => (coin_mass t).le)
  dsimp only at h
  simp only [integral_dirac] at h
  -- Match both of the theorem's probabilities to the independently computed games.
  have he : (∑ t : Bool, (coin t).toReal * winProb (accept t)) = winProb acceptOnce := by
    rw [acceptOnce, winProb_bind, tsum_fintype]
  have hd : (∑ t : Bool, ∑ t' ∈ Finset.univ.erase t,
      ((coin t).toReal * winProb (accept t)) * ((coin t').toReal * winProb (accept t'))) =
      winProb acceptTwice := by
    rw [accept_probs.2]
    norm_num [Fintype.sum_bool, accept, coin_mass, winProb_coin]
  rw [he, hd, accept_probs.1, accept_probs.2] at h
  exact h

-- A genuinely continuous shared state law, with swapped challenge masses across its midpoint.
example : (1 : ℝ) ^ 2 - (3 / 4) * 1 ≤ 3 / 8 ∧ (1 : ℝ) ≤ 3 / 4 + Real.sqrt (3 / 8) := by
  let X : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let : IsProbabilityMeasure X := ⟨by simp [X, Real.volume_Icc]⟩
  let C (s : ℝ) := if s ≤ 1 / 2 then biased true else biased false
  have hC (t : Bool) : Measurable fun s => (C s t).toReal := by
    convert (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const : Measurable fun s : ℝ => if s ≤ 1 / 2 then (biased true t).toReal
        else (biased false t).toReal) using 1
    funext s
    by_cases hs : s ≤ 1 / 2
    · simp only [C, ite_eq_left hs]
    · simp only [C, ite_eq_right hs]
  have hκ : ∀ᵐ s ∂X, ∀ t, (C s t).toReal ≤ (3 / 4 : ℝ) :=
    Filter.Eventually.of_forall fun s t => by
      by_cases hs : s ≤ 1 / 2 <;> cases t <;> norm_num [C, hs, biased_mass]
  have h := sq_sub_mul_le_winProb_rewind_of_atom_le X C (fun _ _ => PMF.pure true)
    (3 / 4) hC (fun _ => measurable_const) hκ
  dsimp only at h
  have he (s : ℝ) : (∑ t : Bool, (C s t).toReal * winProb (PMF.pure true)) = 1 := by
    by_cases hs : s ≤ 1 / 2 <;> norm_num [Fintype.sum_bool, C, hs, biased_mass]
  have hd (s : ℝ) : (∑ t : Bool, ∑ t' ∈ Finset.univ.erase t,
      ((C s t).toReal * winProb (PMF.pure true)) * ((C s t').toReal * winProb (PMF.pure true))) =
      3 / 8 := by
    by_cases hs : s ≤ 1 / 2 <;> norm_num [Fintype.sum_bool, C, hs, biased_mass]
  simpa only [he, hd, integral_const, probReal_univ, one_smul] using h

end Cslib.Crypto.FrameworkTests.RewindingBoundedAtoms
