/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.CyclicBallot
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Periodic bridges and fixed degree counts -/

open MathlibExt.Probability.GaltonWatson MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.CyclicBallot

-- Six-letter words with three leaves, two unary vertices and one binary vertex form
-- a two-root forest code exactly twenty times among the sixty words of this type.
example : (Finset.univ.filter fun x : Fin 6 → Fin 3 ↦
    (∀ j, (Finset.univ.filter fun i ↦ x i = j).card = ![3, 2, 1] j) ∧
    IsFirstPassage 2 6 (fun i ↦ (x i).val)).card = 20 := by
  let m : Fin 3 → ℕ := ![3, 2, 1]
  have h := card_firstPassage_profile (k := 2) (n := 6) (by decide) m (by decide) (by decide)
  have he : Nat.multinomial Finset.univ m = 60 := by decide
  rw [he] at h
  have hh := congrArg (fun v : ℕ ↦ v / 6) h
  simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 6), m] using hh

private abbrev a : Fin 4 → ℕ := ![1, 0, 1, 0]
private abbrev b : Fin 4 → ℕ := ![0, 1, 0, 1]
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev μ := bernoulliMeasure a b half
private abbrev E := {x ∈ (Set.univ : Set (Fin 4 → ℕ)) | (∑ i, x i) + 2 = 4}
private abbrev H := E ∩ {x | IsFirstPassage 2 4 x}

private lemma invariant : μ.map (fun x ↦ rotate x 1) = μ := by
  rw [map_bernoulliMeasure]
  have ha : rotate a 1 = b := by decide
  have hb : rotate b 1 = a := by decide
  rw [ha, hb]; unfold μ; rw [bernoulliMeasure_def, bernoulliMeasure_def]
  have he : unitInterval.toNNReal (unitInterval.symm half) = unitInterval.toNNReal half := by
    ext; norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [he, add_comm]

private lemma massE : μ E = 1 :=
  bernoulliMeasure_apply_of_mem_of_mem half E.to_countable.measurableSet
  (show a ∈ E from ⟨Set.mem_univ _, by decide⟩) (show b ∈ E from ⟨Set.mem_univ _, by decide⟩)

-- This law is not iid: consecutive entries never agree. There are four offsets but only
-- two distinct words. The ballot probability is 1/2 and the inverse mark stays uniform.
example : (μ[|E]).real {x | IsFirstPassage 2 4 x} = 1 / 2 ∧
    (((μ[|E]).bind fun x ↦ (uniformOn {r : Fin 4 | IsFirstPassage 2 4 (rotate x r.val)}).map
      (fun r ↦ (rotate x r.val, -r))).map Prod.snd) = uniformOn (Set.univ : Set (Fin 4)) := by
  have hp : μ E ≠ 0 := massE ▸ one_ne_zero
  have h := cyclic_ballot_conditional (k := 2) (by decide) μ invariant Set.univ (by simp) hp
  have hr := (cyclic_firstPassage_rerooting (k := 2) (by decide) μ invariant
    Set.univ (by simp) hp).1
  have hh : μ H ≠ 0 := by
    have ha : a ∈ H := ⟨⟨Set.mem_univ _, by decide⟩, by decide⟩
    have hb : b ∉ H := fun hb ↦ (show ¬IsFirstPassage 2 4 b by decide) hb.2
    rw [bernoulliMeasure_apply_of_mem_of_notMem half H.to_countable.measurableSet ha hb]
    intro he
    have hx := congrArg ENNReal.toReal he
    norm_num [half, unitInterval.coe_toNNReal] at hx
  have : IsProbabilityMeasure μ[|H] := cond_isProbabilityMeasure hh
  refine ⟨by convert h using 1; norm_num, ?_⟩
  rw [hr]; exact measurePreserving_snd.map_eq

end MathlibExtTest.Probability.CyclicBallot
