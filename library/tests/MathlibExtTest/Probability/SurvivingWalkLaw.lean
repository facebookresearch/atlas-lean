/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SurvivingWalkLaw
import Mathlib.Data.Fin.VecNotation

/-! # Survival biases a move even before the first nontrivial mask

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.2, Claim 4.20, p. 96: the book counts survival for a
fixed mask. This two-step varying-mask chain and its conditional probabilities are examples
provided here. -/

namespace SurvivingWalkLawTests

open MathlibExt.Probability.SurvivingWalk MathlibExt.Probability.InhomogeneousPathSums Finset
open scoped NNReal ENNReal

private noncomputable def μ (_ : Bool) : ℝ≥0 := 1 / 2
private noncomputable def K (i : ℕ) (u v : Bool) : ℝ≥0 :=
  if i = 0 then (if u then (if v then 1 else 0) else 1 / 2)
  else if u = v then 3 / 4 else 1 / 4
private def A (i : ℕ) : Finset Bool := if i = 2 then {true} else univ

private lemma hm : ∑ u, μ u = 1 := by norm_num [Fintype.sum_bool, μ]
private lemma hK (i : ℕ) (u : Bool) : ∑ v, K i u v = 1 := by
  by_cases hi : i = 0 <;> cases u <;> norm_num [Fintype.sum_bool, K, hi]
private lemma normalizer : mass μ K A 2 = 5 / 8 := by
  norm_num [mass, h, backwardVec, killed, μ, K, A, Fintype.sum_bool]

-- Both next states are allowed at time 1. From false the original next draw is fair;
-- conditioned on surviving the time-2 mask, true is three times as likely as false.
example : A 1 = univ ∧ K 0 false true = 1 / 2 ∧ (bridge μ K A 2).2 0 false true = 3 / 4 ∧
    (bridge μ K A 2).1 false = 2 / 5 := by
  norm_num [bridge, normalizer, h, backwardVec, killed, A, μ, K, Fintype.sum_bool]

-- The last transition kills paths ending in false. The actual surviving path PMF assigns
-- false,true,true mass 3/10 and its intermediate true marginal is 9/10.
example : ∃ L : PMF (Fin 3 → Bool), L ![false, true, true] = (3 / 10 : ℝ≥0∞) ∧
    (L.map (fun w ↦ w 1)) true = (9 / 10 : ℝ≥0∞) := by
  obtain ⟨L, hpath, hmarg⟩ := exists_law μ K A 2 (by rw [normalizer]; norm_num)
  refine ⟨L, ?_, ?_⟩
  · rw [hpath, (bridge_paths μ K A 2).1, normalizer]
    have hw : ∀ i : Fin 3, (![false, true, true] : Fin 3 → Bool) i ∈ A i.val := by decide +kernel
    rw [ite_eq_left hw]
    norm_num [pathWeight, Fin.prod_univ_two, μ, K, ENNReal.coe_div]
  · have h1 := hmarg (1 : Fin 3) true
    rw [h1, normalizer]
    norm_num [forwardVec, h, backwardVec, killed, μ, K, A, Fintype.sum_bool, ENNReal.coe_div]

-- An empty terminal mask gives no conditioned probability law, only zero bridge weights.
example : let masks : ℕ → Finset Bool := fun _ ↦ ∅
    mass μ K masks 2 = 0 ∧ (∑ u, (bridge μ K masks 2).1 u) = 0 ∧
      (∑ v, (bridge μ K masks 2).2 0 true v) = 0 := by
  intro masks
  have hz : mass μ K masks 2 = 0 := by simp [mass, h, backwardVec, killed, masks]
  obtain ⟨_, hs, hr, _⟩ := normalization μ K masks 2 hm hK
  refine ⟨hz, by simpa [hz] using hs, ?_⟩
  simpa [h, backwardVec, killed, masks] using hr 0 (by decide) true

end SurvivingWalkLawTests
