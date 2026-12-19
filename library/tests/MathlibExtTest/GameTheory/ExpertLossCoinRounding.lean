/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExpertLossCoinRounding
import Mathlib.Tactic

/-! # Tests for coin rounding of expert losses -/

open MeasureTheory Convexity
open MathlibExt.GameTheory.ExpertLossCoinRounding
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail
open scoped unitInterval

-- A binary policy selects expert 0 in the second round exactly when the first bit of expert 0
-- was true. Its averaged weight on expert 0 must be that earlier bit's bias, even at 0 and 1.
private noncomputable def switchPolicy : Policy 2 2 Bool := fun t h =>
  if ht : 0 < t then
    if h ⟨(0, 0), ht⟩ then StdSimplex.single 0 else StdSimplex.single 1
  else StdSimplex.single 0

example (p : Past 2 (1 : Fin 2) → I) :
    (averagePolicy switchPolicy 1 p).weights 0 = (p ⟨(0, 0), by decide⟩ : ℝ) := by
  let k : Past 2 (1 : Fin 2) := ⟨(0, 0), by decide⟩
  change (∫ b, (switchPolicy 1 b).weights 0 ∂randomSubsetLaw p) = (p k : ℝ)
  rw [← integral_coordVar p k]
  apply integral_congr_ae (.of_forall fun b => ?_)
  cases hb : b k <;> simp [switchPolicy, coordVar, k, show (0 : Fin 2) < 1 by decide] at hb ⊢ <;>
    simp [hb]

-- With one round and two independent fair coins, the best expert loses only if both bits are
-- true: its expected loss is 1/4, strictly less than the unrounded comparator 1/2.
example :
    let p : Fin 1 × Fin 2 → I := fun _ => ⟨1 / 2, by constructor <;> norm_num⟩
    (∫ b, bestLoss (fun k => coordVar k b) ∂randomSubsetLaw p) = 1 / 4 ∧
      bestLoss (fun k => (p k).val) = 1 / 2 := by
  classical
  intro p
  let S := containsEvent (Finset.univ : Finset (Fin 1 × Fin 2))
  have he (b : Fin 1 × Fin 2 → Bool) : bestLoss (fun k => coordVar k b) = S.indicator 1 b := by
    by_cases h : b ∈ S
    · have hall : ∀ k, b k = true := fun k => h k (Finset.mem_univ _)
      simp [bestLoss, coordVar, hall, Set.indicator_of_mem h]
    · have hn : ¬ ∀ k, b k = true := fun ha => h (fun k _ => ha k)
      obtain ⟨⟨t, i⟩, hi⟩ := not_forall.mp hn
      have ht : t = 0 := Subsingleton.elim ..
      subst t
      rw [Set.indicator_of_notMem h]
      refine le_antisymm ((Finite.ciInf_le _ i).trans_eq ?_) (le_ciInf fun j => ?_)
      · simp [coordVar, hi]
      · simp only [Fin.sum_univ_one, coordVar]; split <;> norm_num
  constructor
  · simp_rw [he]
    rw [integral_indicator_one (measurableSet_containsEvent _), randomSubsetLaw_real_containsEvent]
    norm_num [p]
  · simp [bestLoss, p]
