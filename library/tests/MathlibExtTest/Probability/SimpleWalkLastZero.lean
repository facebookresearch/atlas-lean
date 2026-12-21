/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleWalkLastZero
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Exact last-zero probabilities for four tosses and the first-return tail -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleWalkLastZero Filter Set
open ProbabilityTheory.SimpleRandomWalkMaximum (walkPosition)
open scoped Topology

namespace MathlibExtTest.Probability.SimpleWalkLastZero

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half)
private abbrev X (i : ℕ) (ω : ℕ → Bool) := ω i
private abbrev S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
private noncomputable abbrev R := hittingAfter S {0} 1
private lemma hm (i) : Measurable (X i) := measurable_pi_apply i
private lemma hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma hl (i) : HasLaw (X i) (bernoulliMeasure true false half) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half) i).hasLaw

-- The endpoints carry more mass than the midpoint. Tied visits go to the last one.
example : P.real {ω | lastZero X 4 ω = 0} = 3 / 8 ∧ P.real {ω | lastZero X 4 ω = 2} = 1 / 4 ∧
    P.real {ω | lastZero X 4 ω = 4} = 3 / 8 ∧ P.real {ω | lastZero X 4 ω = 1} = 0 := by
  have h := lastZero_law hm hi hl 2
  have odd : {ω | lastZero X 4 ω = 1} = ∅ := by
    apply eq_empty_iff_forall_notMem.2; intro ω he
    obtain ⟨k, _, hk⟩ := h.2.2.1 ω
    change lastZero X 4 ω = 2 * k at hk
    change lastZero X 4 ω = 1 at he; omega
  rw [odd]; refine ⟨?_, ?_, ?_, by simp⟩
  · convert h.2.2.2 0 (by decide) using 1
    norm_num [Nat.centralBinom, Nat.choose]
  · convert h.2.2.2 1 (by decide) using 1
    norm_num [Nat.centralBinom, Nat.choose]
  · convert h.2.2.2 2 (by decide) using 1
    norm_num [Nat.centralBinom, Nat.choose]

-- Zero horizon includes just the initial visit. The signs on a positive path never return.
example (ω : ℕ → Bool) : lastZero X 0 ω = 0 := by simp [lastZero]
example (m : ℕ) : lastZero X m (fun _ ↦ true) = 0 := by
  rw [lastZero, Nat.findGreatest_eq_iff]; simp [walkPosition, X]; omega

-- The first strictly positive return has occurred by time six with probability 11/16.
example : P.real {ω | (6 : WithTop ℕ) < R ω} = 5 / 16 := by
  convert (firstReturn_tail hm hi hl).1 3 using 1
  norm_num [Nat.centralBinom, Nat.choose]

end MathlibExtTest.Probability.SimpleWalkLastZero
