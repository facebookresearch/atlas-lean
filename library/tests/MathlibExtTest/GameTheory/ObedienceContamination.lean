/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ObedienceContamination
import Mathlib.Tactic

open MathlibExt.GameTheory.ObedienceContamination

-- Unit baseline slack and worst slack minus two give threshold one third.
example : (1 - 1 / 3 : ℝ) * 1 + (1 / 3) * (-2)=0 ∧ (1 - 1 / 2 : ℝ) * 1 + (1 / 2) * (-2)<0 := by
  norm_num
example : Obeys (fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else -2)
    (fun b => if b then 1 else 0) := by intro j; norm_num

namespace ObedienceContaminationTest
open Finset

private def gT : Unit → Bool → ℝ := fun _ b => if b then 1 else -2
private def pT : Bool → ℝ := fun b => if b then 1 else 0
private theorem baseT : Obeys gT pT := by intro j; simp [gT, pT]
private theorem lowT : ∀ (j : Unit) (b : Bool), gT j ((fun _ => false) j) ≤ gT j b := by
  intro j b; cases b <;> norm_num [gT]

-- `worst`: at contamination one third the least slack is `(1 - 1/3) * 1 + 1/3 * (-2) = 0`.
example : IsLeast {v : ℝ | ∃ q : Bool → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      v = ∑ i, ((1 - 1 / 3) * pT i + 1 / 3 * q i) * gT () i} 0 := by
  have h := worst pT (gT ()) (1 / 3) (by norm_num) false (lowT ())
  have e : (1 - 1 / 3 : ℝ) * (∑ i, pT i * gT () i) + 1 / 3 * gT () false = 0 := by
    simp [pT, gT]; norm_num
  simpa only [e] using h

-- `safe_iff`: contamination one third is safe against every contaminating law ...
example : ∀ q : Bool → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
    Obeys gT (fun i => (1 - 1 / 3) * pT i + 1 / 3 * q i) := by
  refine (safe_iff pT gT baseT (fun _ => false) lowT (1 / 3) ⟨by norm_num, by norm_num⟩).2 ?_
  intro j _; simp [pT, gT]; norm_num

-- ... and contamination one half is not.
example : ¬ ∀ q : Bool → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
    Obeys gT (fun i => (1 - 1 / 2) * pT i + 1 / 2 * q i) := by
  intro h
  have := (safe_iff pT gT baseT (fun _ => false) lowT (1 / 2) ⟨by norm_num, by norm_num⟩).1 h ()
    (by norm_num [gT])
  norm_num [pT, gT] at this

end ObedienceContaminationTest
