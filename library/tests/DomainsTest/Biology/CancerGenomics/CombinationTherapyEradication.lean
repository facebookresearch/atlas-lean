/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CombinationTherapyEradication

/-! # Tests for eradication under combination therapy -/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.CombinationTherapyResistance
open WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted

namespace DomainsTest.Biology.CancerGenomics.CombinationTherapyEradication

-- With no drugs and immediate treatment, the initial cell is already fully resistant.
private noncomputable def immediate : Params 0 := ⟨1, fun _ => 0, 2, 1, 1, 2, 1⟩

private lemma immediate_valid : immediate.IsValid := by
  constructor <;> norm_num [immediate]

private lemma initial_eq_resistant : (initial immediate.M : State 0) = resistantStart 1 := by
  apply Prod.ext
  · simp [initial, resistantStart, mark]
  · simp [initial, immediate, mark, total, Finset.sum_pi_single', resistantStart]
    exact Subsingleton.elim _ _

-- Both sides of the criterion have probability 1/2 here, rather than zero or one.
example : inputLaw immediate {ω | ∃ n, ∀ m ≥ n,
    (ctmcJumpChain (initial immediate.M) ω m).1 univ = 0} = ENNReal.ofReal (1 / 2) := by
  calc _ = inputLaw immediate {ω | ∃ n, total (ctmcJumpChain (initial immediate.M) ω n) = 0} :=
          measure_congr ((ae_eradicated_iff immediate immediate_valid).mono fun _ h => h.symm)
    _ = _ := by
      rw [initial_eq_resistant, extinctionProb_resistant immediate_valid]
      norm_num [immediate]

-- Almost sure cannot be replaced by pointwise: successive divisions without mutation can
-- leave the fully resistant count at zero on an infinite path with no eradication.
example (p : Params 2) : ∃ ω : ℕ → (State 2 → State 2) × ℝ,
    (∀ n, total (ctmcJumpChain (initial p.M) ω n) ≠ 0) ∧
      ∀ n, (ctmcJumpChain (initial p.M) ω n).1 univ = 0 := by
  let ω : ℕ → (State 2 → State 2) × ℝ := fun _ => (afterEvent p (∅, some ∅), 1)
  have hne : (univ : CellType 2) ≠ ∅ := by decide
  have h n : (ctmcJumpChain (initial p.M) ω n).1 ∅ = n + 1 ∧
      (ctmcJumpChain (initial p.M) ω n).1 univ = 0 := by
    induction n with
    | zero => simp [ctmcJumpChain, initial, mark, hne]
    | succ n ih => simp [ctmcJumpChain, ω, afterEvent, mark, hne, ih]
  refine ⟨ω, fun n hz => ?_, fun n => (h n).2⟩
  have hzero := (Finset.sum_eq_zero_iff.mp hz) ∅ (mem_univ _)
  rw [(h n).1] at hzero
  omega

end DomainsTest.Biology.CancerGenomics.CombinationTherapyEradication
