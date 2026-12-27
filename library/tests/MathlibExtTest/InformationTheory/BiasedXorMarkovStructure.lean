/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BiasedXorMarkovStructure
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- One fair input masks the biased bit from the output, but not conversely. The
-- pair of inputs remains dependent even after one learns that their XOR is false.
example :
    let bern := fun (p : ℝ) (i : Bool) => if i then p else 1 - p
    let P : PMF (Bool × Bool × Bool) := PMF.ofFintype (fun w => ENNReal.ofReal
        (if w.2.2 = (w.1 ^^ w.2.1) then bern (1/2) w.1 * bern (1/3) w.2.1 else 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by dsimp only [bern]; split_ifs <;> norm_num)]
      norm_num [bern, Fintype.sum_prod_type])
    let ind := fun Q : PMF (Bool × Bool) => Q = prodJoint (Q.map Prod.fst) (Q.map Prod.snd)
    ind (P.map fun w => (w.2.1, w.2.2)) ∧ ¬ ind (P.map fun w => (w.1, w.2.2)) ∧
      ∃ h, ¬ ind ((P.filter {w | w.2.2 = false} h).map fun w => (w.1, w.2.1)) := by
  intro bern P ind
  have h := biased_xor_markov_structure (1/2) (1/3)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨h.2.2.1.mpr rfl, fun e => ?_, (h.2.2.2 false).2.2⟩
  have := h.2.1.mp e
  norm_num at this
