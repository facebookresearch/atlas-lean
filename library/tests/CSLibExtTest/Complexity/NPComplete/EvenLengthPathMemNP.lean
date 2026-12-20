/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EvenLengthPathMemNP

/-!
# EVEN LENGTH PATH on noncanonical inputs

The first arc `0 → 2` uses `[false]` for `2` instead of `[false, true]`. In one input the
next arc starts at the same vertex, completing an even path. In the other input the next
arc repeats the first, making the instance malformed despite the equal terminals.
-/

namespace CSLibExtTest.Complexity.NPComplete.EvenLengthPathMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

private def raw (a : ℕ × ℕ) (t : ℕ) : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (delimit (delimit [] ++ [false]) ++
    delimit (bitEncode a)) ++ bitEncode ((0, t) : ℕ × ℕ)

private theorem accepted : evenLengthPathDec (raw (2, 1) 1) = true := by
  let i : EvenLengthPathInstance := (3, [(0, 2), (2, 1)], 0, 1)
  have hx : bitDecode (raw (2, 1) 1) = some i := by decide
  simp only [evenLengthPathDec, hx, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, 0, 1, rfl, rfl, [0, 2, 1],
    ⟨?_, by simp, rfl, rfl⟩, by decide, by decide⟩
  change List.IsChain (fun x y : Fin 3 => (x.val, y.val) ∈ [(0, 2), (2, 1)]) [0, 2, 1]
  decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (raw (2, 1) 1).length ∧ R (raw (2, 1) 1, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (raw (0, 2) 0).length ∧ R (raw (0, 2) 0, w) = true := by
  obtain ⟨p, R, hR, h⟩ := evenLengthPath_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, ?_⟩
  rw [← h]
  let i : EvenLengthPathInstance := (3, [(0, 2), (0, 2)], 0, 0)
  have hx : bitDecode (raw (0, 2) 0) = some i := by decide
  have hw : ¬ WellFormed i := by unfold WellFormed; decide
  simp [evenLengthPathDec, hx, hw]

end CSLibExtTest.Complexity.NPComplete.EvenLengthPathMemNP
