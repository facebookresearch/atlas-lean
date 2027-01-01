/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.CommonCRCWFirstMaximum

/-!
# First maximum with a tie and with a single entry
-/

namespace CSLibExtTest.Parallel.CommonCRCWFirstMaximum

open Cslib.Parallel.PRAM Cslib.Parallel.PRAM.FirstMaximum

private def input (a : ℕ) : ℕ ⊕ Bool :=
  if a < 3 then .inl (if a = 0 then 2 else 7) else .inr true

-- Both 7s beat the 2, but only the first 7 keeps a zero flag.
example : ∃ out final work, CommonCRCWRun comparePair (schedule 3) input
    (fun _ r => .inr (r == 0)) out final 5 work ∧ work ≤ 45 ∧
    out 3 = .inr true ∧ out 4 = .inr false ∧ out 5 = .inr true := by
  obtain ⟨out, final, work, run, bound, _, flags⟩ :=
    firstMaximum (n := 3) (by decide) (fun i => if i.val = 0 then 2 else 7) input (by decide)
  exact ⟨out, final, work, run, bound, flags 0, flags 1, flags 2⟩

-- The self-comparison leaves the flag clear even if it starts set.
example : ∃ out final work, CommonCRCWRun comparePair (schedule 1)
    (fun a => if a = 0 then .inl (8 : ℕ) else .inr true)
    (fun _ r => .inr (r == 0)) out final 5 work ∧ work ≤ 5 ∧ out 1 = .inr false := by
  obtain ⟨out, final, work, run, bound, _, flags⟩ :=
    firstMaximum (n := 1) (by decide) (fun _ => (8 : ℕ))
      (fun a => if a = 0 then .inl 8 else .inr true) (by decide)
  exact ⟨out, final, work, run, bound, flags 0⟩

#print axioms Cslib.Parallel.PRAM.FirstMaximum.firstMaximum

end CSLibExtTest.Parallel.CommonCRCWFirstMaximum
