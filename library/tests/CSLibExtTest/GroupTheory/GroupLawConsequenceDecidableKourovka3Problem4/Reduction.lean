/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Reduction

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

example (n : ℕ) : IsLawConsequence (laws []) (query [] n) :=
  (consequence_iff [] n).mpr ⟨0, le_rfl⟩

example (P : List Cslib.Decidability.CounterInstr) : Computable (query P) :=
  (query_primrec P).to_comp

-- With register zero empty this jump repeats the initial state forever.
example : ¬IsLawConsequence (laws [.jz 0 0]) (query [.jz 0 0] 0) := by
  rw [consequence_iff, pow_zero]
  let P : List Cslib.Decidability.CounterInstr := [.jz 0 0]
  let s : Cslib.Decidability.CounterState := ⟨0, Machine.regs 1⟩
  have hs : Cslib.Decidability.counterStep P s = s := by
    simp [Cslib.Decidability.counterStep, P, s, Machine.regs]
  rintro ⟨t, ht⟩
  change 1 ≤ ((Cslib.Decidability.counterStep P)^[t] s).pc at ht
  rw [Function.iterate_fixed hs] at ht
  exact Nat.not_succ_le_zero _ ht

-- The same test with a target beyond the program exits in one step.
example : IsLawConsequence (laws [.jz 0 7]) (query [.jz 0 7] 0) := by
  rw [consequence_iff, pow_zero]
  refine ⟨1, ?_⟩
  simp [Cslib.Decidability.counterExecN, Cslib.Decidability.counterStep, Machine.regs]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
