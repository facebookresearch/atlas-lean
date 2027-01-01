/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.CommonCRCWMaximum
import CSLibExt.Parallel.CRCWCombining
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests of eight-round maximum, including ties and arbitrary initial flags -/

namespace CSLibExtTest.Parallel.CommonCRCWMaximum

open Cslib.Parallel.PRAM Cslib.Parallel.PRAM.CommonMaximum

-- With one input the only comparison is a self-comparison.
example : ∃ out final work, CommonCRCWRun (p := 1 * 1) evaluate (schedule 1)
    (fun a => if a = 0 then .inr (7 : ℕ) else .inl true) (fun _ _ => .inl true)
    out final 8 work ∧ out 1 = .inl false ∧ out 2 = .inr 7 := by
  obtain ⟨out, final, work, m, hr, ⟨⟨i, rfl⟩, _⟩, hmax, hflags, _⟩ :=
    common_crcw_maximum (n := 1) le_rfl (fun _ => (7 : ℕ))
      (fun a => if a = 0 then .inr 7 else .inl true) (fun _ _ => .inl true)
      (by intro i; fin_cases i; rfl)
  exact ⟨out, final, work, hr, by simpa using (hflags 0).2, hmax⟩

-- The value agrees with combining-maximum resolution on natural numbers.
private theorem eq_crcwMax {n m : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hm : IsGreatest (Set.range x) m) : m = crcwMax x := by
  obtain ⟨i, hi⟩ := crcwMax_mem hn x
  obtain ⟨j, hj⟩ := hm.1
  exact le_antisymm (hj ▸ le_crcwMax x j) (hm.2 ⟨i, hi.symm⟩)

-- The first and third entries tie. The middle flag receives two concurrent writes.
private def input (a : ℕ) : Bool ⊕ ℕ :=
  if a < 3 then .inr (if a = 1 then 2 else 9) else .inl true

example : ∃ out final work, CommonCRCWRun evaluate (schedule 3)
    input (fun _ _ => .inr 0) out final 8 work ∧
    out 6 = .inr (crcwMax ![9, 2, 9]) ∧ out 4 = .inl true ∧
    report 3 0 (final 0) = some (.write 0 6) ∧
    report 3 8 (final 8) = some (.write 0 6) ∧ report 3 2 (final 2) = none := by
  let x : Fin 3 → ℕ := ![9, 2, 9]
  obtain ⟨out, final, work, m, hr, hm, hmax, hflags, hreport⟩ :=
    common_crcw_maximum (n := 3) (by decide) x input (fun _ _ => .inr 0)
      (by intro i; fin_cases i <;> rfl)
  have he := eq_crcwMax (by decide) hm
  subst m
  exact ⟨out, final, work, hr, hmax, (hflags 1).2,
    (hreport 0 0).2, (hreport 2 2).2, (hreport 0 2).2⟩

end CSLibExtTest.Parallel.CommonCRCWMaximum
