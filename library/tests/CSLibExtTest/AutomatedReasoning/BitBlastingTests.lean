/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.BitBlasting

/-!
# Bit-blasting fixed-width bit-vector formulas: regressions

Evaluate small terms and formulas of width two, including the wrap-around of addition and the
unsigned comparison, and apply the equisatisfiability theorem to a satisfiable and an
unsatisfiable formula.
-/

namespace CSLibExtTest.AutomatedReasoning.BitBlasting

open Cslib.Logic.LegacyPL
open Cslib.Logic.BitBlastingWanted

-- Addition wraps around modulo `2 ^ w`: `3 + 1 = 0` in width two.
example : (BVTerm.add (.var 0) (.const 1#2) : BVTerm 1 2).eval (fun _ => 3#2) = 0#2 := by
  decide

-- Bitwise negation and conjunction act on each bit.
example : (BVTerm.and (.not (.var 0)) (.const 3#2) : BVTerm 1 2).eval (fun _ => 1#2) = 2#2 := by
  decide

-- Unsigned comparison: `1 < 2` holds and `2 < 1` does not.
example : (BVFormula.ult (.var 0) (.const 2#2) : BVFormula 1 2).eval (fun _ => 1#2) = true := by
  decide

example : (BVFormula.ult (.var 0) (.const 1#2) : BVFormula 1 2).eval (fun _ => 2#2) = false := by
  decide

-- An injective numbering of the atoms.
private def ι : BVAtom → ℕ
  | .bot => 0
  | .bit n => n + 1

private theorem ι_injective : Function.Injective ι := by
  intro a b h
  cases a <;> cases b <;> simp_all [ι]

-- `x + 1 = 0` has the solution `x = 3` in width two, so its bit-blasted CNF is satisfiable.
example : CNFSat (bitblastCNF (.eq (.add (.var 0) (.const 1#2)) (.const 0#2) : BVFormula 1 2) ι) :=
  (bitblasting_equisatisfiable 2 1 (by decide) _ ι ι_injective).2 ⟨fun _ => 3#2, by decide⟩

-- `x < x` has no solution, so its bit-blasted CNF is unsatisfiable.
example : ¬ CNFSat (bitblastCNF (.ult (.var 0) (.var 0) : BVFormula 1 2) ι) := by
  rw [bitblasting_equisatisfiable 2 1 (by decide) _ ι ι_injective]
  rintro ⟨assign, h⟩
  simp only [BVFormula.eval, BVTerm.eval] at h
  exact Nat.lt_irrefl _ (BitVec.lt_def.1 (BitVec.ult_iff_lt.1 h))

end CSLibExtTest.AutomatedReasoning.BitBlasting
