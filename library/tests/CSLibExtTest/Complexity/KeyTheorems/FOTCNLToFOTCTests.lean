/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NLToFOTC

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Output-class tracker across empty, accepting, and multi-bit outputs.
example : outClass [] = none ∧ outClass [true] = some true ∧
    outClass [false] = some false ∧ outClass [true, true] = some false := by
  decide

example : emitOut (outClass []) (some true) = outClass [true] := emitOut_eq [] (some true)

example : emitOut (outClass [true]) (some true) = outClass [true, true] :=
  emitOut_eq [true] (some true)

example (l : List Bool) : outClass l = some true ↔ l = [true] :=
  outClass_eq_some_true_iff l

-- Bit-chunk packing (`Nat.ofBits`) and single-bit addition lemmas.
example : Nat.ofBits (fun j : Fin 3 => j.val == 0 || j.val == 2) = 5 := by decide

example : (Nat.ofBits (fun j : Fin 4 => j.val == 1 || j.val == 3)).testBit 3 = true := by
  rw [Nat.testBit_ofBits]; decide

example : (Nat.ofBits (fun j : Fin 4 => j.val == 1 || j.val == 3)).testBit 4 = false := by
  rw [Nat.testBit_ofBits]; decide

example : (5 + 2 ^ 1).testBit 1 = true ∧ (5 + 2 ^ 1).testBit 0 = true ∧
    (5 + 2 ^ 1).testBit 2 = true := by
  have h0 : (5 : ℕ).testBit 1 = false := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [testBit_add_two_pow_of_false h0]; decide
  · rw [testBit_add_two_pow_of_false h0]; decide
  · rw [testBit_add_two_pow_of_false h0]; decide

example : 6 * 6 < 2 ^ 6 := sq_lt_two_pow (by decide)

example : 2 * Nat.log 2 (2 ^ 5) < 2 ^ 5 := mul_log2_lt_self (by decide)

-- Single-bit update and read/write formulas on a 5-vertex graph (`Nat.log 2 5 = 2`).
private def testGraph5 : TCOrderedGraph := (5, List.replicate 25 false)

example :
    let ρ : ℕ → Fin 5 := fun | 0 => ⟨1, by omega⟩ | 1 => ⟨3, by omega⟩ | _ => ⟨1, by omega⟩
    tcEval testGraph5 ρ (tcBase testGraph5) (updateBitF 0 1 2 true) := by
  intro ρ
  rw [tcEval_updateBitF testGraph5 (by decide) ρ 0 1 2 true (by decide)]
  intro j
  simp only [ρ]
  rcases eq_or_ne j 1 with rfl | hne
  · decide
  · by_cases h0 : j = 0
    · subst h0; decide
    · have hlt1 : (1 : ℕ) < 2 ^ j := by
        have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hlt3 : (3 : ℕ) < 2 ^ j := by
        have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hne, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt3]

example :
    let ρ : ℕ → Fin 5 := fun
      | 0 => ⟨1, by omega⟩  -- pres chunk 0: bit 0 set
      | 1 => ⟨0, by omega⟩  -- pres chunk 1
      | 2 => ⟨1, by omega⟩  -- val chunk 0: bit 0 set (cell 0 = some true)
      | 3 => ⟨0, by omega⟩  -- val chunk 1
      | _ => ⟨0, by omega⟩  -- head = 0
    tcEval testGraph5 ρ (tcBase testGraph5)
      (readCellF (R := 2) (fun q => q.val) (fun q => 2 + q.val) 4 (some true)) := by
  intro ρ
  rw [tcEval_readCellF testGraph5 (by decide) ρ _ _ 4 (some true) (by decide)]
  decide

-- Window-bounded reachability equivalence on a 0-work-tape accepting NTM.
private def trivialAcceptNTM : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ _ _ a := a = ⟨0, Fin.elim0, some true, none⟩

example :
    ∃ w : WinCfg 0 Unit [].length 0,
      Relation.ReflTransGen (WinStep trivialAcceptNTM [] 0)
        (winInit trivialAcceptNTM [].length 0) w ∧ winAccepts w := by
  have hSpace : ∀ p : trivialAcceptNTM.ComputationPath [], p.space ≤ 0 := fun p => by
    simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
  rw [← accepts_iff_winReach trivialAcceptNTM [] 0 hSpace]
  let a : Action 0 Bool Unit := ⟨0, Fin.elim0, some true, none⟩
  have hstep : trivialAcceptNTM.Step (trivialAcceptNTM.initCfg [])
      (a.apply (trivialAcceptNTM.initCfg [])) := ⟨a, rfl, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ (trivialAcceptNTM.initCfg [])).snoc _ hstep, rfl⟩, rfl, rfl⟩

-- End-to-end check of `tcDefinable_of_mem_NL` on the empty graph class `∅`.
example : tcDefinable (∅ : Set TCOrderedGraph) := by
  apply tcDefinable_of_mem_NL
  let M : MultiTapeNTM 0 Bool Unit :=
    { q₀ := (), Tr := fun _ _ _ _ => False }
  refine ⟨1, 1, 0, 0, Unit, inferInstance, M, ?_, ?_⟩
  · intro x p
    simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
  · intro x
    simp only [langOf, Set.mem_ofPred_eq, tcEncodings, Set.mem_empty_iff_false, false_and,
      exists_false, decide_false, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hhalt
    have hinit : p.last = M.initCfg x := by
      cases hlen : p.toRunPath.length with
      | zero =>
        have hfl : Fin.last p.toRunPath.length = 0 := Fin.ext (by simp [hlen])
        change p.toRunPath (Fin.last p.toRunPath.length) = M.initCfg x
        rw [hfl]
        exact p.head_eq
      | succ m =>
        have hstep : M.Step (p.toRunPath 0) (p.toRunPath ⟨1, by omega⟩) :=
          p.toRunPath.step ⟨0, by omega⟩
        rw [show p.toRunPath 0 = M.initCfg x from p.head_eq] at hstep
        simp [MultiTapeNTM.Step, M] at hstep
    rw [hinit] at hhalt
    simp [Cfg.Halted, MultiTapeNTM.initCfg, Cfg.init] at hhalt

end Cslib.Complexity.FOTC.Internal
