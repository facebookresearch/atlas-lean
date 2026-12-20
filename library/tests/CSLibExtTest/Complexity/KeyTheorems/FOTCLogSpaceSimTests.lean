/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceSim

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

-- End-to-end `mem_NL_of_regProg` test: nonempty bitstrings whose first bit is `true`.
private def startsWithTrueProb : DecisionProblem := fun x =>
  match x with
  | true :: _ => true
  | _ => false

private def startsWithTrueProg : RegProg 1 (Fin 3) where
  start := 0
  inst
    | ⟨0, _⟩ => .inBranch 2 2 1
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .reject

private theorem startsWithTrue_iff (x : List Bool) :
    startsWithTrueProb x = true ↔ RegAccepts startsWithTrueProg x := by
  constructor
  · intro h
    cases x with
    | nil => cases h
    | cons b xs =>
      cases b with
      | false => cases h
      | true =>
        refine ⟨by simp, ⟨1, 1, fun _ => ⟨0, Nat.pow_pos (by omega)⟩⟩, ?_, rfl⟩
        exact Relation.ReflTransGen.single
          (RegStep.inBranchTrue (c := regInitCfg startsWithTrueProg (true :: xs)) rfl
            (by simp [regInitCfg, inputTapeAt]))
  · rintro ⟨hx, c, hreach, hacc⟩
    cases x with
    | nil => exact absurd rfl hx
    | cons b xs =>
      cases b with
      | true => rfl
      | false =>
        have hstep1 : ∀ c', RegStep startsWithTrueProg (false :: xs)
            (regInitCfg startsWithTrueProg (false :: xs)) c' → c'.label = 2 := by
          intro c' hs
          cases hs with
          | inBranchNone hi hs => simp [startsWithTrueProg, regInitCfg, inputTapeAt] at hi hs
          | inBranchFalse hi _ =>
            simp only [startsWithTrueProg, regInitCfg] at hi
            injection hi with _ hnf _; exact hnf.symm
          | inBranchTrue hi hs => simp [startsWithTrueProg, regInitCfg, inputTapeAt] at hi hs
          | _ => simp [startsWithTrueProg, regInitCfg] at *
        have hstuck : ∀ c₁ c₂, c₁.label = 2 →
            ¬ RegStep startsWithTrueProg (false :: xs) c₁ c₂ := by
          intro c₁ c₂ hl hs
          cases hs <;> simp [startsWithTrueProg, hl] at *
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => simp [startsWithTrueProg, regInitCfg] at hacc
        | head hs hrest =>
          have hl2 := hstep1 _ hs
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | refl => simp [startsWithTrueProg, hl2] at hacc
          | head hs2 _ => exact absurd hs2 (hstuck _ _ hl2)

example : startsWithTrueProb ∈ NL :=
  mem_NL_of_regProg (by omega : 0 < 1) startsWithTrueProg startsWithTrueProb startsWithTrue_iff

-- End-to-end `compile_accepts_iff` exercising `guess`, `copy`, `inc`, and `lt`.
private def guessIncLtProg : RegProg 2 (Fin 6) where
  start := 0
  inst
    | ⟨0, _⟩ => .guess 0 1
    | ⟨1, _⟩ => .copy 0 1 2
    | ⟨2, _⟩ => .inc 1 3 5
    | ⟨3, _⟩ => .lt 0 1 4 5
    | ⟨4, _⟩ => .accept
    | ⟨5, _⟩ => .reject

example : ∃ p : (compile (by omega : 0 < 2) guessIncLtProg).ComputationPath [false, true],
    p.last.Halted ∧ p.last.output = [true] := by
  rw [compile_accepts_iff]
  refine ⟨by decide, ⟨4, 1, Function.update (fun _ => ⟨0, by decide⟩) 1 ⟨1, by decide⟩⟩, ?_, rfl⟩
  have h01 : RegStep guessIncLtProg [false, true]
      (regInitCfg guessIncLtProg [false, true])
      ⟨1, 1, Function.update (fun _ => ⟨0, by decide⟩) 0 ⟨0, by decide⟩⟩ :=
    RegStep.guess rfl ⟨0, by decide⟩
  have hupd0 : Function.update
      (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin (2 ^ [false, true].length.size)))
      0 ⟨0, by decide⟩ = fun _ => ⟨0, by decide⟩ := by
    funext i; fin_cases i <;> rfl
  rw [hupd0] at h01
  have h12 : RegStep guessIncLtProg [false, true]
      ⟨1, 1, fun _ => ⟨0, by decide⟩⟩
      ⟨2, 1, fun _ => ⟨0, by decide⟩⟩ := by
    have := RegStep.copy (P := guessIncLtProg) (x := [false, true])
      (c := ⟨1, 1, fun _ => ⟨0, by decide⟩⟩) (src := 0) (dst := 1) (next := 2) rfl
    have hupd1 : Function.update
        (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin (2 ^ [false, true].length.size)))
        1 ⟨0, by decide⟩ = fun _ => ⟨0, by decide⟩ := by
      funext i; fin_cases i <;> rfl
    simpa [hupd1] using this
  have h23 : RegStep guessIncLtProg [false, true]
      ⟨2, 1, fun _ => ⟨0, by decide⟩⟩
      ⟨3, 1, Function.update (fun _ => ⟨0, by decide⟩) 1 ⟨1, by decide⟩⟩ :=
    RegStep.incOk rfl (by decide)
  have h34 : RegStep guessIncLtProg [false, true]
      ⟨3, 1, Function.update (fun _ => ⟨0, by decide⟩) 1 ⟨1, by decide⟩⟩
      ⟨4, 1, Function.update (fun _ => ⟨0, by decide⟩) 1 ⟨1, by decide⟩⟩ :=
    RegStep.ltYes rfl (by decide)
  exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.head h12
    (Relation.ReflTransGen.head h23 (Relation.ReflTransGen.single h34)))

end Cslib.Complexity.FOTC.Internal
