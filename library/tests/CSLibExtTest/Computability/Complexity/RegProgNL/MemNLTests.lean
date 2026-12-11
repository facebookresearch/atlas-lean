/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.RegProgNL.MemNL

/-! Tests for log-space register programs: evaluations of binary addresses, input positions
(the blank boundary cells included) and the oracle answers, the effect of `guess` and `read`
calls, and two languages decided through `mem_NL_of_exec`: the full language, by a program
that pushes `true`, and the inputs starting with `true`, by a program that reads input
position `1`. -/

namespace CSLibExtTest.Computability.Complexity.RegProgNL

open Function Cslib.Complexity.RegProgNL Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-! ### Addresses, positions and answers -/

/-- Addresses are least significant bit first, top of the register first. -/
example : addrVal [true, false, true] = 5 := rfl

/-- The empty register addresses position `0`. -/
example : addrVal [] = 0 := rfl

/-- Fixed-width numerals address their value. -/
example : addrVal (bin 3 5) = 5 := by simp [addrVal_bin]

/-- Position `0` is the blank left boundary cell. -/
example : inputTapeAt [true, false] 0 = none := rfl

/-- Positions `1, …, |x|` hold the input. -/
example : inputTapeAt [true, false] 1 = some true ∧ inputTapeAt [true, false] 2 = some false :=
  ⟨rfl, rfl⟩

/-- Positions past the end hold the blank. -/
example : inputTapeAt [true, false] 3 = none ∧ inputTapeAt [true, false] 7 = none := ⟨rfl, rfl⟩

/-- The blank is coded `[false, false]` and the bit `b` is coded `[true, b]`. -/
example : symBits none = [false, false] ∧ symBits (some false) = [true, false] := ⟨rfl, rfl⟩

/-- `read` answers the reversed code of the symbol at the queried address. -/
example : nlRet [false, true] .read [false, true] [true, true] := rfl

/-- `read` past the end answers the code of the blank. -/
example : nlRet [false, true] .read [true, true] [false, false] := rfl

/-- `guess` answers any single bit. -/
example : nlRet [] .guess [] [false] ∧ nlRet [] .guess [] [true] := ⟨rfl, rfl⟩

/-- `guess` answers nothing longer than one bit. -/
example : ¬ nlRet [] .guess [] [true, true] := by simp [nlRet]

/-! ### Calls -/

/-- Two registers: an address and the result. -/
inductive TR
  | A | Res
  deriving DecidableEq

instance instFintypeTR : Fintype TR := Fintype.ofList [.A, .Res] (by intro r; cases r <;> simp)

/-- A `guess` call may push `true` onto an empty register. -/
example (x : List Bool) :
    Exec (R := TR) (P := Empty) Empty.elim (nlRet x) 1 0 (.call .guess .A .Res) (fun _ => [])
      (update (fun _ => []) .Res [true]) :=
  exec_guess_iff.2 ⟨true, rfl, ⟨Nat.zero_le _, fun r => by cases r <;> simp⟩⟩

/-- A `read` call at address `1` pushes the code of the first input bit, presence bit on top. -/
example :
    Exec (R := TR) (P := Empty) Empty.elim (nlRet [true]) 2 0 (.call .read .A .Res)
      (update (fun _ => []) .A [true]) (update (update (fun _ => []) .A [true]) .Res [true,
          true]) :=
  exec_read_iff.2 ⟨by simp [addrVal, inputTapeAt, symBits], ⟨Nat.zero_le _, fun r => by
    cases r <;> simp⟩⟩

/-! ### Languages in NL -/

/-- The program that pushes `true` on its result register decides the full language in
logarithmic space. -/
example : (fun _ : List Bool => true) ∈ Cslib.Complexity.Classes.NL :=
  mem_NL_of_exec (R := TR) (P := Empty) ⟨Empty.elim, .push .Res true, .A, .Res⟩ 1 _ fun x =>
    ⟨fun _ => ⟨_, Exec.push ⟨Nat.zero_le _, fun r => by cases r <;> simp⟩, by simp⟩,
      fun _ => rfl⟩

/-- The program `push A true; call read A Res; pop Res` reads input position `1` and keeps the
value bit, so it decides the inputs whose first bit is `true` in logarithmic space. -/
example : (fun x : List Bool => x.head?.getD false) ∈ Cslib.Complexity.Classes.NL := by
  refine mem_NL_of_exec (R := TR) (P := Empty)
    ⟨Empty.elim, .seq (.push .A true) (.seq (.call .read .A .Res) (.pop .Res)), .A, .Res⟩ 2 _
    fun x => ?_
  have hB : 2 ≤ 2 * (Nat.log 2 (x.length + 1) + 1) := by omega
  generalize 2 * (Nat.log 2 (x.length + 1) + 1) = B at hB ⊢
  dsimp only
  constructor
  · intro hx
    refine ⟨_, Exec.seq (Exec.push ⟨by omega, fun r => ?_⟩)
      (Exec.seq (exec_read_iff.2 ⟨rfl, ⟨by omega, fun r => ?_⟩⟩) (Exec.pop ⟨by omega,
          fun r => ?_⟩)),
      ?_⟩
    · cases r
      · simp; omega
      · simp
    · cases r <;> simp [symBits_eq] <;> omega
    · cases r <;> simp [symBits_eq] <;> omega
    · simpa [addrVal, inputTapeAt, symBits_eq, List.head?_eq_getElem?] using hx
  · rintro ⟨s', h, hres⟩
    cases h with
    | seq h₁ h₂ =>
      cases h₁ with
      | push _ =>
        cases h₂ with
        | seq h₃ h₄ =>
          obtain ⟨rfl, -⟩ := exec_read_iff.1 h₃
          cases h₄ with
          | pop _ => simpa [addrVal, inputTapeAt, symBits_eq, List.head?_eq_getElem?] using hres

end CSLibExtTest.Computability.Complexity.RegProgNL
