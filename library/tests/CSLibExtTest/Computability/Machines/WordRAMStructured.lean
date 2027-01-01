/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.WordRAMStructured

/-! # Tests for structured word-RAM programs -/

namespace CSLibExtTest.Computability.Machines.WordRAMStructured

open Cslib.Computability.Machines.WordRAM

/-- Load cell zero into register 0, set register 1 to one, and count register 2 up to register 0. -/
private def countUp : Code :=
  .seq (.block [.load 0 5, .literal 1 1])
    (.while [.compute 3 .lt 2 0] 3 (.block [.compute 2 .add 2 1]))

-- Branch targets are absolute, and the size is the length of the compiled list.
example : countUp.compile 10 = [.load 0 5, .literal 1 1, .compute 3 .lt 2 0, .branch 3 16 14,
    .compute 2 .add 2 1, .branch 0 12 12] := by rfl

example : countUp.size = 6 := by rfl

example : (Code.ite 4 (.block [.literal 1 1]) (.block [])).compile 0 =
    [.branch 4 3 1, .literal 1 1, .branch 0 3 3] := by rfl

private lemma countUp_loop (k : ℕ) : ∀ {σ : Store}, σ.reg 1 = 1 → σ.reg 2 + k = σ.reg 0 →
    σ.reg 0 < 2 ^ 5 →
    RunsWithin 5 5 (.while [.compute 3 .lt 2 0] 3 (.block [.compute 2 .add 2 1])) σ (4 * k + 2)
      fun σ' => σ'.reg 2 = σ.reg 0 := by
  induction k with
  | zero =>
      intro σ h₁ h₂ h₀
      refine .whileDone ⟨trivial, trivial⟩ ?_ ?_
      · simp [runBlock_compute, evalNat_lt, ← h₂]
      · simpa [runBlock_compute] using h₂
  | succ k ih =>
      intro σ h₁ h₂ h₀
      have hlt : σ.reg 2 < σ.reg 0 := by omega
      let σ₁ := runBlock 5 [.compute 2 .add 2 1] (runBlock 5 [.compute 3 .lt 2 0] σ)
      have hreg : σ₁.reg 0 = σ.reg 0 ∧ σ₁.reg 1 = 1 ∧ σ₁.reg 2 = σ.reg 2 + 1 := by
        simp [σ₁, runBlock_compute, h₁]
      have hflag : (runBlock 5 [.compute 3 .lt 2 0] σ).reg 3 % 2 ^ 5 ≠ 0 := by
        simp only [runBlock_compute, Function.update_self]
        rw [evalNat_lt (by decide), ne_eq, truthValue_mod_eq_zero_iff (by decide),
          Nat.mod_eq_of_lt (Nat.lt_trans hlt h₀), Nat.mod_eq_of_lt h₀]
        omega
      have hbody : RunsWithin 5 5 (.block [.compute 2 .add 2 1])
          (runBlock 5 [.compute 3 .lt 2 0] σ) 1 (· = σ₁) := .block ⟨trivial, trivial⟩ rfl
      have hstep := RunsWithin.whileStep (Q := fun σ' => σ'.reg 2 = σ.reg 0)
        (g := [.compute 3 .lt 2 0]) ⟨trivial, trivial⟩ hflag hbody (by
          rintro _ rfl
          rw [← hreg.1]
          exact ih hreg.2.1 (by omega) (by omega))
      exact hstep.mono (by rw [List.length_singleton]; omega) fun _ h => h

private lemma countUp_spec : RunsWithin 5 5 countUp (.initial [5]) 24 fun σ => σ.reg 2 = 5 := by
  let σ₁ := runBlock 5 [.load 0 5, .literal 1 1] (.initial [5])
  have hreg : σ₁.reg 0 = 5 ∧ σ₁.reg 1 = 1 ∧ σ₁.reg 2 = 0 := by
    simp [σ₁, runBlock, Store.apply, Store.initial]
  have hload : RunsWithin 5 5 (.block [.load 0 5, .literal 1 1]) (.initial [5]) 2 (· = σ₁) :=
    .block ⟨by simp [Store.initial], trivial, trivial⟩ rfl
  refine (hload.seq (T₂ := 22) ?_).mono (by omega) fun _ h => h
  rintro _ rfl
  rw [← hreg.1]
  exact countUp_loop 5 hreg.2.1 (by omega) (by omega)

-- The structured execution gives a run of the machine itself, within the same time.
example : ∃ t ≤ 24, ∃ s : State ([5].length + 4) ([5].length + 4), RunsIn (countUp.compile 0) (· + 4) (· + 4)
    (fun i : Fin [5].length => BitVec.ofNat _ [5][i]) t s ∧ s.reg 2 = BitVec.ofNat _ 5 := by
  obtain ⟨t, σ, ht, hexec, hσ⟩ := countUp_spec
  obtain ⟨s, hrun, hs⟩ := Exec.runsIn (w := (· + 4)) (S := (· + 4)) (input := [5])
    (fun m => ⟨by omega, Nat.le_of_lt Nat.lt_two_pow_self⟩) hexec
  exact ⟨t, ht, s, hrun, by rw [hs.reg, hσ]⟩

-- An address outside the memory makes a block inadmissible, and so does a branch.
example : ¬BlockOk 4 4 [.literal 0 4, .load 1 0] (.initial []) := by
  simp [BlockOk, Store.apply]

example : ¬BlockOk 4 4 [.branch 0 0 1] (.initial []) := fun h => h.1

-- Addition is exact on stores, and comparisons read residues.
example : evalNat 4 .add 9 9 = 18 := by rfl
example : evalNat 4 .lt 18 3 = 1 := by rw [evalNat_lt (by decide)]; rfl

end CSLibExtTest.Computability.Machines.WordRAMStructured
