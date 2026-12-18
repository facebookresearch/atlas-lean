/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile.Sim

/-!
# Input and output of the register machine

* `input_run`: from the raw input bits `x` on `X`, the machine reaches address `0` within
  `2 |x| + 3` steps with the initial register file of `decodeNat x` (registers of at most
  `|x| + 1` bits).
* `output_run`: from the halting address, the machine reaches `done` within `B + 2` steps with
  exactly the answer `σ iOut ≠ 0` on `O`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/-- **The input phase.** -/
theorem input_run (x : List Bool) :
    ∃ v S, Run (mprog N G iIn iOut) (2 * x.length + 3)
      ⟨some .inp1, false, update (fun _ => []) Stk.X (x.map id)⟩ ⟨some (.cpA1 (toPc N 0)), v, S⟩ ∧
      Good S (initRegs iIn (Computability.decodeNat x)) (x.length + 1) := by
  set S₀ : Stks R := update (fun _ => []) Stk.X (x.map id) with hS₀
  obtain ⟨v₁, S₁, r₁, h1X, h1T, h1k⟩ := moveB_run (M := mprog N G iIn iOut) (self := .inp1)
    (next := .inp2) (a := .X) (b := .T) (d := some) (g := id) rfl (by simp) x x [] false S₀
    (by simp [S₀]) (isBitBlock_self x) rfl
  have h1o : ∀ k, k ≠ .X → k ≠ .T → S₁ k = [] := fun k k1 k2 => by
    rw [h1k k k1 k2, hS₀, update_of_ne k1]
  set ext : List Bool := if x.getLast? = some false then [true] else [] with hext
  have h1T' : S₁ .T = x.reverse := by rw [h1T, hS₀, update_of_ne (by simp)]; simp
  have r₂ : Run (mprog N G iIn iOut) 1 ⟨some .inp2, v₁, S₁⟩
      ⟨some .inp3, decide (x.getLast? = some false), update S₁ (.reg iIn) ext⟩ := by
    refine Run.single ?_
    have e0 : update S₁ (.reg iIn) [] = S₁ := by
      rw [← h1o (.reg iIn) (by simp) (by simp), update_eq_self]
    by_cases hl : x.getLast? = some false
    · simp [mprog, markS, h1T', List.head?_reverse, hl, ext, h1o (.reg iIn) (by simp) (by simp)]
    · simp [mprog, markS, h1T', List.head?_reverse, hl, ext, e0]
  obtain ⟨v₃, S₃, r₃, h3T, h3r, h3k⟩ := moveB_run (M := mprog N G iIn iOut) (self := .inp3)
    (next := .cpA1 (toPc N 0)) (a := .T) (b := .reg iIn) (d := some) (g := id) rfl (by simp)
    x.reverse x.reverse [] _ (update S₁ (.reg iIn) ext) (by simp [update_of_ne, h1T'])
    (isBitBlock_self _) rfl
  have h3i : S₃ (.reg iIn) = inRep x := by rw [h3r]; simp [inRep, ext]
  have h3o : ∀ k, k ≠ .reg iIn → S₃ k = [] := fun k hk => by
    by_cases hkT : k = .T
    · subst hkT; exact h3T
    rw [h3k k hkT hk, update_of_ne hk]
    by_cases hkX : k = .X
    · subst hkX; exact h1X
    exact h1o k hkX hkT
  refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).of_eq (by simp; omega), ⟨fun i => ?_, fun i => ?_,
    h3o _ (by simp), h3o _ (by simp), h3o _ (by simp), h3o _ (by simp), h3o _ (by simp)⟩⟩
  · by_cases hi : i = iIn
    · subst hi; rw [h3i, bv_inRep, initRegs, update_self]
    · rw [h3o _ (by simpa using hi), initRegs, update_of_ne hi]; rfl
  · by_cases hi : i = iIn
    · subst hi; rw [h3i]; exact length_inRep_le x
    · rw [h3o _ (by simpa using hi)]; simp

/-- **The output phase.** -/
theorem output_run (hG : G N = none) {S : Stks R} {σ : Regs R} {B : ℕ} (hS : Good S σ B)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (1 + (B + 1)) ⟨some (.cpA1 (toPc N N)), v, S⟩
      ⟨some .done, v', S'⟩ ∧ S' .O = [decide (σ iOut ≠ 0)] := by
  have r₁ := halt_run (G := G) (iIn := iIn) (iOut := iOut) (p := toPc N N)
    (by rw [toPc_val N le_rfl]; exact hG) v S
  obtain ⟨v', S', r₂, hO, -⟩ := scanS_run (M := mprog N G iIn iOut) (self := .out)
    (next := .done) (a := .reg iOut) (o := .O) rfl (by simp) (S (.reg iOut)) v S rfl
  refine ⟨v', S', (r₁.le le_rfl).trans (r₂.mono (by have := hS.len iOut; omega)), ?_⟩
  rw [hO, hS.eO, ← hS.val iOut]
  simp only [ne_eq, bv_eq_zero_iff, not_not]

end Cslib.Complexity.BinReg.Compile
