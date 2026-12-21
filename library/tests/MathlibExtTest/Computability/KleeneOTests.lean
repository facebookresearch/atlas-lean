/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.KleeneO

/-! # Tests for Kleene's ordinal notations -/

set_option autoImplicit false

open KleeneO
open Nat.Partrec (Code)

namespace MathlibExtTest.Computability.KleeneO

example (a : ℕ) : ¬ lt a 1 := by
  intro h
  exact (Assignment.zero.lt_iff.mp h).elim

example : lt 1 2 := (Assignment.zero.succ.lt_iff).mpr (Set.mem_insert _ _)

example : denote ⟨2, Assignment.zero.succ.mem_O⟩ = 1 := by
  have h : denote ⟨2, Assignment.zero.succ.mem_O⟩ = 0 + 1 :=
    Assignment.denote_eq Assignment.zero.succ
  simpa only [zero_add] using h

private def finiteNotation : ℕ → ℕ := Nat.rec 1 fun _ b => 2 ^ b

private def finitePred : ℕ → Set ℕ := Nat.rec ∅ fun n P => insert (finiteNotation n) P

private theorem finiteAssignment (n : ℕ) : Assignment (finiteNotation n) n (finitePred n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.succ

/-- A code for the finite successor chain yields a notation for $\omega$ above $2$. -/
example : ∃ a : O, denote a = Ordinal.omega0 ∧ lt 2 a := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hf : Primrec finiteNotation :=
    Primrec.nat_rec₁ 1 (hpow.comp (Primrec.const 2) Primrec.snd)
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec)
  have hEval (n : ℕ) : finiteNotation n ∈
      (Denumerable.ofNat Code (Encodable.encode c)).eval n := by
    rw [Denumerable.ofNat_encode, hc]
    exact Part.mem_some _
  have hInc (n : ℕ) : finiteNotation n ∈ finitePred (n + 1) := Set.mem_insert _ _
  have h := Assignment.limit (Encodable.encode c) hEval finiteAssignment hInc
  exact ⟨⟨_, h.mem_O⟩, h.denote_eq.trans Ordinal.iSup_natCast,
    h.lt_iff.mpr (Set.mem_iUnion.mpr ⟨2, hInc 1⟩)⟩

end MathlibExtTest.Computability.KleeneO
