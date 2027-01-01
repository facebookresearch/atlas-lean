/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.JumpHierarchy

/-! Test the hierarchy with the two arguments of the usual pairing interchanged. -/

open Cslib.Decidability KleeneO
open Nat.Partrec (Code)

private def reversedPairing : ComputablePairing :=
  ⟨(Equiv.prodComm ℕ ℕ).trans Nat.pairEquiv,
    (Primrec₂.natPair.comp Primrec.snd Primrec.fst).to_comp⟩

example : jumpHierarchy reversedPairing 1 = ∅ :=
  (isJumpHierarchy reversedPairing).zero

example : jumpHierarchy reversedPairing 2 = {x | Jump (fun _ ↦ False) x} := by
  have h := isJumpHierarchy reversedPairing
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, h.succ 1 Assignment.zero.mem_O, h.zero]
  rfl

-- The finite notations 1, 2, 4, 16, ... form a computable chain. At its limit the
-- section tagged by 1 is the first jump and the section tagged by 0 is empty.
example : ∃ a ∈ O, ∀ x, (Nat.pair 1 x ∈ jumpHierarchy reversedPairing a ↔
    x ∈ jumpHierarchy reversedPairing 2) ∧ Nat.pair 0 x ∉ jumpHierarchy reversedPairing a := by
  let f : ℕ → ℕ := Nat.rec 1 fun _ b ↦ 2 ^ b
  have powers : Primrec₂ (fun a b : ℕ ↦ a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hf : Primrec f := Primrec.nat_rec₁ 1 (powers.comp (Primrec.const 2) Primrec.snd)
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec)
  have heval (n : ℕ) : f n ∈ (Denumerable.ofNat Code (Encodable.encode c)).eval n := by
    rw [Denumerable.ofNat_encode, hc]
    exact Part.mem_some _
  have hmem (n : ℕ) : f n ∈ O := by
    induction n with
    | zero => exact Assignment.zero.mem_O
    | succ n ih =>
      obtain ⟨_, _, h⟩ := exists_assignment_of_mem_O ih
      exact h.succ.mem_O
  choose α P h using fun n ↦ exists_assignment_of_mem_O (hmem n)
  have inc (n : ℕ) : f n ∈ P (n + 1) :=
    (h (n + 1)).lt_iff.mp ((h n).succ.lt_iff.mpr (Set.mem_insert _ _))
  have ha := (Assignment.limit _ heval h inc).mem_O
  refine ⟨_, ha, fun x ↦ ⟨(isJumpHierarchy reversedPairing).coordinate ha heval x 1, ?_⟩⟩
  intro hx
  have hx' : x ∈ jumpHierarchy reversedPairing 1 :=
    ((isJumpHierarchy reversedPairing).coordinate ha heval x 0).mp hx
  rw [(isJumpHierarchy reversedPairing).zero] at hx'
  exact hx'
