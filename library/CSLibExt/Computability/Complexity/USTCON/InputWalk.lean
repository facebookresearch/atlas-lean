/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.EdgeWalk
public import CSLibExt.Computability.Complexity.USTCON.Input
import Mathlib.Tactic

/-! # Running the USTCON walk on input positions

Store the current vertex as a slot naming one of its occurrences in the input. Test labels by
numeric comparison of their spans, so distinct encodings of the same label compare equal.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open Cslib.Complexity.BitstringSpan MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.USTCONInL
open Finset

local notation "eqSlot" => fun x a b => fieldEq x (slotSpan x a) (slotSpan x b)
local notation "inside" => fun x a => fieldLt x (slotSpan x a) (vertexCountSpan x)

/-- **Following an input port by position.** If port $j$ names an edge with two valid endpoints,
move to the other endpoint when the current slot names either one. Otherwise stay put. -/
def nextSlot (x : List Bool) (v : Slot) (j : ℕ) : Slot :=
  let a := Slot.endpoint j false
  let b := Slot.endpoint j true
  if j < edgeCount x ∧ inside x a ∧ inside x b then
    if eqSlot x v a then b else if eqSlot x v b then a else v
  else v

private theorem slot_agrees {n s t : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t))
    {v : Slot} (hv : v.Valid (n, E, s, t)) (j : ℕ) :
    (nextSlot x v j).Valid (n, E, s, t) ∧
      (nextSlot x v j).val (n, E, s, t) = edgePort n E j (v.val (n, E, s, t)) := by
  let i := (n, E, s, t)
  have hcount := edgeCount_eq_of_bitDecode hx
  by_cases hj : j < E.length
  · have va : (Slot.endpoint j false).Valid i := hj
    have vb : (Slot.endpoint j true).Valid i := hj
    have ins (r : Slot) (hr : r.Valid i) : inside x r = true ↔ r.val i < n :=
      fieldLt_slotSpan_iff hx hr (r₂ := .vertexCount) trivial
    have eqv (r : Slot) (hr : r.Valid i) : eqSlot x v r = true ↔ v.val i = r.val i :=
      fieldEq_slotSpan_iff hx hv hr
    have ea : (Slot.endpoint j false).val i = (E[j]'hj).1 :=
      congrArg Prod.fst (List.getD_eq_getElem E (0, 0) hj)
    have eb : (Slot.endpoint j true).val i = (E[j]'hj).2 :=
      congrArg Prod.snd (List.getD_eq_getElem E (0, 0) hj)
    change (nextSlot x v j).Valid i ∧ (nextSlot x v j).val i = edgePort n E j (v.val i)
    simp only [nextSlot, hcount, hj, true_and, ins _ va, ins _ vb, eqv _ va, eqv _ vb, ea, eb,
      edgePort, dite_true]
    split_ifs <;> grind
  · simpa [nextSlot, edgePort, hcount, hj] using hv

/-- **Visit test on input slots.** Read one block of random bits per step. At each visited
slot, including the initial one, compare its label with the target label. -/
def slotHits (x : List Bool) (v : Slot) : (h : ℕ) → (Fin h → Fin x.length.size → Bool) → Bool
  | 0, _ => eqSlot x v .target
  | h + 1, r => eqSlot x v .target ||
      slotHits x (nextSlot x v (binaryPort _ (r 0))) h (fun j => r j.succ)

private theorem slotHits_eq {n s t : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t))
    {v : Slot} (hv : v.Valid (n, E, s, t)) (h : ℕ) (r : Fin h → Fin x.length.size → Bool) :
    slotHits x v h r = walkHits (stepEdge n E x.length.size) t (v.val (n, E, s, t)) h r := by
  have test (w : Slot) (hw : w.Valid (n, E, s, t)) :
      eqSlot x w .target = decide (w.val (n, E, s, t) = t) :=
    Bool.eq_iff_iff.mpr ((fieldEq_slotSpan_iff hx hw (r₂ := .target) trivial).trans
      (by simp [Slot.val]))
  induction h generalizing v with
  | zero => exact test v hv
  | succ h ih =>
    obtain ⟨hnext, hval⟩ := slot_agrees hx hv (binaryPort _ (r 0))
    simp only [slotHits, walkHits, test v hv, ih hnext, hval, stepEdge]

private def validInput (x : List Bool) : Bool :=
  wellFormed x && inside x .source && inside x .target

private theorem validInput_eq {n s t : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t)) :
    validInput x = true ↔ s < n ∧ t < n := by
  have hv := (of_bitDecode_eq_some hx).1
  have hs := fieldLt_slotSpan_iff hx (r₁ := .source) (r₂ := .vertexCount) trivial trivial
  have ht := fieldLt_slotSpan_iff hx (r₁ := .target) (r₂ := .vertexCount) trivial trivial
  change (wellFormed x && fieldLt x (slotSpan x .source) (slotSpan x .vertexCount) &&
    fieldLt x (slotSpan x .target) (slotSpan x .vertexCount)) = true ↔ _
  simp only [hv, Bool.true_and, Bool.and_eq_true, hs, ht, Slot.val]

/-- **Bounded walk on the encoded input.** Reject malformed inputs and invalid distinguished
vertices. Otherwise test whether the walk, driven by the supplied blocks of bits, visits the
target within the edge-list walk horizon. -/
def walkAnswer (x : List Bool) (r : Fin (walkHorizon x.length) → Fin x.length.size → Bool) :
    Bool := wellFormed x && inside x .source && inside x .target && slotHits x .source _ r

/-- **Soundness of the input-position walk.** Every block sequence accepted by the walk
certifies a yes-instance of the original bitstring decision problem. -/
theorem walkAnswer_sound (x : List Bool) (r : Fin (walkHorizon x.length) → Fin x.length.size → Bool)
    (h : walkAnswer x r = true) : ustconDec x = true := by
  change (validInput x && slotHits x .source _ r) = true at h
  obtain ⟨hv, hr⟩ : validInput x = true ∧ slotHits x .source _ r = true := by simpa using h
  have hw : wellFormed x = true := by
    simp only [validInput, Bool.and_eq_true] at hv
    exact hv.1.1
  obtain ⟨⟨n, E, s, t⟩, hx⟩ := exists_of_wellFormed hw
  obtain ⟨hs, ht⟩ := (validInput_eq hx).mp hv
  have hc := edgeCount_eq_of_bitDecode hx
  have hk := (hc ▸ edgeCount_le x).trans (Nat.lt_size_self x.length).le
  rw [slotHits_eq hx (v := .source) trivial] at hr
  exact (ustconDec_true_iff hx).mpr ⟨hs, ht, weakSupport_stepEdge hk ▸
    reachable_of_walkHits _ _ _ _ _ hr⟩

/-- **Completeness of the input-position walk.** For a yes-instance of length $N$, at least
two thirds of sequences of port blocks are accepted. Each block has the binary width of $N$
and the sequence has the edge-list walk horizon. -/
theorem walkAnswer_count (x : List Bool) (h : ustconDec x = true) :
    2 * (2 ^ x.length.size) ^ walkHorizon x.length ≤ 3 * #{r | walkAnswer x r} := by
  cases hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
  | none => simp [ustconDec, hx] at h
  | some i =>
    obtain ⟨n, E, s, t⟩ := i
    obtain ⟨hs, ht, hr⟩ := (ustconDec_true_iff hx).mp h
    have hv := (validInput_eq hx).mpr ⟨hs, ht⟩
    have he := (edgeCount_eq_of_bitDecode hx) ▸ edgeCount_le x
    have eqn (r : Fin (walkHorizon x.length) → Fin x.length.size → Bool) :
        walkAnswer x r = walkHits (stepEdge n E x.length.size) t s _ r := by
      change (validInput x && _) = _
      rw [hv, Bool.true_and]
      exact slotHits_eq hx (v := .source) trivial _ r
    simpa only [eqn] using count_edge_hits he hr

end Cslib.Complexity.USTCON
