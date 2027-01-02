/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Circuit
import Mathlib.Data.List.Perm.Basic

/-!
# Order-preserving changes of track positions

For any two masks that are permutations of each other, there is a sheet of their common width
that routes each input stripe to exactly its target whenever the stripes have those masks and
their ordered lists of live bits agree. An adjacent swap of unequal mask entries moves a wire
past a vacancy. Equal entries need no move.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

/-- Every row of the sheet has length `w`. -/
def Rect (w : ℕ) (s : Sheet) : Prop := ∀ r ∈ s, r.length = w

/-- Record the positions of active ports, discarding their values. -/
def mask (x : Stripe) : Word := x.map Option.isSome

/-- Read the live bits in order, skipping absent ports. -/
abbrev bits (x : Stripe) : Word := x.reduceOption

/-- Put a straight wire at each true mask entry and a blank gate elsewhere. -/
def relay (a : Word) : Row := a.map fun b => if b then straight else blank

/-- Send the word to consecutive live ports and append enough blanks to reach at least width
`w`. -/
def pack (w : ℕ) (x : Word) : Stripe := x.map some ++ blanks (w - x.length)

/-- The mask with `n` initial true entries followed by `w - n` false entries. -/
def packed (w n : ℕ) : Word := List.replicate n true ++ List.replicate (w - n) false

/-- Mapping every bit to a present port gives an all-true mask of the word's length. -/
@[simp] theorem mask_live (x : Word) : mask (x.map some) = List.replicate x.length true := by
  simp [mask, Function.comp_def, List.map_const']

/-- Reading the live ports of a packed word recovers the word for any requested width. -/
@[simp] theorem bits_pack (w : ℕ) (x : Word) : bits (pack w x) = x := by
  simp [pack, bits, List.reduceOption, blanks]

/-- The mask of a packed word has one true entry per bit followed by the padding positions. -/
@[simp] theorem mask_pack (w : ℕ) (x : Word) : mask (pack w x) = packed w x.length := by
  simp [pack, packed, mask, blanks, Function.comp_def, List.map_const']

private theorem stripe_eq {x y : Stripe} (hm : mask x = mask y) (hb : bits x = bits y) : x = y := by
  induction x generalizing y with
  | nil => simpa [mask] using hm.symm
  | cons x xs ih =>
    cases y with
    | nil => simp [mask] at hm
    | cons y ys =>
      have hm' := List.cons.inj (show x.isSome :: mask xs = y.isSome :: mask ys from hm)
      cases x <;> cases y
      · exact congrArg (none :: ·) (ih hm'.2 hb)
      · exact Bool.false_ne_true hm'.1 |>.elim
      · exact Bool.false_ne_true hm'.1.symm |>.elim
      · rename_i a b
        have hb' := List.cons.inj (show a :: bits xs = b :: bits ys from hb)
        exact congrArg₂ List.cons (congrArg some hb'.1) (ih hm'.2 hb'.2)

/-- With the west port absent, relays selected by the input mask give just the input stripe and
no east port. -/
theorem row_relay (x : Stripe) : row (relay (mask x)) none x = [(none, x)] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    let r := [if a.isSome then straight else blank]
    change row (r ++ relay (mask x)) none ([a] ++ x) = _
    rw [row_append _ _ _ _ _ rfl, show row r none [a] = _ from pass a, List.flatMap_singleton]
    exact congrArg (List.map fun q => (q.1, [a] ++ q.2)) ih

/-- Suppose `a` has the length of row `r` and, with no west input, the open row yields exactly
`ys` up to permutation, each with no east output. Closing the row between relays for `x` and `y`
on input `x ++ a ++ y` then yields those outputs padded by `x` and `y`, up to permutation. -/
theorem extend_row (x y a : Stripe) (r : Row) (ys : List Stripe) (hlen : a.length = r.length)
    (h : (row r none a).Perm (ys.map fun b => (none, b))) :
    (closed (relay (mask x) ++ r ++ relay (mask y)) (x ++ a ++ y)).Perm
      (ys.map fun b => x ++ b ++ y) := by
  have hl : x.length = (relay (mask x)).length := by simp [mask, relay]
  have h₁ : (row (relay (mask x) ++ r) none (x ++ a)).Perm
      (ys.map fun b => (none, x ++ b)) := by
    rw [row_append _ _ _ _ _ hl, row_relay, List.flatMap_singleton]
    simpa only [List.map_map, Function.comp_def] using
      (h.map fun q : Port × Stripe => (q.1, x ++ q.2))
  have h₂ : (x ++ a).length = (relay (mask x) ++ r).length := by
    rw [List.length_append, List.length_append, hl, hlen]
  rw [closed, row_append _ _ _ _ _ h₂]
  refine ((h₁.flatMap_right _).flatMap_right _).trans ?_
  simp only [List.flatMap_map, row_relay, List.map_cons, List.map_nil, Option.isNone_none,
    ↓reduceIte, ← List.map_eq_flatMap]
  exact List.Perm.refl _

private def Routes (a b : Word) : Prop :=
  ∃ S : Sheet, Rect a.length S ∧ ∀ x, mask x = a →
    ∃ y, mask y = b ∧ bits y = bits x ∧ sweep S x = [y]

private theorem slide (p q : Word) (a b : Bool) :
    Routes (p ++ a :: b :: q) (p ++ b :: a :: q) := by
  by_cases he : a = b
  · subst b
    exact ⟨[], by simp [Rect], fun x hx => ⟨x, hx, rfl, rfl⟩⟩
  let r := if a then [bendNE, bendSW] else [bendSE, bendNW]
  refine ⟨[relay p ++ r ++ relay q], ?_, ?_⟩
  · have hr : r.length = 2 := by unfold r; split <;> rfl
    simp only [Rect, List.mem_singleton, forall_eq, List.length_append, relay,
      List.length_map, List.length_cons, hr]
    omega
  · intro x hx
    obtain ⟨u, v, rfl, hu, hv⟩ := List.map_eq_append_iff.mp hx
    obtain ⟨i, t, rfl, hi, ht⟩ := List.map_eq_cons_iff.mp hv
    obtain ⟨j, z, rfl, hj, hz⟩ := List.map_eq_cons_iff.mp ht
    change mask u = p at hu
    change mask z = q at hz
    have hrow : row r none [i, j] = [(none, [j, i])] := by
      unfold r
      subst a b
      cases i <;> cases j <;> first | contradiction | apply leftSlide | apply rightSlide
    have hlen : [i, j].length = r.length := by unfold r; split <;> rfl
    have hs := (extend_row u z [i, j] r [[j, i]] hlen (hrow ▸ List.Perm.refl _)).eq_singleton
    refine ⟨u ++ j :: i :: z, ?_, ?_, ?_⟩
    · rw [mask, List.map_append, ← mask, hu]
      change p ++ j.isSome :: i.isSome :: mask z = _
      rw [hj, hi, hz]
    · subst a b
      cases i <;> cases j <;> simp_all only [bits, List.reduceOption, List.filterMap_append,
        Option.isSome_none, Option.isSome_some, not_true_eq_false] <;> rfl
    · rw [← hu, ← hz, sweep]
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
      rw [hs, List.flatMap_singleton, sweep]

private theorem routing {a b : Word} (h : a.Perm b) (p : Word) : Routes (p ++ a) (p ++ b) := by
  induction h generalizing p with
  | nil => exact ⟨[], by simp [Rect], fun x hx => ⟨x, hx, rfl, rfl⟩⟩
  | cons x h ih => simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [x])
  | swap x y l => exact slide p l y x
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨S, hs, hu⟩ := ih₁ p
    obtain ⟨T, ht, hv⟩ := ih₂ p
    refine ⟨S ++ T, ?_, fun x hx => ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hm | hm
      · exact hs r hm
      · exact (ht r hm).trans (h₁.append_left p).length_eq.symm
    · obtain ⟨y, hy, hb, he⟩ := hu x hx
      obtain ⟨z, hz, hc, hf⟩ := hv y hy
      exact ⟨z, hz, hc.trans hb, by rw [sweep_append, he, List.flatMap_singleton, hf]⟩

/-- For permuted masks `a` and `b`, there exists a rectangular sheet of their common width whose
only output on `x` is `y` whenever `x` and `y` have masks `a` and `b` and equal lists of live
bits. -/
theorem route {a b : Word} (h : a.Perm b) :
    ∃ S : Sheet, Rect a.length S ∧ ∀ x y, mask x = a → mask y = b → bits x = bits y →
      sweep S x = [y] := by
  obtain ⟨S, hs, ht⟩ := routing h []
  refine ⟨S, hs, fun x y hx hy he => ?_⟩
  obtain ⟨z, hz, hb, hrun⟩ := ht x hx
  rwa [stripe_eq (hz.trans hy.symm) (hb.trans he)] at hrun

/-- A mask of length `w` with `n` true entries is a permutation of the packed mask for `w` and
`n`. -/
theorem perm_packed {w n : ℕ} {a : Word} (hlen : a.length = w) (hcount : a.count true = n) :
    a.Perm (packed w n) := by
  have hsum : a.count false + a.count true = a.length := by
    clear hlen hcount
    induction a with
    | nil => rfl
    | cons x xs ih => cases x <;> simp <;> omega
  rw [List.perm_iff_count]
  intro b
  cases b <;> simp [packed, List.count_replicate] <;> omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
