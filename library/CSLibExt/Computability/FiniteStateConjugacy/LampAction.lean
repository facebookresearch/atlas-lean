/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.BinaryAddress
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Elementary changes of a lamp index

Adding a vector translates every lamp and the cursor together. Switching one lamp changes
only the indicated flag, and only when the preceding address agrees with the lamp's address.
The translations with both coordinates between minus one and one need only nine carry states.
A lamp at the origin needs only the information whether the prefix address is still zero.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

open scoped symmDiff

variable {C : Type}

/-- An empty lamp set with the cursor at the origin. -/
def home : Index C := (∅, 0)

/-- Move a site by `z`, leaving its tag fixed. -/
def shiftSite (z : Point) : Equiv.Perm (Site C) :=
  (Equiv.addLeft z).prodCongr (Equiv.refl C)

/-- Move all the sites and the cursor by `z`. -/
def slide (z : Point) : Equiv.Perm (Index C) :=
  (shiftSite z).finsetCongr.prodCongr (Equiv.addLeft z)

/-- Translation on an index acts on both coordinates. -/
theorem slide_apply (z : Point) (i : Index C) :
    slide z i = (i.1.map (shiftSite z).toEmbedding, z + i.2) := rfl

/-- Two translations on indices compose by adding their offsets. -/
theorem slide_add (p z : Point) (i : Index C) : slide p (slide z i) = slide (p + z) i := by
  simp only [slide_apply, Finset.map_map, ← add_assoc]
  congr 2
  ext a
  · exact (add_assoc p.1 z.1 a.1.1).symm
  · exact (add_assoc p.2 z.2 a.1.2).symm
  · rfl

/-- The zero translation fixes every index. -/
@[simp] theorem slide_zero (i : Index C) : slide 0 i = i := by
  have h : (shiftSite (C := C) 0).toEmbedding = Function.Embedding.refl _ := by
    ext a <;> simp [shiftSite]
  simp [slide_apply, h]

/-- Integer offsets with both coordinates between `-1` and `1`, inclusive. -/
abbrev Small := ↥(Finset.Icc ((-1, -1) : Point) (1, 1))

/-- Reaching zero and being closed under small steps suffice for a property of grid points. -/
theorem grid_induction {P : Point → Prop} (zero : P 0)
    (step : ∀ (e : Small) (p : Point), P p → P (e.val + p)) (p : Point) : P p := by
  obtain ⟨x, y⟩ := p
  have axis : P (x, 0) := by
    induction x using Int.induction_on with
    | zero => exact zero
    | succ i ih => simpa [add_comm] using step ⟨(1, 0), by decide⟩ _ ih
    | pred i ih => simpa [sub_eq_add_neg, add_comm] using step ⟨(-1, 0), by decide⟩ _ ih
  induction y using Int.induction_on with
  | zero => exact axis
  | succ i ih => simpa [add_comm] using step ⟨(0, 1), by decide⟩ _ ih
  | pred i ih => simpa [sub_eq_add_neg, add_comm] using step ⟨(0, -1), by decide⟩ _ ih

variable [DecidableEq C]

/-- Toggle a single site, without moving the cursor. -/
def toggle (a : Site C) : Equiv.Perm (Index C) where
  toFun i := (i.1 ∆ {a}, i.2)
  invFun i := (i.1 ∆ {a}, i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- By `Equiv.symm_apply_apply`, toggling twice undoes the first toggle. -/
@[simp] theorem toggle_twice (a : Site C) (i : Index C) : toggle a (toggle a i) = i :=
  (toggle a).symm_apply_apply i

/-- By `symmDiff_right_comm`, toggles commute at all pairs of sites. -/
theorem toggle_comm (a b : Site C) (i : Index C) :
    toggle a (toggle b i) = toggle b (toggle a i) := Prod.ext (symmDiff_right_comm ..) rfl

/-- By `Finset.image_symmDiff`, translation moves the site of a toggle. -/
theorem slide_toggle (p : Point) (a : Site C) (i : Index C) :
    slide p (toggle a i) = toggle (shiftSite p a) (slide p i) := by
  simp only [slide_apply, toggle, Equiv.coe_fn_mk, Finset.map_eq_image]
  rw [Finset.image_symmDiff _ _ (shiftSite p).toEmbedding.injective, Finset.image_singleton]
  rfl

/-- By `Finset.symmDiff_eq_union`, toggling an unlit site inserts it. -/
theorem toggle_insert (a : Site C) (A : Finset (Site C)) (z : Point) (ha : a ∉ A) :
    toggle a (A, z) = (insert a A, z) := by
  exact Prod.ext ((Finset.symmDiff_eq_union (Finset.disjoint_singleton_right.mpr ha)).trans
    (Finset.union_singleton a A)) rfl

/-- By `symmDiff_of_ge`, toggling a lit site removes it. -/
theorem toggle_erase (a : Site C) (A : Finset (Site C)) (ha : a ∈ A) :
    A ∆ {a} = A.erase a :=
  (symmDiff_of_ge (α := Finset (Site C)) (Finset.singleton_subset_iff.mpr ha)).trans
    (Finset.sdiff_singleton_eq_erase a A)

/-- It suffices to start at home and close under small steps and origin toggles. -/
theorem index_induction {P : Index C → Prop} (base : P home)
    (hs : ∀ (e : Small) i, P i → P (slide e.val i))
    (ht : ∀ c i, P i → P (toggle (0, c) i)) (i : Index C) : P i := by
  have moveAll (i : Index C) (hi : P i) (p : Point) : P (slide p i) := by
    refine grid_induction (P := fun z => P (slide z i)) (by simpa) ?_ p
    intro e z hz
    rw [← slide_add]
    exact hs e _ hz
  obtain ⟨A, z⟩ := i
  induction A using Finset.induction_on with
  | empty => simpa [slide_apply, home] using moveAll home base z
  | @insert a A ha ih =>
    rw [← toggle_insert a A z ha]
    have h := moveAll _ (ht a.2 _ (moveAll _ ih (-a.1))) a.1
    rw [slide_toggle, slide_add, add_neg_cancel, slide_zero] at h
    simpa [shiftSite] using h

private theorem mask_slide (p : Point) (A : Finset (Site C)) (u : List Bits) :
    mask (A.map (shiftSite p).toEmbedding) (move p u) = mask A u := by
  have hinj : Function.Injective (move p) := by
    intro x y he
    simpa [move_add] using congrArg (move (-p)) he
  funext c
  rw [mask, mask, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if move p u = address (move p u).length (p + a.1) ∧ c = a.2 then (1 : ZMod 2)
    else 0) = _
  simp [← move_address, hinj.eq_iff]

private theorem mask_toggle (a : Site C) (A : Finset (Site C)) (u : List Bits) :
    mask (A ∆ {a}) u = mask A u + mask {a} u := by
  have ins (S : Finset (Site C)) (hs : a ∉ S) : mask (insert a S) u = mask S u + mask {a} u := by
    funext c
    simp only [Pi.add_apply, mask, Finset.sum_insert hs, Finset.sum_singleton]
    exact add_comm ..
  by_cases ha : a ∈ A
  · have he := toggle_erase a A ha
    have hh := ins (A.erase a) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase ha] at hh
    rw [he, hh, add_assoc]
    funext c
    simp only [Pi.add_apply, CharTwo.add_self_eq_zero, add_zero]
  have he : A ∆ {a} = insert a A := congrArg Prod.fst (toggle_insert a A 0 ha)
  rw [he, ins A ha]

/-- The home probe is the identity. -/
theorem probe_home : probe (home : Index C) = id := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [probe_snoc, ih]
    have hz : mask (∅ : Finset (Site C)) (bits w) = 0 := by ext; simp [mask]
    simp [home, hz]

/-- Postcomposing by an empty translation probe translates the index. -/
theorem probe_slide (p : Point) (i : Index C) :
    probe (∅, p) ∘ probe i = probe (slide p i) := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [Function.comp_apply, probe_snoc, bits_probe] at ih ⊢
    rw [ih, emit_add, carry_add, slide_apply, ← move_add, mask_slide]
    have hz (v : List Bits) : mask (∅ : Finset (Site C)) v = 0 := by ext; simp [mask]
    simp only [hz, add_zero]

/-- Postcomposing by a one-lamp probe toggles that lamp in the index. -/
theorem probe_toggle (a : Site C) (i : Index C) :
    probe ({a}, 0) ∘ probe i = probe (toggle a i) := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    simp only [Function.comp_apply, probe_snoc, bits_probe] at ih ⊢
    rw [ih]
    simp [toggle, mask_toggle, add_assoc]

/-- A probe that translates by a small offset has only small residual carries. -/
theorem carry_small (e : Small) (u : List Bits) : carry e.val u ∈ Finset.Icc (-1, -1) (1, 1) := by
  induction u generalizing e with
  | nil => exact e.property
  | cons a u ih =>
    have h : nextCarry e.val a ∈ Finset.Icc (-1, -1) (1, 1) := by
      have he := e.property
      simp only [Finset.mem_Icc, Prod.le_def, nextCarry] at he ⊢
      omega
    exact ih ⟨_, h⟩

/-- After a prefix a translation continues with exactly the residual carry. -/
theorem probe_slide_append (p : Point) (x y : List (Digit C)) :
    probe (∅, p) (x ++ y) = probe (∅, p) x ++ probe (∅, carry p (bits x)) y := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton y a ih =>
    have hz (v : List Bits) : mask (∅ : Finset (Site C)) v = 0 := by ext; simp [mask]
    rw [← List.append_assoc, probe_snoc, ih, probe_snoc (∅, carry p (bits x))]
    simp [bits, carry, hz]

private theorem mask_append (c : C) (x y : List Bits) :
    mask {(0, c)} (x ++ y) =
      if x = List.replicate x.length 0 then mask {(0, c)} y else 0 := by
  funext b
  have he : x ++ y = List.replicate (x.length + y.length) 0 ↔
      x = List.replicate x.length 0 ∧ y = List.replicate y.length 0 := by
    rw [List.replicate_add]
    exact ⟨fun h => List.append_inj h (by simp), fun h => congrArg₂ (· ++ ·) h.1 h.2⟩
  rw [mask, Finset.sum_singleton]
  simp only [List.length_append, address, move_zero, he]
  by_cases hx : x = List.replicate x.length 0
  · rw [ite_eq_left hx, mask, Finset.sum_singleton]
    simp only [address, move_zero, and_iff_right hx]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1.1)]
    rfl

/-- An origin toggle continues unchanged after a zero address and stops after any other one. -/
theorem probe_toggle_append (c : C) (x y : List (Digit C)) :
    probe ({(0, c)}, 0) (x ++ y) = probe ({(0, c)}, 0) x ++
      if bits x = List.replicate (bits x).length 0 then probe ({(0, c)}, 0) y else y := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton y a ih =>
    rw [← List.append_assoc, probe_snoc, ih]
    have hb : bits (x ++ y) = bits x ++ bits y := List.map_append
    simp only [carry_zero, emit_zero, move_zero, hb, mask_append]
    split <;> simp [probe_snoc]

end Cslib.FiniteStateConjugacy
