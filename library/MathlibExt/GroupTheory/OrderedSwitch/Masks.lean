/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderedSwitch.Interval
public import MathlibExt.GroupTheory.OrderedSwitch.Labels
import MathlibExt.GroupTheory.Permutation.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous interval actions

For each integer center `i`, repeat an interval action with period four, retaining only the
copies indexed by a set of integers. The unrestricted actions can compress a whole family of
intervals into translates of an arbitrarily small interval.
-/

noncomputable section

open Equiv Set
open scoped commutatorElement

namespace OrderedSwitch

/-- The copy of `(-1,1)` centered at `i + 4k`. -/
@[expose] public def cell (i k : ℤ) : Set ℚ := Ioo (i + 4 * (k : ℚ) - 1) (i + 4 * (k : ℚ) + 1)

/-- Coordinates in the `k`th cell of the family centered at `i`. -/
@[expose] public def point (i k : ℤ) (t : Segment) : ℚ := i + 4 * (k : ℚ) + t.val

variable {i j k l : ℤ} {x y : ℚ} {A B : Set ℤ} {p q : Perm Segment}

/-- A point in local coordinates lies in its cell. -/
public lemma point_mem (i k : ℤ) (t : Segment) : point i k t ∈ cell i k := by
  obtain ⟨h, h'⟩ := t.property
  simp only [cell, point, mem_Ioo]
  constructor <;> linarith

/-- The coordinate map covers exactly one cell. -/
public lemma mem_cell_iff : x ∈ cell i k ↔ ∃ t, x = point i k t := by
  refine ⟨fun h ↦ ?_, by rintro ⟨t, rfl⟩; exact point_mem _ _ _⟩
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨⟨x - (i + 4 * (k : ℚ)), by constructor <;> linarith⟩, by simp [point]⟩

/-- Cells in the same family have pairwise disjoint interiors. -/
public lemma cell_unique (hx : x ∈ cell i k) (hy : x ∈ cell i l) : k = l := by
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨h₃, h₄⟩ := hy
  have a : (k : ℚ) < l + 1 := by linarith
  have b : (l : ℚ) < k + 1 := by linarith
  have : k < l + 1 := by exact_mod_cast a
  have : l < k + 1 := by exact_mod_cast b
  omega

open scoped Classical in
private def act (i : ℤ) (A : Set ℤ) (p : Perm Segment) (x : ℚ) : ℚ :=
  if h : ∃ z : ℤ × Segment, x = point i z.1 z.2 then
    point i h.choose.1 ((if h.choose.1 ∈ A then p else 1) h.choose.2)
  else x

open scoped Classical in
private lemma act_point (i k : ℤ) (A : Set ℤ) (p : Perm Segment) (t : Segment) :
    act i A p (point i k t) = point i k ((if k ∈ A then p else 1) t) := by
  have h : ∃ z : ℤ × Segment, point i k t = point i z.1 z.2 := ⟨(k, t), rfl⟩
  rw [act, dite_eq_left h]
  have e := h.choose_spec
  have ek : h.choose.1 = k := cell_unique (mem_cell_iff.mpr ⟨_, e⟩) (point_mem i k t)
  rw [ek] at e ⊢
  have et : t = h.choose.2 := Subtype.ext (add_left_cancel e)
  exact congrArg (fun z ↦ point i k ((if k ∈ A then p else 1) z)) et.symm

private lemma act_out (h : ∀ k, x ∉ cell i k) (A : Set ℤ) (p : Perm Segment) : act i A p x = x := by
  apply dite_eq_right
  rintro ⟨⟨k, t⟩, rfl⟩
  exact h k (point_mem i k t)

private lemma act_mul (i : ℤ) (A : Set ℤ) (p q : Perm Segment) (x : ℚ) :
    act i A (p * q) x = act i A p (act i A q x) := by
  by_cases h : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    by_cases e : k ∈ A <;> simp [act_point, e]
  · push Not at h
    rw [act_out h, act_out h, act_out h]

private lemma act_one (i : ℤ) (A : Set ℤ) (x : ℚ) : act i A 1 x = x := by
  by_cases h : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    simp [act_point]
  · exact act_out (not_exists.mp h) _ _

/-- Repeat a permutation on the cells selected by `A`, fixing the rest of the line. -/
public def mask (i : ℤ) (A : Set ℤ) : Perm Segment →* Perm ℚ where
  toFun p := ⟨act i A p, act i A p⁻¹,
    fun x ↦ by rw [← act_mul, inv_mul_cancel, act_one],
    fun x ↦ by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := Perm.ext (act_one i A)
  map_mul' p q := Perm.ext (act_mul i A p q)

open scoped Classical in
/-- On each cell a masked action is either the local action or the identity. -/
public lemma mask_point (i k : ℤ) (A : Set ℤ) (p : Perm Segment) (t : Segment) :
    mask i A p (point i k t) = point i k ((if k ∈ A then p else 1) t) := act_point _ _ _ _ _

private lemma mask_out (h : ∀ k, x ∉ cell i k) (A : Set ℤ) (p : Perm Segment) : mask i A p x = x :=
  act_out h _ _

/-- Unselected cells are fixed pointwise. -/
public lemma mask_fixed (hx : x ∈ cell i k) (hk : k ∉ A) (p : Perm Segment) : mask i A p x = x := by
  obtain ⟨t, rfl⟩ := mem_cell_iff.mp hx
  simp [mask_point, hk]

/-- Every moved point belongs to a selected cell. -/
public lemma mask_support (h : mask i A p x ≠ x) : ∃ k ∈ A, x ∈ cell i k := by
  by_cases hx : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := hx
    exact ⟨k, by_contra fun hn ↦ h (mask_fixed hk hn p), hk⟩
  · exact (h (mask_out (not_exists.mp hx) _ _)).elim

private lemma mask_preserves (h : x ∈ cell i k) (A : Set ℤ) (p : Perm Segment) :
    mask i A p x ∈ cell i k := by
  obtain ⟨t, rfl⟩ := mem_cell_iff.mp h
  rw [mask_point]
  exact point_mem _ _ _

private lemma mask_strict (hp : StrictMono p) (i : ℤ) (A : Set ℤ) : StrictMono (mask i A p) := by
  have side {k : ℤ} {x y : ℚ} (hx : x ∈ cell i k) (hy : y ∉ cell i k) :
      (x < y → mask i A p x < y) ∧ (y < x → y < mask i A p x) := by
    obtain ⟨a, b⟩ := mask_preserves hx A p
    obtain ⟨c, d⟩ := hx
    simp only [cell, mem_Ioo, not_and, not_lt] at hy
    constructor <;> intro h <;> by_contra! e <;> linarith [hy (by linarith)]
  intro x y h
  by_cases hs : ∃ k, x ∈ cell i k ∧ y ∈ cell i k
  · obtain ⟨k, hx, hy⟩ := hs
    obtain ⟨s, rfl⟩ := mem_cell_iff.mp hx
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hy
    have e : s.val < t.val := lt_of_add_lt_add_left h
    rw [mask_point, mask_point]
    apply add_lt_add_right
    split
    · exact hp e
    · exact e
  have h' : mask i A p x < y := by
    by_cases e : mask i A p x = x
    · rwa [e]
    obtain ⟨k, _, hk⟩ := mask_support e
    exact (side hk (fun hy ↦ hs ⟨k, hk, hy⟩)).1 h
  by_cases e : mask i A p y = y
  · rwa [e]
  obtain ⟨k, _, hk⟩ := mask_support e
  apply (side hk ?_).2 h'
  intro hx
  have hy := mask_preserves hx A p⁻¹
  rw [map_inv, Perm.inv_def, symm_apply_apply] at hy
  exact hs ⟨k, hy, hk⟩

/-- Commutators of two masked actions restrict the local commutator to the intersection. -/
public lemma mask_inter (i : ℤ) (A B : Set ℤ) (p q : Perm Segment) :
    mask i (A ∩ B) ⁅p, q⁆ = ⁅mask i A p, mask i B q⁆ := by
  apply Perm.ext
  intro x
  rw [commutatorElement_def (mask i A p), ← map_inv, ← map_inv]
  by_cases h : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;>
      simp [mask_point, ha, hb, commutatorElement_def, Perm.inv_def]
  · simp only [Perm.mul_apply, mask_out (not_exists.mp h)]

/-- Combine two restrictions by removing their overlap once. -/
public lemma mask_union (i : ℤ) (A B : Set ℤ) (p : Perm Segment) :
    mask i (A ∪ B) p = mask i A p * (mask i (A ∩ B) p)⁻¹ * mask i B p := by
  apply Perm.ext
  intro x
  rw [← map_inv]
  by_cases h : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [mask_point, ha, hb, Perm.inv_def]
  · simp only [Perm.mul_apply, mask_out (not_exists.mp h)]

/-- Split an unrestricted action into two complementary restrictions as permutations. -/
public lemma mask_split (i : ℤ) (A : Set ℤ) (p : Perm Segment) :
    mask i univ p = mask i A p * mask i Aᶜ p := by
  apply Perm.ext
  intro x
  by_cases h : ∃ k, x ∈ cell i k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    by_cases ha : k ∈ A <;> simp [mask_point, ha]
  · simp only [Perm.mul_apply, mask_out (not_exists.mp h)]

/-- A finitely generated perfect group acting with dense orbits inside a cell. -/
public def localGroup : Subgroup (Perm Segment) := exists_intervalGroup.choose

/-- The properties of the chosen local group. -/
public theorem local_spec : Group.FG localGroup ∧ Group.IsPerfect localGroup ∧
    (∀ p ∈ localGroup, StrictMono p) ∧
    ∀ x a b : Segment, a < b → ∃ p ∈ localGroup, p x ∈ Ioo a b :=
  exists_intervalGroup.choose_spec

private def copies (i : ℤ) (A : Set ℤ) := ((mask i A).comp localGroup.subtype).range

/-- Four unrestricted families and one family selected by the binary labeling. -/
public def switches : Subgroup (Perm ℚ) :=
  copies 0 univ ⊔ copies 1 univ ⊔ copies 2 univ ⊔ copies 3 univ ⊔ copies 0 label

/-- The switch group is finitely generated since each defining copy is. -/
public theorem switches_fg : Group.FG switches := by
  have := local_spec.1
  have fg (i : ℤ) (A : Set ℤ) : (copies i A).FG :=
    (Group.fg_iff_subgroup_fg _).mp (by unfold copies; infer_instance)
  exact (Group.fg_iff_subgroup_fg _).mpr
    (((((fg _ _).sup (fg _ _)).sup (fg _ _)).sup (fg _ _)).sup (fg _ _))

/-- Test containment of the switch group on its generating copies. -/
public lemma switches_le {N : Subgroup (Perm ℚ)}
    (h : ∀ i p, p ∈ localGroup → mask i univ p ∈ N)
    (hc : ∀ p ∈ localGroup, mask 0 label p ∈ N) : switches ≤ N := by
  have inc (i : ℤ) : copies i univ ≤ N := by
    rintro _ ⟨p, rfl⟩
    exact h i p p.property
  refine sup_le (sup_le (sup_le (sup_le (inc _) (inc _)) (inc _)) (inc _)) ?_
  rintro _ ⟨p, rfl⟩
  exact hc p p.property

/-- Every switch preserves the strict order. -/
public theorem switches_inc {g : Perm ℚ} (hg : g ∈ switches) : StrictMono g := by
  have h : switches ≤ MetaMathlibExt.orderAutSubgroup ℚ :=
    switches_le (fun i p hp _ _ ↦ (mask_strict (local_spec.2.2.1 p hp) i _).lt_iff_lt.symm)
      (fun p hp _ _ ↦ (mask_strict (local_spec.2.2.1 p hp) _ _).lt_iff_lt.symm)
  exact fun _ _ e ↦ (h hg _ _).mp e

/-- The distinguished restricted copy belongs to the switch group. -/
public lemma label_mem (hp : p ∈ localGroup) : mask 0 label p ∈ switches :=
  (show copies 0 label ≤ switches from le_sup_right) ⟨⟨p, hp⟩, rfl⟩

private lemma reindex (i l : ℤ) (p : Perm Segment) :
    mask (i + 4 * l) univ p = mask i univ p := by
  have e (k : ℤ) (t : Segment) : point (i + 4 * l) k t = point i (k + l) t := by
    simp only [point, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  apply Perm.ext
  intro x
  by_cases hx : ∃ k, x ∈ cell (i + 4 * l) k
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    rw [mask_point, e, e, mask_point]
    simp
  · rw [mask_out (not_exists.mp hx)]
    symm
    apply mask_out
    intro k hk
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hk
    exact hx ⟨k - l, mem_cell_iff.mpr ⟨t, by rw [e, sub_add_cancel]⟩⟩

/-- Reducing the center modulo four gives every unrestricted family. -/
public lemma full_mem (i : ℤ) (hp : p ∈ localGroup) : mask i univ p ∈ switches := by
  have h : copies (i % 4) univ ≤ switches := by
    unfold switches
    have h₁ := Int.emod_nonneg i (by decide : (4 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos i (by decide : (0 : ℤ) < 4)
    have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h]
    · exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    · exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
  have e := reindex (i % 4) (i / 4) p
  rw [Int.emod_add_mul_ediv] at e
  rw [e]
  exact h ⟨⟨p, hp⟩, rfl⟩

/-- Translating by a whole number of periods shifts the cell index. -/
private lemma point_shift (i j k : ℤ) (t : Segment) :
    point i j t + 4 * k = point i (j + k) t := by simp only [point, Int.cast_add]; ring

private lemma mask_shift (i : ℤ) (A : Set ℤ) (p : Perm Segment) (x : ℚ) :
    ∃ r : ℤ, ∀ k : ℤ, (r + k ∈ A ↔ r ∈ A) →
      mask i A p (x + 4 * k) = mask i A p x + 4 * k := by
  by_cases h : ∃ r, x ∈ cell i r
  · obtain ⟨r, hr⟩ := h
    obtain ⟨t, rfl⟩ := mem_cell_iff.mp hr
    refine ⟨r, fun k hk ↦ ?_⟩
    rw [point_shift, mask_point, mask_point, point_shift]
    by_cases ha : r ∈ A
    · rw [ite_eq_left (hk.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (mt hk.mp ha), ite_eq_right ha]
  · refine ⟨0, fun k _ ↦ ?_⟩
    rw [mask_out (not_exists.mp h)]
    apply mask_out
    intro r hr
    obtain ⟨t, ht⟩ := mem_cell_iff.mp hr
    apply h
    refine ⟨r - k, mem_cell_iff.mpr ⟨t, ?_⟩⟩
    apply add_right_cancel (b := 4 * (k : ℚ))
    rw [point_shift, sub_add_cancel, ht]

private def tracking (full : Prop) : Subgroup (Perm ℚ) where
  carrier := {g | ∀ x : ℚ, ∃ s : Finset ℤ, (full → s = ∅) ∧
    ∀ k ∈ matchesAt s, g (x + 4 * k) = g x + 4 * k}
  one_mem' := fun _ ↦ ⟨∅, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' := by
    intro f g hf hg x
    obtain ⟨s, hs, h⟩ := hg x
    obtain ⟨t, ht, h'⟩ := hf (g x)
    refine ⟨s ∪ t, fun e ↦ by simp [hs e, ht e], fun k hk ↦ ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, h k (fun r hr ↦ hk r (Finset.mem_union_left _ hr))]
    exact h' k (fun r hr ↦ hk r (Finset.mem_union_right _ hr))
  inv_mem' := by
    intro g hg x
    obtain ⟨s, hs, h⟩ := hg (g.symm x)
    refine ⟨s, hs, fun k hk ↦ ?_⟩
    apply g.injective
    simp only [Perm.inv_def, apply_symm_apply, h k hk]

private lemma full_tracking (full : Prop) (i : ℤ) (p : Perm Segment) :
    mask i univ p ∈ tracking full := by
  intro x
  obtain ⟨_, h⟩ := mask_shift i univ p x
  exact ⟨∅, fun _ ↦ rfl, fun k _ ↦ h k (by simp)⟩

/-- At each fixed input, a finite label pattern suffices to reproduce a switch's value
up to translation by four times the shift. -/
public theorem replay {g : Perm ℚ} (hg : g ∈ switches) (x : ℚ) :
    ∃ s : Finset ℤ, ∀ k ∈ matchesAt s, g (x + 4 * k) = g x + 4 * k := by
  have h : switches ≤ tracking False := by
    refine switches_le (fun i p _ ↦ full_tracking _ i p) ?_
    intro p _ y
    obtain ⟨r, e⟩ := mask_shift 0 label p y
    exact ⟨{r}, False.elim, fun k hk ↦ e k (hk r (by simp))⟩
  obtain ⟨s, _, hs⟩ := h hg x
  exact ⟨s, hs⟩

private def periodic := switches ⊓ tracking True

private lemma move_in (i : ℤ) (hx : x ∈ cell i 0) {a b : ℚ} (hab : a < b)
    (ha : a < i + 1) (hb : i - 1 < b) :
    ∃ p ∈ localGroup, mask i univ p x ∈ Ioo a b := by
  obtain ⟨t, rfl⟩ := mem_cell_iff.mp hx
  have h : max a (i - 1 : ℚ) < min b (i + 1 : ℚ) :=
    max_lt (lt_min hab ha) (lt_min hb (by linarith))
  obtain ⟨c, hc, hc'⟩ := exists_between h
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  obtain ⟨hc₁, hc₂⟩ := max_lt_iff.mp hc
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd'
  let u : Segment := ⟨c - i, by constructor <;> linarith⟩
  let v : Segment := ⟨d - i, by constructor <;> linarith⟩
  obtain ⟨p, hp, h₁, h₂⟩ := local_spec.2.2.2 t u v (by
    change c - (i : ℚ) < d - (i : ℚ)
    linarith)
  change c - (i : ℚ) < (p t).val at h₁
  change (p t).val < d - (i : ℚ) at h₂
  refine ⟨p, hp, ?_⟩
  rw [mask_point]
  simp only [mem_univ, ite_true, point, Int.cast_zero, mem_Ioo]
  constructor <;> linarith

private lemma repeat_mem (i : ℤ) (hp : p ∈ localGroup) : mask i univ p ∈ periodic :=
  ⟨full_mem _ hp, full_tracking _ _ _⟩

private lemma move_center (i : ℤ) {a b : ℚ} (hab : a < b) :
    ∃ g ∈ periodic, g i ∈ Ioo a b := by
  let reach (j : ℤ) := ∃ g ∈ periodic, g i ∈ cell j 0
  have step {j k : ℤ} (h : reach j) (lo : j - 1 ≤ k) (hi : k ≤ j + 1) : reach k := by
    obtain ⟨g, hg, hx⟩ := h
    have l : (j : ℚ) - 1 ≤ k := by exact_mod_cast lo
    have r : (k : ℚ) ≤ j + 1 := by exact_mod_cast hi
    obtain ⟨p, hp, e⟩ := move_in j hx (a := k - 1) (b := k + 1)
      (by linarith) (by linarith) (by linarith)
    exact ⟨_, periodic.mul_mem (repeat_mem _ hp) hg, by simpa [cell] using e⟩
  have all (d : ℤ) : reach (i + d) := by
    induction d using Int.induction_on with
    | zero => exact ⟨1, periodic.one_mem, by simp [cell]⟩
    | succ n ih => exact step ih (by omega) (by omega)
    | pred n ih => exact step ih (by omega) (by omega)
  have h := all (⌊a⌋ - i)
  rw [show i + (⌊a⌋ - i) = ⌊a⌋ by omega] at h
  obtain ⟨g, hg, hx⟩ := h
  obtain ⟨p, hp, e⟩ := move_in _ hx hab (Int.lt_floor_add_one a) (by linarith [Int.floor_le a])
  exact ⟨_, periodic.mul_mem (repeat_mem _ hp) hg, e⟩

private lemma compress_zero (i : ℤ) {a b : ℚ} (hab : a < b) :
    ∃ g ∈ periodic, ∀ x ∈ cell i 0, g x ∈ Ioo a b := by
  obtain ⟨g, hg, h₁, h₂⟩ := move_center i hab
  have mg : StrictMono g := switches_inc hg.1
  have la : g.symm a < i := mg.lt_iff_lt.mp (by simpa using h₁)
  have rb : (i : ℚ) < g.symm b := mg.lt_iff_lt.mp (by simpa using h₂)
  obtain ⟨p, hp, pl, pr⟩ := move_in (i - 1) (x := i - 1) (by simp [cell])
    (max_lt la (show (i : ℚ) - 1 < i by linarith))
    (by push_cast; exact (max_lt la (by linarith)).trans_le (by linarith)) (by push_cast; linarith)
  obtain ⟨q, hq, ql, qr⟩ := move_in (i + 1) (x := i + 1) (by simp [cell])
    rb (by push_cast; linarith) (by push_cast; linarith)
  let u := mask (i - 1) univ p
  let v := mask (i + 1) univ q
  have fixR : u (i + 1) = i + 1 := by
    apply mask_out
    intro k hk
    obtain ⟨l, r⟩ := hk
    push_cast at l r
    rcases le_or_gt k 0 with h | h
    · linarith [show (k : ℚ) ≤ 0 by exact_mod_cast h]
    · linarith [show (1 : ℚ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)]
  have fixL : v (u (i - 1)) = u (i - 1) := by
    apply mask_out
    intro k hk
    obtain ⟨l, r⟩ := hk
    push_cast at l r
    change u (i - 1) < (i : ℚ) at pr
    have hl : (i : ℚ) - 1 < u (i - 1) := (le_max_right _ _).trans_lt pl
    rcases le_or_gt 0 k with h | h
    · linarith [show (0 : ℚ) ≤ k by exact_mod_cast h]
    · linarith [show (k : ℚ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)]
  let f := g * (v * u)
  have hf : f ∈ periodic := periodic.mul_mem hg
    (periodic.mul_mem (repeat_mem _ hq) (repeat_mem _ hp))
  have mf : StrictMono f := switches_inc hf.1
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  have hx' : (i : ℚ) - 1 < x ∧ x < i + 1 := by simpa [cell] using hx
  refine ⟨lt_trans ?_ (mf hx'.1), lt_trans (mf hx'.2) ?_⟩
  · change a < g (v (u (i - 1)))
    rw [fixL]
    simpa using mg ((le_max_left _ _).trans_lt pl)
  · change g (v (u (i + 1))) < b
    rw [fixR]
    simpa using mg qr

/-- Compress all cells simultaneously into the corresponding translates of any given
nonempty interval, using one element of the group. -/
public theorem compress (i : ℤ) {a b : ℚ} (hab : a < b) :
    ∃ g ∈ switches, ∀ k : ℤ, ∀ x ∈ cell i k, g x ∈ Ioo (a + 4 * k) (b + 4 * k) := by
  obtain ⟨g, hg, h⟩ := compress_zero i hab
  refine ⟨g, hg.1, fun k x hx ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mem_cell_iff.mp hx
  obtain ⟨s, hs, he⟩ := hg.2 (point i 0 t)
  have hk : k ∈ matchesAt s := by simp [hs trivial, matchesAt]
  have e := point_shift i 0 k t
  rw [zero_add] at e
  rw [← e, he k hk]
  exact ⟨add_lt_add_left (h _ (point_mem i 0 t)).1 _, add_lt_add_left (h _ (point_mem i 0 t)).2 _⟩

end OrderedSwitch
