/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Ordering
import Mathlib.Tactic.DeriveFintype

/-!
# Matching the slots internal to a cell

The internal matching depends on seven bits. A lower piece uses two slots
from the ordered fans. Each middle edge and tail extension uses the third
slot of each endpoint. Those slots were reserved in the capacity calculation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Book

/-- Finite data of a cell needed for its layout, including the two kinds of
vertical links. The two horizontal pins also describe the row boundaries. -/
structure Mode where
  /-- Whether the physical row is odd. -/
  odd : Bool
  /-- Whether the cell is the westernmost in its row. -/
  west : Bool
  /-- Whether the cell is the easternmost in its row. -/
  east : Bool
  /-- Positive and negative mask bits. -/
  mask : Bool × Bool
  /-- Whether a vertical link uses the upper page. -/
  direct : Bool
  /-- Whether the two tails are paired with another cell. -/
  tails : Bool
  deriving DecidableEq, Fintype

/-- Two original or subdivision sites joined on the lower page, in either order. -/
def Low (z : Mode) (v w : ℕ) : Prop :=
  ∃ e, ((e, v, w) ∈ lower z.odd ∨ (e, w, v) ∈ lower z.odd) ∧ live z.west z.east z.mask e

/-- Third slot of a site within its block. -/
def third (odd : Bool) (v : ℕ) := 3 * pos odd v + 2

/-- Middle edge of a subdivided conflict, in either order, on the third slots
of the corresponding interior sites. -/
def Mid (odd : Bool) (a b : ℕ) : Prop :=
  ∃ v w, ((v, w) ∈ upper odd ∨ (w, v) ∈ upper odd) ∧ a = third odd v ∧ b = third odd w

/-- Two nested extensions from positions six and seven to the final two
positions, or an isolated edge when there is no vertical tail link. -/
def TailEdge (paired : Bool) (a b : ℕ) : Prop :=
  if paired then (a = 20 ∧ b = 1412) ∨ (a = 23 ∧ b = 1409) ∨
    (b = 20 ∧ a = 1412) ∨ (b = 23 ∧ a = 1409)
  else (a = 1409 ∧ b = 1412) ∨ (b = 1409 ∧ a = 1412)

/-- The symmetric matching on the slots of one block, before adding
intercell links. The page bit is true on the upper page. -/
def Inside (z : Mode) (p : Bool) (a b : ℕ) : Prop :=
  if p then Mid z.odd a b ∨ TailEdge z.tails a b
  else ∃ v w, Low z v w ∧ a = anchor z.odd z.mask.2 v w ∧ b = anchor z.odd z.mask.2 w v

variable {z : Mode} {odd p q : Bool} {a b c d v w : ℕ}

/-- Both oriented incidences of an active lower edge belong to the fans. -/
theorem Low.fans (h : Low z v w) :
    w ∈ fan z.odd z.mask.2 v ∧ v ∈ fan z.odd z.mask.2 w := by
  obtain ⟨e, he | he, ha⟩ := h
  · exact mem_fan (odd := z.odd) (p := (v, w)) (q := z.mask) (e := e) he ha
  · exact (mem_fan (odd := z.odd) (p := (w, v)) (q := z.mask) (e := e) he ha).symm

private theorem mid_sites (h : (v, w) ∈ upper odd ∨ (w, v) ∈ upper odd) :
    311 ≤ v ∧ v < 469 ∧ 311 ≤ w ∧ w < 469 ∧
    ((v - 311) / 2 = (w - 311) / 2) ∧ v ≠ w := by
  simp only [upper, List.mem_map, List.mem_range, (splits_spec odd).1, middle,
    Prod.mk.injEq] at h
  rcases h with ⟨i, hi, he⟩ | ⟨i, hi, he⟩ <;> omega

private theorem third_inj (h : third odd v = third odd w) : v = w := by
  apply pos_injective odd
  unfold third at h
  omega

private theorem mid_bounds (h : Mid odd a b) :
    26 ≤ a ∧ a < 1407 ∧ 26 ≤ b ∧ b < 1407 ∧ a ≠ b := by
  obtain ⟨v, w, he, rfl, rfl⟩ := h
  rcases he with he | he <;>
    have ht := (upper_page odd).1 _ he <;> simp only [interval] at ht <;>
      unfold third <;> omega

private theorem mid_unique (h : Mid odd a b) (h' : Mid odd a c) : b = c := by
  obtain ⟨v, w, he, rfl, rfl⟩ := h
  obtain ⟨u, t, he', ha, rfl⟩ := h'
  obtain rfl := third_inj ha
  have := mid_sites he
  have := mid_sites he'
  exact congrArg (third odd) (show w = t by omega)

private theorem mid_interval (h : Mid odd a b) (hab : a < b) :
    ∃ e ∈ upper odd, a = 3 * (interval odd e).1 + 2 ∧ b = 3 * (interval odd e).2 + 2 := by
  obtain ⟨v, w, he, rfl, rfl⟩ := h
  unfold third at hab
  rcases he with he | he <;> refine ⟨_, he, ?_⟩ <;> simp only [third, interval] <;> omega

private theorem mid_nested (h : Mid odd a b) (h' : Mid odd c d) (hab : a < b) (hcd : c < d)
    (hl : a < c) (hm : c < b) : d ≤ b := by
  obtain ⟨e, he, he₁, he₂⟩ := mid_interval h hab
  obtain ⟨f, hf, hf₁, hf₂⟩ := mid_interval h' hcd
  have hn := (upper_page odd).2 _ he _ hf
  dsimp only at hn
  omega

private theorem low_bounds (h : Low z v w) :
    anchor z.odd z.mask.2 v w < 1407 ∧
      anchor z.odd z.mask.2 v w ≠ anchor z.odd z.mask.2 w v := by
  obtain ⟨hw, hv⟩ := h.fans
  have := anchor_bounds hw
  have := anchor_bounds hv
  have := fan_ends hw
  omega

private theorem low_ne_third (h : Low z v w) {u : ℕ} (hu : capacity u = 2) :
    anchor z.odd z.mask.2 v w ≠ third z.odd u := by
  intro he
  have hs := slot_lt h.fans.1
  have hb := anchor_bounds h.fans.1
  unfold third at he
  have : v = u := pos_injective z.odd (by omega)
  rw [← this] at hu
  unfold anchor at he
  omega

/-- A lower attachment cannot take the third slot of any of the eight
leading port sites. -/
theorem Low.ne_port (h : Low z v w) {i : ℕ} (hi : i < 8) :
    anchor z.odd z.mask.2 v w ≠ 3 * i + 2 := by
  have hm := List.mem_range.mpr hi
  rw [← ports z.odd] at hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  apply low_ne_third h
  have hh : u ∈ [18, 19, 40, 41, 176, 177, 202, 203] := by
    split at hu <;> simp only [List.mem_cons, List.not_mem_nil] at * <;> tauto
  simp [capacity, hh]

private theorem low_ne_upper (h : Low z v w)
    (he : Mid z.odd (anchor z.odd z.mask.2 v w) a ∨
      TailEdge z.tails (anchor z.odd z.mask.2 v w) a) : False := by
  rcases he with ⟨u, t, hm, h₁, _⟩ | ht
  · exact low_ne_third h (by simp [capacity, (mid_sites hm).1]) h₁
  have hb := (low_bounds h).1
  have h₁ : anchor z.odd z.mask.2 v w ≠ 20 := h.ne_port (i := 6) (by decide)
  have h₂ : anchor z.odd z.mask.2 v w ≠ 23 := h.ne_port (i := 7) (by decide)
  unfold TailEdge at ht
  split at ht <;> omega

/-- Every internal match can be read from either end. -/
theorem Inside.symm (h : Inside z p a b) : Inside z p b a := by
  unfold Inside at *
  split at h <;> simp only [*, ite_true] at *
  · rcases h with ⟨v, w, he, rfl, rfl⟩ | h
    · exact .inl ⟨w, v, he.symm, rfl, rfl⟩
    · right
      unfold TailEdge at *
      split_ifs at * <;> tauto
  · obtain ⟨v, w, ⟨e, he, ha⟩, rfl, rfl⟩ := h
    exact ⟨w, v, ⟨e, he.symm, ha⟩, rfl, rfl⟩

/-- Each matched pair is distinct and contained in the region for its page. -/
theorem Inside.bounds (h : Inside z p a b) :
    InternalSlot p a ∧ InternalSlot p b ∧ a ≠ b := by
  unfold Inside at h
  unfold InternalSlot
  split_ifs at * with hp
  · rcases h with h | h
    · have := mid_bounds h
      omega
    · unfold TailEdge at h
      split at h <;> omega
  · obtain ⟨v, w, he, rfl, rfl⟩ := h
    have hw := anchor_bounds he.fans.2
    have ht := (fan_ends he.fans.1).2.2.1
    exact ⟨(low_bounds he).1, by omega, (low_bounds he).2⟩

/-- At a fixed slot the internal matching determines both the page and partner. -/
theorem Inside.unique (h : Inside z p a b) (h' : Inside z q a c) : p = q ∧ b = c := by
  cases p <;> cases q <;> simp only [Inside, Bool.false_eq_true, ite_true, ite_false] at h h'
  · obtain ⟨v, w, he, rfl, rfl⟩ := h
    obtain ⟨s, t, hf, hx, rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := anchor_inj he.fans.1 hf.fans.1 hx
    exact ⟨rfl, rfl⟩
  · obtain ⟨v, w, he, rfl, _⟩ := h
    exact (low_ne_upper he h').elim
  · obtain ⟨v, w, he, rfl, _⟩ := h'
    exact (low_ne_upper he h).elim
  · refine ⟨rfl, ?_⟩
    rcases h with hm | ht <;> rcases h' with hm' | ht'
    · exact mid_unique hm hm'
    · have := mid_bounds hm
      unfold TailEdge at ht'
      split at ht' <;> omega
    · have := mid_bounds hm'
      unfold TailEdge at ht
      split at ht <;> omega
    · unfold TailEdge at ht ht'
      split_ifs at ht ht' <;> omega

private theorem low_forward (h : Low z v w)
    (hl : anchor z.odd z.mask.2 v w < anchor z.odd z.mask.2 w v) :
    pos z.odd v < pos z.odd w := by
  have := anchor_bounds h.fans.1
  have := anchor_bounds h.fans.2
  have := (fan_ends h.fans.1).2.2.2
  omega

/-- Two internal matches on one page, each oriented towards increasing slot
numbers, cannot have alternating endpoints. -/
theorem Inside.nested (h : Inside z p a b) (h' : Inside z p c d)
    (hab : a < b) (hcd : c < d) (hl : a < c) (hm : c < b) : d ≤ b := by
  unfold Inside at h h'
  split_ifs at h h'
  · rcases h with h₁ | h₁ <;> rcases h' with h₂ | h₂
    · exact mid_nested h₁ h₂ hab hcd hl hm
    · have := mid_bounds h₁
      unfold TailEdge at h₂
      split at h₂ <;> omega
    · have := mid_bounds h₂
      unfold TailEdge at h₁
      split at h₁ <;> omega
    · unfold TailEdge at h₁ h₂
      split_ifs at h₁ h₂ <;> omega
  · obtain ⟨v, w, he, rfl, rfl⟩ := h
    obtain ⟨s, t, hf, rfl, rfl⟩ := h'
    exact anchor_nested he.fans.1 hf.fans.1 (low_forward he hab) (low_forward hf hcd) hl hm

/-- Internal matches leave every intercell slot unoccupied. -/
theorem Inside.free (h : Inside z p a b) :
    a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 8 ∧ a ≠ 11 ∧ a ≠ 14 ∧ a ≠ 17 ∧ a ≠ 1407 ∧ a ≠ 1410 := by
  cases p
  · obtain ⟨v, w, he, rfl, rfl⟩ := h
    exact ⟨he.ne_port (i := 0) (by decide), he.ne_port (i := 1) (by decide),
      he.ne_port (i := 2) (by decide), he.ne_port (i := 3) (by decide),
      he.ne_port (i := 4) (by decide), he.ne_port (i := 5) (by decide),
      (low_bounds he).1.ne, by have := (low_bounds he).1; omega⟩
  · change Mid z.odd a b ∨ TailEdge z.tails a b at h
    rcases h with h | h
    · have := mid_bounds h
      omega
    · unfold TailEdge at h
      split at h <;> omega

end MetaMathlibExt.Complexity.NPComplete.CubicTile
