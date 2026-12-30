/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Gate
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Sweep
import Mathlib.Data.List.GetD

/-!
# Local labels of a rectangular sheet

On a rectangular sheet of width `w`, acceptance is equivalent to the existence of a permitted
labeling whose adjacent ports agree and whose west and north boundaries are absent. Rows run
downward and columns rightward. Blank gates extend the sheet outside its bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Logic

/-- A port profile for every row and column index. -/
abbrev Labels := ℕ → ℕ → Pins

/-- Read a gate by row and column, using a blank gate outside the sheet. -/
def gate (A : Sheet) (i j : ℕ) := (A.getD i []).getD j blank

/-- Every assigned profile is among the choices of its gate, including the blank extension. -/
def Permitted (A : Sheet) (p : Labels) := ∀ i j, p i j ∈ choices (gate A i j)

/-- West and north boundary ports are absent, and facing ports coincide across every seam. -/
structure Matches (p : Labels) : Prop where
  west : ∀ i, (p i 0).w = none
  north : ∀ j, (p 0 j).n = none
  horiz : ∀ i j, (p i j).e = (p i (j+1)).w
  vert : ∀ i j, (p i j).s = (p (i+1) j).n

/-- Choose the default port profile at every gate of the extended sheet. -/
def Flat (A : Sheet) : Labels := fun i j => ports (gate A i j)

/-- The default profiles have absent west and north boundaries and matching activity on each
seam, regardless of the carried values. -/
structure Aligned (A : Sheet) : Prop where
  west : ∀ i, (Flat A i 0).w = none
  north : ∀ j, (Flat A 0 j).n = none
  horiz : ∀ i j, (Flat A i j).e.isSome = (Flat A i (j+1)).w.isSome
  vert : ∀ i j, (Flat A i j).s.isSome = (Flat A (i+1) j).n.isSome

private structure RowLabels (r : Row) (w : Port) (u v : Stripe) (p : ℕ → Pins) : Prop where
  west : (p 0).w = w
  cell : ∀ j, p j ∈ choices (r.getD j blank)
  north : ∀ j, (p j).n = u.getD j none
  south : ∀ j, (p j).s = v.getD j none
  horiz : ∀ j, (p j).e = (p (j + 1)).w

variable {A : Sheet} {p : Labels} {w : ℕ}

/-- The only profile of a blank gate has all four ports absent. -/
@[simp] theorem blank_choices : choices blank = [silent] := by rfl

/-- In a rectangular sheet of width `w`, a row index at least the height or a column index at
least `w` selects a blank gate. -/
theorem blank_at (h : Rect w A) {i j : ℕ} (hout : A.length ≤ i ∨ w ≤ j) : gate A i j = blank := by
  unfold gate
  rcases le_or_gt A.length i with hi | hi
  · rw [List.getD_eq_default _ _ hi]; rfl
  · have hj := hout.resolve_left (not_le.mpr hi)
    rw [List.getD_eq_getElem _ _ hi,
      List.getD_eq_default _ _ ((h _ (List.getElem_mem hi)).le.trans hj)]

/-- For a permitted labeling of a rectangular sheet of width `w`, an index beyond the height or
width has all ports absent. -/
theorem outside (h : Rect w A) (hp : Permitted A p) {i j : ℕ}
    (hout : A.length ≤ i ∨ w ≤ j) : p i j = silent := by
  have ht := hp i j
  rwa [blank_at h hout, blank_choices, List.mem_singleton] at ht

/-- The default profiles form a permitted labeling of any sheet. -/
theorem flat_perm (A : Sheet) : Permitted A (Flat A) := fun _ _ => ports_mem _

private theorem row_iff (r : Row) (x : Port) (a b : Stripe) :
    (none, b) ∈ row r x a ↔ a.length = r.length ∧ b.length = r.length ∧
      ∃ q, RowLabels r x a b q := by
  induction r generalizing x a b with
  | nil =>
    constructor
    · intro h
      cases a with
      | cons => simp [row] at h
      | nil =>
        simp only [row, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, fun _ => silent, rfl, fun _ => List.mem_cons_self,
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨ha, hb, q, hq⟩
      have ha' : a = [] := List.length_eq_zero_iff.mp ha
      have hb' : b = [] := List.length_eq_zero_iff.mp hb
      have h₀ : q 0 = silent := List.mem_singleton.mp (hq.cell 0)
      subst a b
      rw [← hq.west, h₀]
      exact List.mem_cons_self
  | cons t r ih =>
    constructor
    · intro h
      cases a with
      | nil => simp [row] at h
      | cons y a =>
        rw [row] at h
        obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp h
        split at hv
        · rename_i he
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨⟨z, b'⟩, hb, heq⟩ := List.mem_map.mp hv
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨ha, hv', q, hq⟩ := (ih c.e a b').mp hb
          refine ⟨congrArg Nat.succ ha, congrArg Nat.succ hv',
            fun j => Nat.casesOn j c q, he.1, ?_, ?_, ?_, ?_⟩
          · rintro (_ | j)
            · exact hc
            · exact hq.cell j
          · rintro (_ | j)
            · exact he.2
            · exact hq.north j
          · rintro (_ | j)
            · rfl
            · exact hq.south j
          · rintro (_ | j)
            · exact hq.west.symm
            · exact hq.horiz j
        · contradiction
    · rintro ⟨ha, hb, q, hq⟩
      cases a with
      | nil => contradiction
      | cons y a =>
        cases b with
        | nil => contradiction
        | cons z b =>
          have ht : RowLabels r (q 0).e a b (fun j => q (j+1)) :=
            ⟨(hq.horiz 0).symm, fun j => hq.cell (j+1), fun j => hq.north (j+1),
              fun j => hq.south (j+1), fun j => hq.horiz (j+1)⟩
          have hw := (ih _ a b).mpr ⟨Nat.succ.inj ha, Nat.succ.inj hb, _, ht⟩
          rw [row]
          refine List.mem_flatMap.mpr ⟨q 0, hq.cell 0, ?_⟩
          have hn : (q 0).n = y := hq.north 0
          have hs : (q 0).s = z := hq.south 0
          rw [ite_eq_left (by simp [hq.west, hn])]
          exact List.mem_map.mpr ⟨(none, b), hw, by rw [hs]⟩

private theorem closed_iff (r : Row) (a b : Stripe) : b ∈ closed r a ↔
    a.length = r.length ∧ b.length = r.length ∧ ∃ q, RowLabels r none a b q := by
  rw [← row_iff, closed, List.mem_flatMap]
  constructor
  · rintro ⟨⟨_ | z, y⟩, h, h'⟩
    · have he : b = y := List.mem_singleton.mp h'
      exact he.symm ▸ h
    · contradiction
  · intro h
    exact ⟨(none, b), h, List.mem_cons_self⟩

private theorem path_iff (h : Rect w A) (u : Stripe) (hu : u.length = w) :
    blanks w ∈ sweep A u ↔ ∃ q : Labels, Permitted A q ∧
      (∀ i, (q i 0).w = none) ∧ (∀ j, (q 0 j).n = u.getD j none) ∧
      (∀ i j, (q i j).e = (q i (j+1)).w) ∧ ∀ i j, (q i j).s = (q (i+1) j).n := by
  induction A generalizing u with
  | nil =>
    rw [sweep, List.mem_singleton]
    constructor
    · intro he
      subst u
      refine ⟨fun _ _ => silent, fun _ _ => List.mem_cons_self, fun _ => rfl,
        fun j => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      exact (List.getElem?_getD_replicate_default_eq (none : Port) w j).symm
    · rintro ⟨q, hp, _, hn, _⟩
      apply List.ext_getElem (by simp [blanks, hu])
      intro j hj hj'
      have hq := hn j
      rw [outside h hp (i := 0) (j := j) (.inl le_rfl), List.getD_eq_getElem _ _ hj'] at hq
      exact (List.getElem_replicate ..).trans hq
  | cons r A ih =>
    have hw := h r List.mem_cons_self
    have hA : Rect w A := fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [sweep, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hs⟩
      obtain ⟨_, hlen, f, hf⟩ := (closed_iff r u v).mp hv
      obtain ⟨q, hp, hl, ht, hr, hd⟩ := (ih hA v (hlen.trans hw)).mp hs
      refine ⟨fun i => Nat.casesOn i f q, ?_, ?_, hf.north, ?_, ?_⟩
      · rintro (_ | i) j
        · exact hf.cell j
        · exact hp i j
      · rintro (_ | i)
        · exact hf.west
        · exact hl i
      · rintro (_ | i) j
        · exact hf.horiz j
        · exact hr i j
      · rintro (_ | i) j
        · exact (hf.south j).trans (ht j).symm
        · exact hd i j
    · rintro ⟨q, hp, hl, ht, hr, hd⟩
      let v := (List.range w).map fun j => (q 0 j).s
      have hv : v.length = w := by simp [v]
      have he (j) : (q 0 j).s = v.getD j none := by
        rcases lt_or_ge j w with hj | hj
        · rw [List.getD_eq_getElem _ _ (by omega : j < v.length)]
          simp only [v, List.getElem_map, List.getElem_range]
        · rw [outside h hp (i := 0) (j := j) (.inr hj), List.getD_eq_default _ _ (by omega)]
          rfl
      refine ⟨v, (closed_iff r u v).mpr ⟨hu.trans hw.symm, hv.trans hw.symm, q 0,
        hl 0, fun j => hp 0 j, ht, he, hr 0⟩, (ih hA v hv).mpr ?_⟩
      exact ⟨fun i => q (i+1), fun i j => hp (i+1) j, fun i => hl (i+1),
        fun j => (hd 0 j).symm.trans (he j), fun i => hr (i+1), fun i => hd (i+1)⟩

/-- A rectangular sheet of width `w` accepts at that width exactly when there exists a permitted
labeling matching across seams and at the boundaries. -/
theorem matches_iff (h : Rect w A) : Accepts w A ↔ ∃ p : Labels, Permitted A p ∧ Matches p := by
  rw [Accepts, path_iff h _ (by simp [blanks])]
  have hz (j : ℕ) : (blanks w).getD j none = none :=
    List.getElem?_getD_replicate_default_eq (none : Port) w j
  simp only [hz]
  exact ⟨fun ⟨p, hp, hl, hn, hr, hd⟩ => ⟨p, hp, hl, hn, hr, hd⟩,
    fun ⟨p, hp, hm⟩ => ⟨p, hp, hm.west, hm.north, hm.horiz, hm.vert⟩⟩

/-- If a labeling is permitted and its ports match, the sheet's default profiles agree on seam
activity and satisfy the boundary conditions. -/
theorem aligned (hp : Permitted A p) (hm : Matches p) : Aligned A := by
  have hf (i j) : Same (p i j) (Flat A i j) := same (hp i j)
  constructor
  · intro i
    have he := (hf i 0).1
    rw [hm.west] at he
    by_contra hn
    exact Bool.false_ne_true (he.trans (Option.isSome_iff_ne_none.mpr hn))
  · intro j
    have he := (hf 0 j).2.2.2
    rw [hm.north] at he
    by_contra hn
    exact Bool.false_ne_true (he.trans (Option.isSome_iff_ne_none.mpr hn))
  · intro i j
    rw [← (hf i j).2.2.1, ← (hf i (j+1)).1, hm.horiz]
  · intro i j
    rw [← (hf i j).2.1, ← (hf (i+1) j).2.2.2, hm.vert]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
