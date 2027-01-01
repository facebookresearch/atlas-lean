/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAM
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Nat.Log

/-!
# Routing a fixed PRAM instruction

Sorting an array of requests gives a permutation from positions to processors. Only a
left-neighbor test is needed to recognize the least index in each group of equal tags.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM

variable {α : Type*} {p : ℕ}

/-- Execute a list of priority steps from left to right on shared memory. -/
def run (stages : List (PramProg α p)) (init : ℕ → α) : ℕ → α :=
  stages.foldl stepCRCW init

/-- No write in the step targets any cell read in the same step, even by the writer. -/
def SeparateBanks (s : PramProg α p) : Prop :=
  ∀ i j, s.writeAddr i ≠ some (s.readAddr j)

/-- A read request ordered lexicographically by address and then processor. -/
def readKey (s : PramProg α p) (i : Fin p) : ℕ ×ₗ Fin p :=
  toLex (s.readAddr i, i)

/-- A write request ordered by tag and then processor. Tag zero means no write and
tag `a + 1` requests address `a`. -/
def writeKey (s : PramProg α p) (i : Fin p) : ℕ ×ₗ Fin p :=
  toLex (((s.writeAddr i).map Nat.succ).getD 0, i)

namespace Routing

/-- Cyclic subtraction of a distance below the width. For larger distances use the
identity, since every position will ignore the result. -/
def back (p d : ℕ) : Equiv.Perm (Fin p) :=
  if h : d < p then
    haveI : NeZero p := ⟨by omega⟩
    Equiv.subRight (⟨d, h⟩ : Fin p)
  else Equiv.refl _

/-- For an in-bounds predecessor the cyclic read does not wrap, by `Fin.sub_val_of_le`. -/
theorem back_val {d : ℕ} {i : Fin p} (h : d ≤ i.val) : (back p d i).val = i.val - d := by
  have hd := h.trans_lt i.isLt
  have : NeZero p := ⟨by omega⟩
  rw [back, dite_eq_left hd]
  exact Fin.sub_val_of_le (a := i) (b := ⟨d, hd⟩) h

/-- Mark position zero and positions whose tag differs from the preceding tag. -/
def first (x : Fin p → ℕ) (i : Fin p) : Bool :=
  decide (i.val = 0 ∨ x (back p 1 i) ≠ x i)

/-- For monotone tags a mark means the first occurrence. Use
`Monotone.eq_of_ge_of_le` to include the left neighbor in a run. -/
theorem first_le {x : Fin p → ℕ} (hx : Monotone x) {i j : Fin p}
    (hi : first x i) (h : x i = x j) : i ≤ j := by
  by_contra! hj
  have hv := back_val (i := i) (d := 1) (by omega)
  have he := hx.eq_of_ge_of_le h.symm (i := back p 1 i) (by omega) (by omega)
  rcases of_decide_eq_true hi with h0 | hn
  · omega
  · exact hn (he.trans h.symm)

/-- Each position has a marked representative no farther right, obtained by
`Finset.min'` on the fiber of its tag. -/
theorem representative (x : Fin p → ℕ) (i : Fin p) :
    ∃ b, first x b ∧ b ≤ i ∧ x b = x i := by
  let f := Finset.univ.filter fun j => x j = x i
  have hi : i ∈ f := by simp [f]
  let b := f.min' ⟨i, hi⟩
  have hb : x b = x i := (Finset.mem_filter.mp (f.min'_mem ⟨i, hi⟩)).2
  refine ⟨b, ?_, f.min'_le i hi, hb⟩
  apply decide_eq_true
  by_cases h : b.val = 0
  · exact Or.inl h
  right
  intro he
  have hl : b ≤ back p 1 b :=
    f.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hb⟩)
  have hv := back_val (i := b) (d := 1) (by omega)
  omega

/-- Tags in sorted order, dropping the processor component of each key. -/
def tags (key : Fin p → ℕ ×ₗ Fin p) (σ : Equiv.Perm (Fin p)) (i : Fin p) : ℕ :=
  (ofLex (key (σ i))).1

/-- The first projection of a lexicographically sorted array is monotone by
`Prod.Lex.monotone_fst`. -/
theorem tags_mono {key : Fin p → ℕ ×ₗ Fin p} {σ : Equiv.Perm (Fin p)}
    (h : Monotone (key ∘ σ)) : Monotone (tags key σ) :=
  fun _ _ hij => Prod.Lex.monotone_fst _ _ (h hij)

/-- At an enabled address, the mark at a processor's sorted write position selects
exactly the priority writer, using `Prod.Lex.toLex_le_toLex` for the tie break. -/
theorem first_writer {s : PramProg α p} {τ : Equiv.Perm (Fin p)}
    (ht : Monotone (writeKey s ∘ τ)) {a : ℕ} (ha : (writers s a).Nonempty) (i : Fin p) :
    (first (tags (writeKey s) τ) (τ.symm i) ∧ s.writeAddr i = some a) ↔
      i = (writers s a).min' ha := by
  let x := tags (writeKey s) τ
  have tag (j : Fin p) : x j = a + 1 ↔ s.writeAddr (τ j) = some a := by
    cases h : s.writeAddr (τ j) <;> simp [x, tags, writeKey, h]
  have win (b : Fin p) (hb : first x b) (he : x b = a + 1) :
      τ b = (writers s a).min' ha := by
    apply le_antisymm
    · apply Finset.le_min'
      intro j hj
      have hw := (Finset.mem_filter.mp hj).2
      have hj' : x (τ.symm j) = a + 1 := (tag _).mpr (by simpa using hw)
      have hl := first_le (tags_mono ht) hb (he.trans hj'.symm)
      have hk := Prod.Lex.toLex_le_toLex.mp (ht hl)
      change x b < x (τ.symm j) ∨ x b = x (τ.symm j) ∧ τ b ≤ τ (τ.symm j) at hk
      simpa [he, hj'] using hk
    · exact (writers s a).min'_le (τ b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tag b).mp he⟩)
  constructor
  · rintro ⟨hb, hw⟩
    simpa using win _ hb ((tag _).mpr (by simpa using hw))
  · rintro rfl
    have hw := (Finset.mem_filter.mp (Finset.min'_mem _ ha)).2
    refine ⟨?_, hw⟩
    obtain ⟨b, hb, _, he⟩ := representative x (τ.symm ((writers s a).min' ha))
    have hh := win b hb (he.trans ((tag _).mpr (by simpa using hw)))
    rw [← hh, Equiv.symm_apply_apply]
    exact hb

end Routing

end Cslib.Parallel.PRAM
