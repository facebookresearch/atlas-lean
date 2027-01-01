/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelFork

/-!
# Singletons and multiple pieces at a fork

The exterior cells of a part cost one piece each. A part meeting two exterior cells crosses
either the two rows or two of the columns. Each such crossing excludes crossings of the same
cut by any other part.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Fork

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x : X} {f : X → Tag} {A B C : Finset X} {P : Finset (Finset X)} {i j : Tag}

def lone (f : X → Tag) (x : X) (P : Finset (Finset X)) : Region := fun i =>
  decide (∃ z, z ≠ x ∧ f z = i ∧ {z} ∈ P)

def total (h : Region) := val (h 6) + val (h 7) + val (h 8) + val (h 9)

def coreTags : Finset Tag := {6, 7, 8, 9}

theorem total_eq (h : Region) : total h = (coreTags.filter fun i => h i = true).card := by
  rw [Finset.card_filter, coreTags, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [total, val, add_assoc]

theorem count_eq (h : Region) : count h =
    (({0, 1, 2, 3, 4, 5} : Finset Tag).filter fun i => h i = true).card := by
  rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [count, val, add_assoc]

theorem total_le (x : X) (f : X → Tag) (P : Finset (Finset X)) :
    total (lone f x P) ≤ (P.filter fun A => count (sees f A) = 0).card := by
  rw [total_eq]
  let J := coreTags.filter fun i => lone f x P i = true
  have hex : ∀ i ∈ J, ∃ z, z ≠ x ∧ f z = i ∧ {z} ∈ P := fun _ hi =>
    of_decide_eq_true (Finset.mem_filter.mp hi).2
  let : Inhabited X := ⟨x⟩
  choose! z _ hz hp using hex
  have hsub : J.image (fun i => ({z i} : Finset X)) ⊆ P.filter (fun A => count (sees f A) = 0) := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_filter.mpr ⟨hp i hi, ?_⟩
    have hcore : i ∈ coreTags := (Finset.mem_filter.mp hi).1
    have hz' := hz i hi
    simp only [coreTags, Finset.mem_insert, Finset.mem_singleton] at hcore
    rcases hcore with rfl | rfl | rfl | rfl <;> simp [count, sees, hz', val]
  have hinj : Set.InjOn (fun i => ({z i} : Finset X)) (J : Set Tag) := by
    intro i hi j hj he
    exact (hz i hi).symm.trans ((congrArg f (Finset.singleton_inj.mp he)).trans (hz j hj))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj] at hle
  exact hle

theorem val_mono {a b : Bool} (h : a = true → b = true) : val a ≤ val b := by
  cases a <;> cases b <;> simp_all [val]

theorem row_join (k : Fin 4) : Join ⟨k.val + 6, by omega⟩ (row k.castSucc) (row k.succ) := by
  fin_cases k <;> simp only [Join] <;> decide

theorem col_join₆ : Join 6 (col 2) (col 3) := by unfold Join; decide
theorem col_join₇ : Join 7 (col 3) (col 4) := by unfold Join; decide
theorem col_join₈ : Join 8 (col 0) (col 1) := by unfold Join; decide
theorem col_join₉ : Join 9 (col 5) (col 6) := by unfold Join; decide

theorem Frame.forced (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P)
    (hi : inside i = true) (hn : sees f B i = false)
    (ht : (∃ l m, Join i (row l) (row m) ∧ Through (sees f B) (row l) (row m)) ∨
      ∃ l m, Join i (col l) (col m) ∧ Through (sees f B) (col l) (col m)) :
    lone f x P i = true := decide_eq_true (h.singleton hp hb hi hn ht)

theorem Frame.anchor_savings (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P)
    (hb : B ∈ P) (ha : anchor (sees f B) = true) : savings (sees f B) ≤ total (lone f x P) := by
  let q := sees f B
  have h₀ : q 0 = true := by simp only [anchor, Bool.and_eq_true] at ha; exact ha.1.1
  have h₆ : ∀ i, q i = true → row 1 i = false → Through q (row 0) (row 1) :=
    fun i hi hj => ⟨⟨0, h₀, rfl⟩, i, hi, hj⟩
  have h₇ : ∀ i, q i = true → row 2 i = false → Through q (row 1) (row 2) :=
    fun i hi hj => ⟨⟨0, h₀, rfl⟩, i, hi, hj⟩
  have h₈ : ∀ i, q i = true → col 1 i = false → Through q (col 0) (col 1) :=
    fun i hi hj => ⟨⟨0, h₀, rfl⟩, i, hi, hj⟩
  have h₉ : ∀ i, q i = true → row 4 i = false → Through q (row 3) (row 4) :=
    fun i hi hj => ⟨⟨0, h₀, rfl⟩, i, hi, hj⟩
  unfold savings total
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (val_mono ?_) (val_mono ?_))
    (val_mono ?_)) (val_mono ?_)
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    rintro ⟨hno, he⟩
    refine h.forced hp hb (i := 6) rfl hno ?_
    rcases he with ((((he | he) | he) | he) | he) | he
    · exact Or.inl ⟨0, 1, row_join 0, h₆ 7 he rfl⟩
    · exact Or.inl ⟨0, 1, row_join 0, h₆ 8 he rfl⟩
    · exact Or.inl ⟨0, 1, row_join 0, h₆ 9 he rfl⟩
    · exact Or.inl ⟨0, 1, row_join 0, h₆ 4 he rfl⟩
    · exact Or.inl ⟨0, 1, row_join 0, h₆ 5 he rfl⟩
    · exact Or.inr ⟨2, 3, col_join₆, ⟨1, he, rfl⟩, 0, h₀, rfl⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    rintro ⟨hno, he⟩
    refine h.forced hp hb (i := 7) rfl hno ?_
    rcases he with ((((he | he) | he) | he) | he) | he
    · exact Or.inl ⟨1, 2, row_join 1, h₇ 8 he rfl⟩
    · exact Or.inl ⟨1, 2, row_join 1, h₇ 9 he rfl⟩
    · exact Or.inl ⟨1, 2, row_join 1, h₇ 4 he rfl⟩
    · exact Or.inl ⟨1, 2, row_join 1, h₇ 5 he rfl⟩
    · exact Or.inr ⟨3, 4, col_join₇, ⟨1, he, rfl⟩, 0, h₀, rfl⟩
    · exact Or.inr ⟨3, 4, col_join₇, ⟨6, he, rfl⟩, 0, h₀, rfl⟩
  · intro hno
    have hno' : sees f B 8 = false := by simpa using hno
    refine h.forced hp hb (i := 8) rfl hno' (.inr ⟨0, 1, col_join₈, ?_⟩)
    simp only [anchor, hno', Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at ha
    rcases ha.2 with (((((he | he) | he) | he) | he) | he) | he
    · exact h₈ 1 he rfl
    · exact h₈ 2 he rfl
    · exact h₈ 4 he rfl
    · exact h₈ 5 he rfl
    · exact h₈ 6 he rfl
    · exact h₈ 7 he rfl
    · exact h₈ 9 he rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    rintro ⟨hno, (he | he) | he⟩
    · exact h.forced hp hb rfl hno (.inl ⟨3, 4, row_join 3, h₉ 4 he rfl⟩)
    · exact h.forced hp hb rfl hno (.inl ⟨3, 4, row_join 3, h₉ 5 he rfl⟩)
    · exact h.forced hp hb rfl hno (.inr ⟨5, 6, col_join₉, ⟨2, he, rfl⟩, 0, h₀, rfl⟩)

def rows (h : Region) : Prop :=
  (h 0 = true ∨ h 1 = true ∨ h 2 = true) ∧ (h 3 = true ∨ h 4 = true ∨ h 5 = true)

def endCols (h : Region) : Prop :=
  (h 1 = true ∨ h 4 = true) ∧ (h 2 = true ∨ h 5 = true)

def rootCols (h : Region) : Prop :=
  (h 0 = true ∨ h 3 = true) ∧ (h 1 = true ∨ h 4 = true ∨ h 2 = true ∨ h 5 = true)

def doubled (h : Region) : Prop := (h 0 = true ∧ h 3 = true) ∨
  (h 1 = true ∧ h 4 = true) ∨ (h 2 = true ∧ h 5 = true)

theorem classify (q : Region) (hp : 1 < count q) (hr : ¬ rootCols q) :
    (rows q ∧ endCols q) ∨ (rows q ∧ count q = 2 ∧ doubled q) ∨ (endCols q ∧ count q = 2) := by
  have key : ∀ a b c d e f : Bool,
      1 < val a + val b + val c + val d + val e + val f →
      ¬ ((a = true ∨ d = true) ∧ (b = true ∨ e = true ∨ c = true ∨ f = true)) →
      let u := (a = true ∨ b = true ∨ c = true) ∧ (d = true ∨ e = true ∨ f = true)
      let v := (b = true ∨ e = true) ∧ (c = true ∨ f = true)
      let w := (a = true ∧ d = true) ∨ (b = true ∧ e = true) ∨ (c = true ∧ f = true)
      let n := val a + val b + val c + val d + val e + val f
      (u ∧ v) ∨ (u ∧ n = 2 ∧ w) ∨ (v ∧ n = 2) := by
    intro a b c d e f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  exact key (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) hp hr

theorem rows_all {q : Region} (hc : rows q) (k : Fin 5) : Cross q (row k) := by
  obtain ⟨h₁, h₂⟩ := hc
  constructor
  · rcases h₁ with h | h | h
    · exact ⟨0, h, rfl⟩
    · exact ⟨1, h, rfl⟩
    · exact ⟨2, h, rfl⟩
  · rcases h₂ with h | h | h
    · exact ⟨3, h, rfl⟩
    · exact ⟨4, h, rfl⟩
    · exact ⟨5, h, rfl⟩

theorem endCols_all {q : Region} (hc : endCols q) :
    Cross q (col 4) ∧ Cross q (col 6) := by
  have h : ∃ i, q i = true ∧ col 4 i = true ∧ col 6 i = false := by
    rcases hc.1 with h | h
    · exact ⟨1, h, rfl, rfl⟩
    · exact ⟨4, h, rfl, rfl⟩
  have h' : ∃ i, q i = true ∧ col 6 i = true ∧ col 4 i = false := by
    rcases hc.2 with h | h
    · exact ⟨2, h, rfl, rfl⟩
    · exact ⟨5, h, rfl, rfl⟩
  obtain ⟨i, hi, hi₁, hi₂⟩ := h
  obtain ⟨j, hj, hj₁, hj₂⟩ := h'
  exact ⟨⟨⟨i, hi, hi₁⟩, j, hj, hj₂⟩, ⟨⟨j, hj, hj₁⟩, i, hi, hi₂⟩⟩

theorem rootCols_cross {q : Region} (hc : rootCols q) : Cross q (col 0) := by
  constructor
  · rcases hc.1 with h | h
    · exact ⟨0, h, rfl⟩
    · exact ⟨3, h, rfl⟩
  · rcases hc.2 with h | h | h | h
    · exact ⟨1, h, rfl⟩
    · exact ⟨4, h, rfl⟩
    · exact ⟨2, h, rfl⟩
    · exact ⟨5, h, rfl⟩

theorem anchor_cases {q : Region} (ha : anchor q = true) : Cross q (col 0) ∧
    ((Cross q (col 4) ∨ Cross q (col 6)) ∨
      (Cross q (row 0) ∧ count q = 1 ∧ 2 ≤ savings q)) := by
  simp only [anchor, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
  obtain ⟨⟨h₀, h₃⟩, h⟩ := ha
  constructor
  · refine ⟨⟨0, h₀, rfl⟩, ?_⟩
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    all_goals exact ⟨_, h, rfl⟩
  · by_cases h₁ : ∃ i, q i = true ∧ col 4 i = true
    · exact .inl (.inl ⟨h₁, 0, h₀, rfl⟩)
    by_cases h₂ : ∃ i, q i = true ∧ col 6 i = true
    · exact .inl (.inr ⟨h₂, 0, h₀, rfl⟩)
    have h1 : q 1 = false := Bool.eq_false_iff.mpr (fun e => h₁ ⟨1, e, rfl⟩)
    have h2 : q 2 = false := Bool.eq_false_iff.mpr (fun e => h₂ ⟨2, e, rfl⟩)
    have h4 : q 4 = false := Bool.eq_false_iff.mpr (fun e => h₁ ⟨4, e, rfl⟩)
    have h5 : q 5 = false := Bool.eq_false_iff.mpr (fun e => h₂ ⟨5, e, rfl⟩)
    have h6 : q 6 = false := Bool.eq_false_iff.mpr (fun e => h₁ ⟨6, e, rfl⟩)
    have h7 : q 7 = false := Bool.eq_false_iff.mpr (fun e => h₁ ⟨7, e, rfl⟩)
    have h9 : q 9 = false := Bool.eq_false_iff.mpr (fun e => h₂ ⟨9, e, rfl⟩)
    have h8 : q 8 = true := by simpa [h1, h2, h4, h5, h6, h7, h9] using h
    refine .inr ⟨⟨⟨0, h₀, rfl⟩, 8, h8, rfl⟩, ?_⟩
    simp [count, val, savings, h₀, h₃, h1, h2, h4, h5, h6, h7, h8, h9]

theorem anchor_rows {q : Region} (ha : anchor q = true) (hn : ¬ Cross q (row 0)) :
    count q ≤ 2 ∨ (count q = 3 ∧ savings q = 4) := by
  simp only [anchor, Bool.and_eq_true, Bool.not_eq_true'] at ha
  obtain ⟨h₀, h₃⟩ := ha.1
  have hy : ∀ i, row 0 i = false → q i = false := fun i hi =>
    Bool.eq_false_iff.mpr (fun h => hn ⟨⟨0, h₀, rfl⟩, i, h, hi⟩)
  simp only [count, savings, h₀, h₃, hy 4 rfl, hy 5 rfl, hy 6 rfl, hy 7 rfl, hy 8 rfl, hy 9 rfl]
  cases q 1 <;> cases q 2 <;> decide

end WantedExt.Biology.TBRKernelWanted.Kernel.Fork
