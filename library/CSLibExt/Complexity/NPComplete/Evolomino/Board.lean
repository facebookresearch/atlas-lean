/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EvolominoDefs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Encoding satisfiability by growing blocks of squares

A row of pre-drawn squares (the *spine*) meets a vertical arrow at its left endpoint.
Under the spine, each variable has a fork: two roots on the next row and a square between
and below them. This square must join the spine through at least one of two slots, one
below each root. An empty slot is a literal available to satisfy a clause. At most one
polarity of any variable is available.

The arrow visits one such spine per clause, six rows apart, followed by two more spines
(so the arrow works even for an empty formula). Each spine spans the full width of its
block. The only cell of that block in column zero is its anchor on the arrow. Thus every
translation of the first block into a later block aligns the spines exactly. A slot that
is empty later must have been empty at the first spine.

A horizontal arrow under each clause ends in a fixed vertical triple. The preceding block
must be a domino. The only way to place it is to reach up towards an available slot for a
literal in the clause. Conversely, given a truth assignment, fill exactly the false slots,
use one true slot per clause for its domino, and extend the spine blocks by one padding
square at each stage. The resulting blocks are separated and evolve as required.

This construction is derived here; it does not use variable fan-out or crossing wires.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Evolomino.Layout

open BkVPGRecognition (GridAdj IsGridPath)

-- Coordinates are (row, column), both starting at zero.
abbrev Cell := ℕ × ℕ

/-- A formula on `n` variables with `m` clauses. For `i < m` and `j < n`, `has i j b`
means that clause `i` contains the literal asserting that variable `j` has value `b`.
Values outside these ranges play no role. -/
structure Formula where
  n : ℕ
  m : ℕ
  has : ℕ → ℕ → Bool → Prop

variable (f : Formula)

/-- Some assignment satisfies at least one literal in each clause. -/
def sat : Prop := ∃ a : ℕ → Bool, ∀ i < f.m, ∃ j < f.n, f.has i j (a j)

/-! ### Drawing the board -/

private def slot (j : ℕ) (b : Bool) := if b then 4 * j + 2 else 4 * j + 4

def fork (x : ℕ) := ∃ j < f.n, x = 4 * j + 2 ∨ x = 4 * j + 4
def middle (x : ℕ) := ∃ j < f.n, x = 4 * j + 3
def gate (i x : ℕ) := ∃ j < f.n,
  (x = 4 * j + 2 ∧ f.has i j true) ∨ (x = 4 * j + 4 ∧ f.has i j false)

def pad (i x : ℕ) := 4 * f.n + 5 ≤ x ∧ x < 4 * f.n + 5 + i
abbrev w := 4 * f.n + f.m + 8
abbrev rows := 6 * (f.m + 2)
abbrev anchor (i : ℕ) : Cell := (6 * i, 0)
abbrev stop (i : ℕ) : Cell := (6 * i + 4, w f + 2)

def base (i : ℕ) (p : Cell) : Prop :=
  (p.1 = 6 * i ∧ p.2 ≤ w f) ∨ (p.1 = 6 * i + 1 ∧ fork f p.2) ∨
    (p.1 = 6 * i + 2 ∧ middle f p.2)

def tip (i : ℕ) (p : Cell) : Prop :=
  6 * i + 3 ≤ p.1 ∧ p.1 ≤ 6 * i + 5 ∧ p.2 = w f + 2

def clue (p : Cell) : Prop := (∃ i < f.m + 2, base f i p) ∨ ∃ i < f.m, tip f i p

def vertical (p : Cell) : Prop := p.1 ≤ 6 * (f.m + 1) ∧ p.2 = 0
def horizontal (i : ℕ) (p : Cell) : Prop := p.1 = 6 * i + 4 ∧ 2 ≤ p.2 ∧ p.2 ≤ w f + 2

def free (p : Cell) : Prop :=
  vertical f p ∨ (∃ i < f.m, horizontal f i p) ∨
  (∃ i < f.m + 2, (p.1 = 6 * i + 1 ∧ pad f (f.m + 1) p.2) ∨
    (p.1 = 6 * i + 2 ∧ fork f p.2)) ∨
  (∃ i < f.m, p.1 = 6 * i + 3 ∧ gate f i p.2)

open Classical in
noncomputable def ink (p : Cell) := if clue f p then 2 else if free f p then 0 else 1

def spineArrow := (List.range (6 * (f.m + 1) + 1)).map fun y => (y, 0)
def crossArrow (i : ℕ) := (List.range (w f + 1)).map fun j => (6 * i + 4, j + 2)

/-- The Evolomino board of a formula: six rows per clause, then two more groups of six
rows, with columns `0` through `4n + m + 10`. The vertical arrow in column zero joins the
spines; the horizontal arrow of each clause ends two columns beyond the spine. The cells
specified by `clue` are pre-drawn, the other `free` cells white and the rest shaded. -/
noncomputable def board : EvolominoInstance :=
  ((List.range (rows f)).map (fun y => (List.range (w f + 3)).map fun x => ink f (y, x)),
    spineArrow f :: (List.range f.m).map (crossArrow f))

variable {f} {p q : Cell} {i j x : ℕ}

private theorem fork_bound (h : fork f x) : 2 ≤ x ∧ x ≤ 4 * f.n := by
  obtain ⟨j, hj, hx⟩ := h
  omega

private theorem middle_bound (h : middle f x) : 2 ≤ x ∧ x ≤ 4 * f.n := by
  obtain ⟨j, hj, hx⟩ := h
  omega

private theorem gate_fork (h : gate f i x) : fork f x := by
  obtain ⟨j, hj, hx⟩ := h
  exact ⟨j, hj, hx.imp And.left And.left⟩

private theorem base_bound (h : base f i p) : 6 * i ≤ p.1 ∧ p.1 ≤ 6 * i + 2 ∧ p.2 ≤ w f := by
  rcases h with h | ⟨h, hx⟩ | ⟨h, hx⟩
  · omega
  · have := fork_bound hx; unfold w; omega
  · have := middle_bound hx; unfold w; omega

private theorem board_bounds (h : clue f p ∨ free f p) : p.1 < rows f ∧ p.2 < w f + 3 := by
  unfold rows w
  rcases h with (⟨i, hi, h⟩ | ⟨i, hi, h⟩) | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h, hg⟩
  · have := base_bound h; unfold w at this; omega
  · unfold tip w at h; omega
  · unfold vertical at h; omega
  · unfold horizontal w at h; omega
  · rcases h with ⟨h, ht⟩ | ⟨h, ht⟩
    · unfold pad at ht; omega
    · have := fork_bound ht; omega
  · have := fork_bound (gate_fork hg); omega

private theorem kind_eq (f : Formula) (p : Cell) : kind (board f) p = ink f p := by
  unfold kind board
  by_cases h : p.1 < rows f ∧ p.2 < w f + 3
  · simp [List.getD_eq_getElem?_getD, List.getElem?_range h.1, List.getElem?_range h.2]
  · have hn : ¬ (clue f p ∨ free f p) := fun e => h (board_bounds e)
    by_cases hr : p.1 < rows f
    · have hc := not_lt.mp (mt (And.intro hr) h)
      simp [List.getD_eq_getElem?_getD, hr, hc, ink, (not_or.mp hn).1, (not_or.mp hn).2]
    · simp [List.getD_eq_getElem?_getD, hr, ink, (not_or.mp hn).1, (not_or.mp hn).2]

private theorem white_iff : kind (board f) p ≠ 1 ↔ clue f p ∨ free f p := by
  rw [kind_eq, ink]
  split_ifs <;> simp_all

private theorem fixed_iff : kind (board f) p = 2 ↔ clue f p := by
  rw [kind_eq, ink]
  split_ifs <;> simp_all

private theorem mem_spine : p ∈ spineArrow f ↔ vertical f p := by
  obtain ⟨y, x⟩ := p
  simp [spineArrow, vertical, eq_comm (a := 0)]

private theorem mem_cross : p ∈ crossArrow f i ↔ horizontal f i p := by
  simp only [crossArrow, List.mem_map, List.mem_range, horizontal]
  constructor
  · rintro ⟨j, hj, rfl⟩
    dsimp only
    omega
  · rintro ⟨hy, hx, hu⟩
    exact ⟨p.2 - 2, by omega, Prod.ext hy.symm (by dsimp; omega)⟩

private theorem spine_mem (f : Formula) : spineArrow f ∈ (board f).2 := List.mem_cons_self
private theorem cross_mem (hi : i < f.m) : crossArrow f i ∈ (board f).2 :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

private def onPath (f : Formula) (p : Cell) := ∃ A ∈ (board f).2, p ∈ A

private theorem on_iff : onPath f p ↔ vertical f p ∨ ∃ i < f.m, horizontal f i p := by
  constructor
  · rintro ⟨a, ha, hp⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl (mem_spine.mp hp)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact .inr ⟨i, List.mem_range.mp hi, mem_cross.mp hp⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨_, spine_mem f, mem_spine.mpr h⟩
    · exact ⟨_, cross_mem hi, mem_cross.mpr h⟩

private theorem main_path (f : Formula) :
    IsGridPath (spineArrow f) ∧ 2 ≤ (spineArrow f).length := by
  unfold IsGridPath spineArrow
  refine ⟨⟨by simp, List.nodup_range.map (by intro a b h; simpa using h), ?_⟩, by simp; omega⟩
  rw [List.isChain_iff_getElem]
  intro k hk
  simp [GridAdj]

private theorem cross_path (f : Formula) (i : ℕ) :
    IsGridPath (crossArrow f i) ∧ 2 ≤ (crossArrow f i).length := by
  unfold IsGridPath crossArrow
  refine ⟨⟨by simp, List.nodup_range.map (by intro a b h; simpa using h), ?_⟩, by simp [w]⟩
  rw [List.isChain_iff_getElem]
  intro k hk
  simp [GridAdj]

private theorem arrows_nodup (f : Formula) : (board f).2.flatten.Nodup := by
  change (spineArrow f :: (List.range f.m).map (crossArrow f)).flatten.Nodup
  rw [List.flatten_cons, List.nodup_append, ← List.flatMap_def, List.nodup_flatMap]
  refine ⟨(main_path f).1.2.1, ⟨fun i _ => (cross_path f i).1.2.1, ?_⟩, ?_⟩
  · refine List.nodup_range.imp ?_
    intro i j h p hp hp'
    have := mem_cross.mp hp
    have := mem_cross.mp hp'
    unfold horizontal at *
    omega
  · intro p hp q hq he
    obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
    have := (mem_spine.mp hp).2
    have := (mem_cross.mp hq).2.1
    subst q
    omega

private theorem wellFormed (f : Formula) : WellFormed (board f) := by
  have hh : ((board f).1.headD []).length = w f + 3 := by
    simp [board, rows, List.headD_eq_head?_getD, List.head?_range]
  refine ⟨by simp [board, rows], by omega, ?_, ?_, ?_, arrows_nodup f⟩
  · intro row hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    rw [hh, List.length_map, List.length_range]
  · intro row hr e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    unfold ink
    split_ifs <;> omega
  · intro A ha
    have h : IsGridPath A ∧ 2 ≤ A.length := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact main_path f
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        exact cross_path f i
    refine ⟨h.1, h.2, fun p hp => white_iff.mpr (.inr ?_)⟩
    exact (on_iff.mp ⟨A, ha, hp⟩).imp_right Or.inl

/-! ### Recovering an assignment from an arbitrary solution

Connected arrow squares must coincide. This pins down the translations between the spines
and fixes the size of the last block on each horizontal arrow.
-/

variable {S : Finset Cell}

private theorem in_block : q ∈ block S p ↔ q ∈ S ∧ Linked S p q := by
  classical
  exact Finset.mem_filter

private theorem adj_symm (h : GridAdj p q) : GridAdj q p := by
  unfold GridAdj at *
  omega

private theorem reverse_link (h : Linked S p q) : Linked S q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, adj_symm h.2.2⟩ ih

private theorem one_arrow (hs : Solves (board f) S) (hp : p ∈ S) (ap : onPath f p)
    (hq : q ∈ S) (aq : onPath f q) (h : Linked S p q) : p = q := by
  obtain ⟨a, _, ha⟩ := Finset.card_eq_one_iff_existsUnique.mp (hs.2.2.1 p hp)
  exact (ha p (Finset.mem_filter.mpr ⟨in_block.mpr ⟨hp, .refl⟩, ap⟩)).trans
    (ha q (Finset.mem_filter.mpr ⟨in_block.mpr ⟨hq, h⟩, aq⟩)).symm

private theorem distinct_paths (hs : Solves (board f) S) (hp : p ∈ S) (ap : onPath f p)
    (hq : q ∈ S) (aq : onPath f q) (h : GridAdj p q) : False := by
  have := one_arrow hs hp ap hq aq (.single ⟨hp, hq, h⟩)
  subst q
  simp [GridAdj] at h

private theorem forced (hs : Solves (board f) S) (h : clue f p) : p ∈ S :=
  hs.2.1 p (fixed_iff.mpr h)

private theorem painted (hs : Solves (board f) S) (hp : p ∈ S) : clue f p ∨ free f p :=
  white_iff.mp (hs.1 _ hp)

private theorem isolated (hp : p ∈ S) (h : ∀ q ∈ S, ¬GridAdj p q) : block S p = {p} := by
  ext q
  rw [in_block, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hq⟩
    cases hq using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h' _ _ => exact (h _ h'.2.1 h'.2.2).elim
  · rintro rfl
    exact ⟨hp, .refl⟩

private theorem has_neighbor (hs : Solves (board f) S) (hp : p ∈ S) (hn : ¬onPath f p) :
    ∃ q ∈ S, GridAdj p q := by
  by_contra! h
  obtain ⟨q, hq, _⟩ := Finset.card_eq_one_iff_existsUnique.mp (hs.2.2.1 p hp)
  obtain ⟨hq, ha⟩ := Finset.mem_filter.mp hq
  rw [isolated hp h, Finset.mem_singleton] at hq
  exact hn (hq ▸ ha)

private theorem anchor_on (hi : i < f.m + 2) : onPath f (anchor i) :=
  on_iff.mpr (.inl ⟨by dsimp [anchor]; omega, rfl⟩)

private theorem anchor_in (hs : Solves (board f) S) (hi : i < f.m + 2) : anchor i ∈ S :=
  forced hs (.inl ⟨i, hi, .inl ⟨rfl, Nat.zero_le _⟩⟩)

private theorem row_link (hs : ∀ p, clue f p → p ∈ S) (hi : i < f.m + 2) (hx : x ≤ w f) :
    (6 * i, x) ∈ block S (anchor i) := by
  rw [in_block]
  induction x with
  | zero => exact ⟨hs _ (.inl ⟨i, hi, .inl ⟨rfl, Nat.zero_le _⟩⟩), .refl⟩
  | succ x ih =>
    obtain ⟨hp, h⟩ := ih (by omega)
    have hq : (6 * i, x + 1) ∈ S := hs _ (.inl ⟨i, hi, .inl ⟨rfl, hx⟩⟩)
    exact ⟨hq, .tail h ⟨hp, hq, .inl ⟨rfl, .inl rfl⟩⟩⟩

private theorem spine_link (hs : Solves (board f) S) (hi : i < f.m + 2) (hx : x ≤ w f) :
    (6 * i, x) ∈ block S (anchor i) := row_link (fun _ => forced hs) hi hx

private theorem far (h : clue f p ∨ free f p) (hx : w f < p.2) :
    (∃ i < f.m, tip f i p) ∨ onPath f p := by
  rcases h with (⟨i, hi, h⟩ | h) | h | h | ⟨i, hi, h⟩ | ⟨i, hi, _, h⟩
  · exact (hx.not_ge (base_bound h).2.2).elim
  · exact .inl h
  · exact .inr (on_iff.mpr (.inl h))
  · exact .inr (on_iff.mpr (.inr h))
  · unfold w at hx
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · unfold pad at h; omega
    · have := fork_bound h; omega
  · have := fork_bound (gate_fork h); unfold w at hx; omega

private theorem spine_bound (hs : Solves (board f) S) (hi : i < f.m + 2)
    (hp : p ∈ block S (anchor i)) : p.2 ≤ w f := by
  have hl := (in_block.mp hp).2
  clear hp
  induction hl with
  | refl => exact Nat.zero_le _
  | @tail a b h he ih =>
    by_contra! hn
    have ha := he.2.2
    unfold GridAdj at ha
    rcases far (painted hs he.2.1) hn with ⟨j, _, ht⟩ | ho
    · unfold tip at ht; omega
    · have heq := one_arrow hs (anchor_in hs hi) (anchor_on hi) he.2.1 ho (.tail h he)
      rw [← heq] at hn
      exact (Nat.not_lt_zero _ hn)

private theorem left_edge (h : clue f p ∨ free f p) (hx : p.2 = 0) : onPath f p := by
  apply on_iff.mpr
  left
  refine ⟨?_, hx⟩
  rcases h with (⟨i, hi, h⟩ | ⟨i, hi, h⟩) | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, _, h⟩
  · rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · have := fork_bound h; omega
    · have := middle_bound h; omega
  · unfold tip at h; omega
  · exact h.1
  · unfold horizontal at h; omega
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · unfold pad at h; omega
    · have := fork_bound h; omega
  · have := fork_bound (gate_fork h); omega

private def fits (B D : Finset Cell) : Prop :=
  ∃ a b : ℤ, ∀ p ∈ B, ∃ q ∈ D, (q.1 : ℤ) = p.1 + a ∧ (q.2 : ℤ) = p.2 + b

private theorem fits_first {B D : Finset Cell} {l : List (Finset Cell)}
    (h : (B :: l).IsChain Evolves) (hd : D ∈ B :: l) : fits B D := by
  induction l generalizing B with
  | nil =>
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨0, 0, fun p hp => ⟨p, hp, by omega, by omega⟩⟩
  | cons E l ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨0, 0, fun p hp => ⟨p, hp, by omega, by omega⟩⟩
    obtain ⟨a, b, h₁⟩ := h.rel.2
    obtain ⟨c, d, h₂⟩ := ih (List.isChain_cons_cons.mp h).2 hd
    refine ⟨a + c, b + d, fun p hp => ?_⟩
    obtain ⟨q, hq, _, _⟩ := h₁ p hp
    obtain ⟨r, hr, _, _⟩ := h₂ q hq
    exact ⟨r, hr, by omega, by omega⟩

private theorem spine_fits (hs : Solves (board f) S) (hi : i < f.m + 2) :
    fits (block S (anchor 0)) (block S (anchor i)) := by
  have h := hs.2.2.2.2 _ (spine_mem f)
  have h₀ : anchor 0 ∈ S := anchor_in hs (by omega)
  have he : ∃ l, (spineArrow f).filter (· ∈ S) = anchor 0 :: l := by
    have hr : 0 < (spineArrow f).length := lt_of_lt_of_le (by decide) (main_path f).2
    have hh : (spineArrow f)[0] = anchor 0 := by simp [spineArrow, anchor]
    rw [List.getElem_zero] at hh
    rw [← List.cons_head_tail (List.length_pos_iff.mp hr), hh,
      List.filter_cons_of_pos (by simpa using h₀)]
    exact ⟨_, rfl⟩
  obtain ⟨l, hl⟩ := he
  have hm : anchor i ∈ (spineArrow f).filter (· ∈ S) := by
    refine List.mem_filter.mpr ⟨mem_spine.mpr ⟨?_, rfl⟩, decide_eq_true (anchor_in hs hi)⟩
    dsimp [anchor]; omega
  rw [hl] at h hm
  exact fits_first h (List.mem_map_of_mem hm)

private theorem copy_slot (hs : Solves (board f) S) (hi : i < f.m + 2)
    (hx : fork f x) (hp : (2, x) ∈ S) : (6 * i + 2, x) ∈ S := by
  have hz : 0 < f.m + 2 := by omega
  obtain ⟨a, b, h⟩ := spine_fits hs hi
  obtain ⟨q, hq, hqy, hqx⟩ := h _ (spine_link hs hz (le_refl _))
  have hq' := spine_bound hs hi hq
  obtain ⟨r, hr, hry, hrx⟩ := h _ (spine_link hs hz (Nat.zero_le _))
  simp only [Nat.mul_zero, Nat.cast_zero] at hqy hqx hry hrx
  have hx0 : r.2 = 0 := by omega
  have hr' := in_block.mp hr
  have her := one_arrow hs (anchor_in hs hi) (anchor_on hi) hr'.1
    (left_edge (painted hs hr'.1) hx0) hr'.2
  have he : r.1 = 6 * i := congrArg Prod.fst her.symm
  have hr₁ : (1, x) ∈ S := forced hs (.inl ⟨0, hz, .inr (.inl ⟨rfl, hx⟩)⟩)
  have hxb := fork_bound hx
  obtain ⟨hs₀, hl⟩ := in_block.mp (spine_link hs hz (x := x) (by unfold w; omega))
  have hl₁ : Linked S (anchor 0) (1, x) := .tail hl ⟨hs₀, hr₁, .inr ⟨rfl, .inl rfl⟩⟩
  have hl₂ : Linked S (anchor 0) (2, x) := .tail hl₁ ⟨hr₁, hp, .inr ⟨rfl, .inl rfl⟩⟩
  obtain ⟨z, hzm, hzy, hzx⟩ := h (2, x) (in_block.mpr ⟨hp, hl₂⟩)
  dsimp only at hzy hzx
  have hez : z = (6 * i + 2, x) := Prod.ext (by dsimp; omega) (by dsimp; omega)
  exact hez ▸ (in_block.mp hzm).1

private theorem root_choice (hs : Solves (board f) S) (hj : j < f.n) :
    (2, 4 * j + 2) ∈ S ∨ (2, 4 * j + 4) ∈ S := by
  have hc : (2, 4 * j + 3) ∈ S :=
    forced hs (.inl ⟨0, by omega, .inr (.inr ⟨rfl, j, hj, rfl⟩)⟩)
  have hn : ¬ onPath f (2, 4 * j + 3) := by
    rw [on_iff]
    rintro (h | ⟨k, _, h⟩)
    · simp [vertical] at h
    · simp only [horizontal] at h; omega
  obtain ⟨q, hq, ha⟩ := has_neighbor hs hc hn
  have hq' : q.1 = 2 := by
    simp only [GridAdj] at ha
    rcases painted hs hq with (⟨i, hi, h⟩ | ⟨i, hi, h⟩) | h | ⟨i, hi, h⟩ |
      ⟨i, hi, h⟩ | ⟨i, hi, _, hg⟩
    · rcases h with h | ⟨_, k, _, hk⟩ | ⟨_, _⟩ <;> omega
    · unfold tip w at h; omega
    · unfold vertical at h; omega
    · unfold horizontal at h; omega
    · rcases h with ⟨_, h⟩ | ⟨_, _⟩
      · unfold pad at h; omega
      · omega
    · obtain ⟨k, _, hk⟩ := gate_fork hg
      omega
  simp only [GridAdj] at ha
  rcases show q = (2, 4 * j + 2) ∨ q = (2, 4 * j + 4) from by
    simp only [Prod.ext_iff]; omega with rfl | rfl
  · exact .inl hq
  · exact .inr hq

private theorem terminal_on (hi : i < f.m) : onPath f (stop f i) :=
  on_iff.mpr (.inr ⟨i, hi, rfl, by dsimp [stop]; omega, le_rfl⟩)

private theorem terminal_in (hs : Solves (board f) S) (hi : i < f.m) : stop f i ∈ S :=
  forced hs (.inr ⟨i, hi, by simp [tip]⟩)

private def triple (f : Formula) (i : ℕ) : Finset Cell :=
  {(6 * i + 3, w f + 2), stop f i, (6 * i + 5, w f + 2)}

private theorem triple_card (f : Formula) (i : ℕ) : (triple f i).card = 3 := by
  simp [triple, stop]

private theorem mem_triple : p ∈ triple f i ↔ tip f i p := by
  simp only [triple, stop, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, tip]
  omega

private theorem terminal_block (hs : Solves (board f) S) (hi : i < f.m) :
    block S (stop f i) = triple f i := by
  have hp := terminal_in hs hi
  ext p
  rw [in_block, mem_triple]
  constructor
  · rintro ⟨-, hl⟩
    induction hl with
    | refl => simp [tip]
    | @tail a b h he ih =>
      have hadj := he.2.2
      unfold tip at ih ⊢
      unfold GridAdj at hadj
      rcases far (painted hs he.2.1) (by omega) with ⟨j, _, ht⟩ | ho
      · unfold tip at ht; omega
      · have heq := one_arrow hs hp (terminal_on hi) he.2.1 ho (.tail h he)
        rw [← heq]
        simp
  · intro ht
    have hq := forced hs (.inr ⟨i, hi, ht⟩)
    refine ⟨hq, ?_⟩
    by_cases h : stop f i = p
    · rw [h]; exact .refl
    · refine .single ⟨hp, hq, ?_⟩
      simp only [stop, tip, GridAdj, Prod.ext_iff] at ht h ⊢
      omega

private def prefixRow (f : Formula) (i : ℕ) :=
  (List.range (w f)).map fun j => (6 * i + 4, j + 2)

private theorem split_cross (f : Formula) (i : ℕ) :
    crossArrow f i = prefixRow f i ++ [stop f i] := by
  simp [crossArrow, prefixRow, List.range_succ, stop]

private theorem prefix_mem : p ∈ prefixRow f i ↔ p.1 = 6 * i + 4 ∧ 2 ≤ p.2 ∧ p.2 < w f + 2 := by
  simp only [prefixRow, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; dsimp; omega
  · rintro ⟨hy, hx, hu⟩
    exact ⟨p.2 - 2, by omega, Prod.ext hy.symm (by dsimp; omega)⟩

private theorem predecessor (hs : Solves (board f) S) (hi : i < f.m) :
    ∃ p ∈ prefixRow f i, p ∈ S ∧ (block S p).card = 2 := by
  have ha := hs.2.2.2.1 _ (cross_mem hi)
  have hb := hs.2.2.2.2 _ (cross_mem hi)
  have hc := terminal_in hs hi
  let l := (prefixRow f i).filter (· ∈ S)
  have he : (crossArrow f i).filter (· ∈ S) = l ++ [stop f i] := by
    rw [split_cross, List.filter_append]
    simp [l, hc]
  rw [he] at ha hb
  rw [List.isChain_map] at hb
  have hn : l ≠ [] := by intro h; simp [h] at ha
  have ht := hb.rel_getLast_head_of_append hn (by simp)
  change Evolves _ (block S (stop f i)) at ht
  obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.getLast_mem hn)
  refine ⟨_, hm, of_decide_eq_true hp, ?_⟩
  have h := ht.1
  rw [terminal_block hs hi, triple_card] at h
  omega

private theorem gap_neighbor (hs : Solves (board f) S) (hi : i < f.m)
    (h : p ∈ prefixRow f i) (hp : p ∈ S) (hq : q ∈ S) (ha : GridAdj p q) :
    q.1 = 6 * i + 3 ∧ q.2 = p.2 ∧ gate f i p.2 := by
  have hh := prefix_mem.mp h
  have ap : onPath f p := on_iff.mpr (.inr ⟨i, hi, hh.1, hh.2.1, hh.2.2.le⟩)
  have hn : ¬ onPath f q := fun aq => distinct_paths hs hp ap hq aq ha
  unfold GridAdj at ha
  rcases painted hs hq with (⟨j, _, h⟩ | ⟨j, _, h⟩) | h | h | ⟨j, _, h⟩ | ⟨j, _, hy, hg⟩
  · have := base_bound h; omega
  · unfold tip at h
    have : q.1 = 6 * i + 4 := by omega
    exact (hn (on_iff.mpr (.inr ⟨i, hi, this, by omega, by omega⟩))).elim
  · exact (hn (on_iff.mpr (.inl h))).elim
  · exact (hn (on_iff.mpr (.inr h))).elim
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have hij : i = j := by omega
    have hx : q.2 = p.2 := by omega
    exact ⟨by omega, hx, by rwa [hij, ← hx]⟩

private theorem clause_slot (hs : Solves (board f) S) (hi : i < f.m) :
    ∃ x, gate f i x ∧ (2, x) ∉ S := by
  obtain ⟨p, hm, hp, hc⟩ := predecessor hs hi
  have hn : ∃ q ∈ S, GridAdj p q := by
    by_contra! h
    rw [isolated hp h, Finset.card_singleton] at hc
    contradiction
  obtain ⟨q, hq, ha⟩ := hn
  obtain ⟨hy, hx, hg⟩ := gap_neighbor hs hi hm hp hq ha
  refine ⟨p.2, hg, ?_⟩
  intro h
  have hi' : i < f.m + 2 := by omega
  have ht := gate_fork hg
  have h₂ := copy_slot hs hi' ht h
  have h₁ : (6 * i + 1, p.2) ∈ S := forced hs (.inl ⟨i, hi', .inr (.inl ⟨rfl, ht⟩)⟩)
  obtain ⟨h₀, hlink⟩ := in_block.mp (spine_link hs hi' (x := p.2) (by
    have := fork_bound ht; unfold w; omega))
  have l₁ : Linked S (anchor i) (6 * i + 1, p.2) :=
    .tail hlink ⟨h₀, h₁, .inr ⟨rfl, .inl rfl⟩⟩
  have l₂ : Linked S (anchor i) (6 * i + 2, p.2) :=
    .tail l₁ ⟨h₁, h₂, .inr ⟨rfl, .inl rfl⟩⟩
  have l₃ : Linked S (anchor i) q := .tail l₂ ⟨h₂, hq, .inr ⟨hx.symm, .inl hy.symm⟩⟩
  have hh := prefix_mem.mp hm
  have ap : onPath f p := on_iff.mpr (.inr ⟨i, hi, hh.1, hh.2.1, hh.2.2.le⟩)
  have he := one_arrow hs (anchor_in hs hi') (anchor_on hi') hp ap (.tail l₃ ⟨hq, hp, adj_symm ha⟩)
  rw [← he] at hh
  simp at hh

private theorem sound (hs : Solves (board f) S) : sat f := by
  refine ⟨fun j => decide ((2, 4 * j + 2) ∉ S), ?_⟩
  intro i hi
  obtain ⟨x, ⟨j, hj, h | h⟩, hx⟩ := clause_slot hs hi
  · refine ⟨j, hj, ?_⟩
    rw [h.1] at hx
    simpa [hx] using h.2
  · refine ⟨j, hj, ?_⟩
    rw [h.1] at hx
    simpa [(root_choice hs hj).resolve_right hx] using h.2

/-! ### Building a solution from a satisfying assignment

A patch consists of a root on an arrow and squares connected to the root. Closure under
adjacency in the proposed solution makes it the entire block, and `only` excludes any
other arrow square. The three kinds of patch are spine blocks, dominoes and triples.
-/

private structure Patch (f : Formula) (S : Finset Cell) (z : Cell) (C : Cell → Prop) : Prop where
  root : C z
  onArrow : onPath f z
  linked : ∀ p, C p → p ∈ S ∧ Linked S z p
  stay : ∀ p, C p → ∀ q ∈ S, GridAdj p q → C q
  only : ∀ p, C p → onPath f p → p = z

private theorem Patch.mem {z : Cell} {C : Cell → Prop} (h : Patch f S z C) :
    p ∈ block S z ↔ C p := by
  rw [in_block]
  refine ⟨fun hp => ?_, h.linked p⟩
  obtain ⟨-, hl⟩ := hp
  induction hl with
  | refl => exact h.root
  | tail _ he ih => exact h.stay _ ih _ he.2.1 he.2.2

private theorem Patch.count {z : Cell} {C : Cell → Prop} (h : Patch f S z C) (hp : C p) :
    ((block S p).filter (fun q => ∃ A ∈ (board f).2, q ∈ A)).card = 1 := by
  have hl := (h.linked p hp).2
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨z, Finset.mem_filter.mpr ⟨in_block.mpr ⟨(h.linked _ h.root).1, reverse_link hl⟩,
    h.onArrow⟩, ?_⟩
  intro q hq
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hq
  obtain ⟨hs, hr⟩ := in_block.mp hm
  exact h.only q (h.mem.mp (in_block.mpr ⟨hs, hl.trans hr⟩)) ha

private def used (f : Formula) (a : ℕ → Bool) (x : ℕ) :=
  ∃ j < f.n, x = slot j (!a j)

private def body (f : Formula) (a : ℕ → Bool) (i : ℕ) (p : Cell) :=
  base f i p ∨ (p.1 = 6 * i + 1 ∧ pad f i p.2) ∨ (p.1 = 6 * i + 2 ∧ used f a p.2)

private def domino (d : ℕ → ℕ) (i : ℕ) (p : Cell) :=
  6 * i + 3 ≤ p.1 ∧ p.1 ≤ 6 * i + 4 ∧ p.2 = d i

private abbrev entry (d : ℕ → ℕ) (i : ℕ) : Cell := (6 * i + 4, d i)

private def pattern (f : Formula) (a : ℕ → Bool) (d : ℕ → ℕ) (p : Cell) :=
  (∃ i < f.m + 2, body f a i p) ∨ (∃ i < f.m, domino d i p) ∨ (∃ i < f.m, tip f i p)

open Classical in
private noncomputable def draw (f : Formula) (a : ℕ → Bool) (d : ℕ → ℕ) : Finset Cell :=
  (Finset.range (rows f) ×ˢ Finset.range (w f + 3)).filter (pattern f a d)

private def valid (f : Formula) (a : ℕ → Bool) (d : ℕ → ℕ) : Prop :=
  ∀ i < f.m, gate f i (d i) ∧ ¬ used f a (d i)

variable {a : ℕ → Bool} {d : ℕ → ℕ}

private theorem used_fork (h : used f a x) : fork f x := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨j, hj, ?_⟩
  unfold slot
  split <;> simp

private theorem choose_valid (hs : sat f) : ∃ a d, valid f a d := by
  obtain ⟨a, ha⟩ := hs
  have ex (i : ℕ) : ∃ x, i < f.m → gate f i x ∧ ¬ used f a x := by
    by_cases hi : i < f.m
    · obtain ⟨j, hj, hl⟩ := ha i hi
      refine ⟨slot j (a j), fun _ => ⟨⟨j, hj, ?_⟩, ?_⟩⟩
      · cases h : a j <;> simp_all [slot]
      · rintro ⟨k, _, he⟩
        have h : j = k := by unfold slot at he; split_ifs at he <;> omega
        subst k
        cases h : a j <;> simp [slot, h] at he
    · exact ⟨0, fun h => (hi h).elim⟩
  choose d hd using ex
  exact ⟨a, d, hd⟩

private theorem valid.bounds (h : valid f a d) (hi : i < f.m) : 2 ≤ d i ∧ d i ≤ 4 * f.n :=
  fork_bound (gate_fork (h _ hi).1)

private theorem pattern_white (h : valid f a d) (hp : pattern f a d p) : clue f p ∨ free f p := by
  rcases hp with ⟨i, hi, h₁ | ⟨hy, hx⟩ | ⟨hy, hx⟩⟩ | ⟨i, hi, hd⟩ | ht
  · exact .inl (.inl ⟨i, hi, h₁⟩)
  · refine .inr (.inr (.inr (.inl ⟨i, hi, .inl ⟨hy, hx.1, ?_⟩⟩)))
    unfold pad at hx
    omega
  · exact .inr (.inr (.inr (.inl ⟨i, hi, .inr ⟨hy, used_fork hx⟩⟩)))
  · have hb := h.bounds hi
    unfold domino at hd
    by_cases hy : p.1 = 6 * i + 4
    · exact .inr (.inr (.inl ⟨i, hi, hy, by omega, by unfold w; omega⟩))
    · exact .inr (.inr (.inr (.inr ⟨i, hi, by omega, hd.2.2.symm ▸ (h _ hi).1⟩)))
  · exact .inl (.inr ht)

private theorem drawn (h : valid f a d) : p ∈ draw f a d ↔ pattern f a d p := by
  simp only [draw, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun hp => ⟨board_bounds (pattern_white h hp), hp⟩⟩

private theorem valid.clues (h : valid f a d) (p : Cell) (hp : clue f p) : p ∈ draw f a d := by
  apply (drawn h).mpr
  rcases hp with ⟨i, hi, hp⟩ | ht
  · exact .inl ⟨i, hi, .inl hp⟩
  · exact .inr (.inr ht)

private theorem body_bounds (hi : i < f.m + 2) (hp : body f a i p) :
    6 * i ≤ p.1 ∧ p.1 ≤ 6 * i + 2 ∧ p.2 ≤ w f := by
  rcases hp with hp | ⟨hy, hx⟩ | ⟨hy, hx⟩
  · exact base_bound hp
  · unfold pad at hx; unfold w; omega
  · have := fork_bound (used_fork hx); unfold w; omega

private theorem body_root (hp : body f a i p) (ho : onPath f p) : p = anchor i := by
  rcases on_iff.mp ho with h | ⟨j, _, h⟩
  · have hx := h.2
    rcases hp with (⟨hy, _⟩ | ⟨_, ht⟩ | ⟨_, ht⟩) | ⟨_, ht⟩ | ⟨_, ht⟩
    · exact Prod.ext hy hx
    · have := fork_bound ht; omega
    · have := middle_bound ht; omega
    · unfold pad at ht; omega
    · have := fork_bound (used_fork ht); omega
  · have hy := h.1
    rcases hp with h | h | h
    · have := base_bound h; omega
    · omega
    · omega

private theorem separated (h : valid f a d) (hi : i < f.m + 2) (hj : j < f.m)
    (hp : body f a i p) (hq : domino d j q) (ha : GridAdj p q) : False := by
  have := body_bounds hi hp
  unfold domino at hq
  unfold GridAdj at ha
  have he : i = j := by omega
  subst j
  have hx : p.2 = d i := by omega
  have hy : p.1 = 6 * i + 2 := by omega
  rcases hp with (h₁ | h₁ | ⟨_, k, _, hk⟩) | h₁ | ⟨_, ht⟩
  · omega
  · omega
  · obtain ⟨l, _, hl⟩ := gate_fork (h i hj).1
    omega
  · omega
  · exact (h i hj).2 (hx ▸ ht)

private theorem body_linked (h : valid f a d) (hi : i < f.m + 2) (hp : body f a i p) :
    p ∈ draw f a d ∧ Linked (draw f a d) (anchor i) p := by
  have hm : p ∈ draw f a d := (drawn h).mpr (.inl ⟨i, hi, hp⟩)
  have hv {x : ℕ} (hx : x ≤ w f) := in_block.mp (row_link h.clues hi hx)
  have h₁ (x : ℕ) (hx : x ≤ w f) (hm : (6 * i + 1, x) ∈ draw f a d) :
      Linked (draw f a d) (anchor i) (6 * i + 1, x) :=
    .tail (hv hx).2 ⟨(hv hx).1, hm, .inr ⟨rfl, .inl rfl⟩⟩
  have h₂ (x : ℕ) (hx : used f a x) :
      (6 * i + 2, x) ∈ draw f a d ∧ Linked (draw f a d) (anchor i) (6 * i + 2, x) := by
    have hr := used_fork hx
    have hb := fork_bound hr
    have hu : (6 * i + 1, x) ∈ draw f a d :=
      h.clues _ (.inl ⟨i, hi, .inr (.inl ⟨rfl, hr⟩)⟩)
    have ht : (6 * i + 2, x) ∈ draw f a d :=
      (drawn h).mpr (.inl ⟨i, hi, .inr (.inr ⟨rfl, hx⟩)⟩)
    exact ⟨ht, .tail (h₁ x (by unfold w; omega) hu) ⟨hu, ht, .inr ⟨rfl, .inl rfl⟩⟩⟩
  refine ⟨hm, ?_⟩
  have hx := (body_bounds hi hp).2.2
  obtain ⟨y, x⟩ := p
  rcases hp with (⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, j, hj, he⟩) | ⟨hy, _⟩ | ⟨hy, hu⟩ <;>
    change y = _ at hy <;> subst y
  · exact (hv hx).2
  · exact h₁ x hx hm
  · obtain ⟨ht, hl⟩ := h₂ (slot j (!a j)) ⟨j, hj, rfl⟩
    refine .tail hl ⟨ht, hm, .inl ⟨rfl, ?_⟩⟩
    change x = _ at he
    dsimp only [slot]
    split <;> omega
  · exact h₁ x hx hm
  · exact (h₂ _ hu).2

private theorem body_patch (h : valid f a d) (hi : i < f.m + 2) :
    Patch f (draw f a d) (anchor i) (body f a i) := by
  refine ⟨.inl (.inl ⟨rfl, Nat.zero_le _⟩), anchor_on hi,
    fun _ => body_linked h hi, ?_, fun _ => body_root⟩
  intro p hp q hq ha
  have := body_bounds hi hp
  rcases (drawn h).mp hq with ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩
  · have := body_bounds hj hq
    have he : i = j := by unfold GridAdj at ha; omega
    exact he.symm ▸ hq
  · exact (separated h hi hj hp hq ha).elim
  · unfold tip at hq; unfold GridAdj at ha; omega

private theorem dom_patch (h : valid f a d) (hi : i < f.m) :
    Patch f (draw f a d) (entry d i) (domino d i) := by
  have hb := h.bounds hi
  have he : domino d i (entry d i) := by simp [domino]
  have hm : entry d i ∈ draw f a d := (drawn h).mpr (.inr (.inl ⟨i, hi, he⟩))
  have ho : onPath f (entry d i) := on_iff.mpr (.inr ⟨i, hi, rfl, hb.1,
    by dsimp [entry, w]; omega⟩)
  refine ⟨he, ho, ?_, ?_, ?_⟩
  · intro p hp
    have hu := (drawn h).mpr (.inr (.inl ⟨i, hi, hp⟩))
    refine ⟨hu, ?_⟩
    by_cases hc : entry d i = p
    · rw [hc]; exact .refl
    · refine .single ⟨hm, hu, ?_⟩
      simp only [entry, domino, GridAdj, Prod.ext_iff] at hp hc ⊢
      omega
  · intro p hp q hq ha
    rcases (drawn h).mp hq with ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩
    · exact (separated h hj hi hq hp (adj_symm ha)).elim
    · have heq : i = j := by unfold domino at hp hq; unfold GridAdj at ha; omega
      exact heq.symm ▸ hq
    · unfold domino at hp; unfold tip w at hq; unfold GridAdj at ha; omega
  · intro p hp hq
    unfold domino at hp
    rcases on_iff.mp hq with hq | ⟨j, hj, hq⟩
    · unfold vertical at hq; omega
    · unfold horizontal at hq
      exact Prod.ext (by dsimp [entry]; omega) hp.2.2

private theorem tip_patch (h : valid f a d) (hi : i < f.m) :
    Patch f (draw f a d) (stop f i) (tip f i) := by
  have he : tip f i (stop f i) := by simp [tip]
  have hm : stop f i ∈ draw f a d := h.clues _ (.inr ⟨i, hi, he⟩)
  refine ⟨he, terminal_on hi, ?_, ?_, ?_⟩
  · intro p hp
    have hu := h.clues p (.inr ⟨i, hi, hp⟩)
    refine ⟨hu, ?_⟩
    by_cases hc : stop f i = p
    · rw [hc]; exact .refl
    · refine .single ⟨hm, hu, ?_⟩
      simp only [stop, tip, GridAdj, Prod.ext_iff] at hp hc ⊢
      omega
  · intro p hp q hq ha
    unfold tip at hp
    unfold GridAdj at ha
    rcases (drawn h).mp hq with ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩ | ⟨j, hj, hq⟩
    · have := body_bounds hj hq; omega
    · have := h.bounds hj; unfold domino at hq; unfold w at hp; omega
    · have heq : i = j := by unfold tip at hq; omega
      exact heq.symm ▸ hq
  · intro p hp hq
    unfold tip at hp
    rcases on_iff.mp hq with hq | ⟨j, hj, hq⟩
    · unfold vertical at hq; omega
    · unfold horizontal at hq
      exact Prod.ext (by dsimp [stop]; omega) hp.2.2

private def down (p : Cell) : Cell := (p.1 + 6, p.2)
private def extra (f : Formula) (i : ℕ) : Cell := (6 * i + 7, 4 * f.n + 5 + i)

private theorem down_iff : body f a (i + 1) (down p) ↔
    down p = extra f i ∨ body f a i p := by
  simp only [body, base, pad, down, extra, Prod.ext_iff]
  have h₁ : p.1 + 6 = 6 * (i + 1) ↔ p.1 = 6 * i := by omega
  have h₂ : p.1 + 6 = 6 * (i + 1) + 1 ↔ p.1 = 6 * i + 1 := by omega
  have h₃ : p.1 + 6 = 6 * (i + 1) + 2 ↔ p.1 = 6 * i + 2 := by omega
  rw [h₁, h₂, h₃]
  have e : (p.1 = 6 * i + 1 ∧ 4 * f.n + 5 ≤ p.2 ∧ p.2 < 4 * f.n + 5 + (i + 1)) ↔
      (p.1 + 6 = 6 * i + 7 ∧ p.2 = 4 * f.n + 5 + i) ∨
      (p.1 = 6 * i + 1 ∧ 4 * f.n + 5 ≤ p.2 ∧ p.2 < 4 * f.n + 5 + i) := by omega
  have rearrange (A B C D : Prop) : A ∨ (B ∨ C) ∨ D ↔ B ∨ A ∨ C ∨ D := by
    rw [or_assoc, or_left_comm]
  rw [e]
  exact rearrange _ _ _ _

private theorem grows (h : valid f a d) (hi : i + 1 < f.m + 2) :
    Evolves (block (draw f a d) (anchor i)) (block (draw f a d) (anchor (i + 1))) := by
  let B := block (draw f a d) (anchor i)
  let D := block (draw f a d) (anchor (i + 1))
  have h₀ := body_patch h (show i < f.m + 2 by omega)
  have h₁ := body_patch h hi
  have eq : D = insert (extra f i) (B.image down) := by
    ext p
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hp
      have ht := h₁.mem.mp hp
      have := body_bounds hi ht
      obtain ⟨q, rfl⟩ : ∃ q, p = down q := ⟨(p.1 - 6, p.2), Prod.ext (by dsimp [down]; omega) rfl⟩
      exact (down_iff.mp ht).imp_right fun hq => ⟨q, h₀.mem.mpr hq, rfl⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · apply h₁.mem.mpr
        exact .inr (.inl ⟨by dsimp [extra]; omega, by unfold pad; dsimp [extra]; omega⟩)
      · exact h₁.mem.mpr (down_iff.mpr (.inr (h₀.mem.mp hq)))
  have hn : extra f i ∉ B.image down := by
    intro ht
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp ht
    simp only [down, extra, Prod.ext_iff] at he
    rcases h₀.mem.mp hq with (h | ⟨_, ht⟩ | h) | ⟨_, ht⟩ | h
    · omega
    · have := fork_bound ht; omega
    · omega
    · unfold pad at ht; omega
    · omega
  have inj : Function.Injective down := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ he
    simpa [down] using he
  change Evolves B D
  rw [eq]
  refine ⟨by rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ inj],
    6, 0, fun p hp => ?_⟩
  exact ⟨down p, Finset.mem_insert_of_mem (Finset.mem_image_of_mem down hp), by simp [down],
    by simp [down]⟩

private theorem domino_block (h : valid f a d) (hi : i < f.m) :
    block (draw f a d) (entry d i) = {(6 * i + 3, d i), (6 * i + 4, d i)} := by
  ext p
  rw [(dom_patch h hi).mem]
  simp only [Finset.mem_insert, Finset.mem_singleton, domino, Prod.ext_iff]
  omega

private theorem side_grows (h : valid f a d) (hi : i < f.m) :
    Evolves (block (draw f a d) (entry d i)) (block (draw f a d) (stop f i)) := by
  have he : block (draw f a d) (stop f i) = triple f i := by
    ext p
    exact (tip_patch h hi).mem.trans mem_triple.symm
  rw [domino_block h hi, he]
  refine ⟨by simp [triple_card], 0, (w f : ℤ) + 2 - d i, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨(6 * i + 3, w f + 2), mem_triple.mpr ?_, by simp, ?_⟩
    · simp [tip]
    · dsimp; omega
  · refine ⟨stop f i, mem_triple.mpr ?_, by simp, ?_⟩
    · simp [tip]
    · dsimp [stop]; omega

private theorem main_hits (h : valid f a d) :
    (spineArrow f).filter (· ∈ draw f a d) = (List.range (f.m + 2)).map anchor := by
  let r (p q : Cell) := p.1 < q.1
  let instAsym : Std.Antisymm r := ⟨fun _ _ hp hq => (Nat.lt_asymm hp hq).elim⟩
  let instIrr : Std.Irrefl r := ⟨fun _ => Nat.lt_irrefl _⟩
  have hl : (spineArrow f).Pairwise r := List.pairwise_map.mpr List.pairwise_lt_range
  have hr : ((List.range (f.m + 2)).map anchor).Pairwise r := by
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp ?_
    intro i j hij
    change 6 * i < 6 * j
    omega
  apply (hl.filter _).eq_of_mem_iff hr
  intro p
  rw [List.mem_filter, mem_spine, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hv, hp⟩
    have h0 := hv.2
    rcases (drawn h).mp hp with ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩
    · exact ⟨j, List.mem_range.mpr hj, (body_root hp (on_iff.mpr (.inl hv))).symm⟩
    · have := h.bounds hj; unfold domino at hp; omega
    · unfold tip at hp; omega
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have ht := body_patch h hi
    exact ⟨⟨by dsimp [anchor]; omega, rfl⟩, (ht.linked _ ht.root).1⟩

private theorem side_hits (h : valid f a d) (hi : i < f.m) :
    (crossArrow f i).filter (· ∈ draw f a d) = [entry d i, stop f i] := by
  have ht := tip_patch h hi
  have hd := dom_patch h hi
  have hb := h.bounds hi
  have hn : (prefixRow f i).Nodup := by
    have h₁ := (cross_path f i).1.2.1
    rw [split_cross, List.nodup_append] at h₁
    exact h₁.1
  have he : (prefixRow f i).filter (· ∈ draw f a d) = [entry d i] := by
    have hm : entry d i ∈ (prefixRow f i).filter (· ∈ draw f a d) := by
      refine List.mem_filter.mpr ⟨prefix_mem.mpr ⟨rfl, hb.1, ?_⟩,
        decide_eq_true (hd.linked _ hd.root).1⟩
      dsimp [entry, w]; omega
    by_contra hh
    rcases ((hn.filter _).ne_singleton_iff _).mp hh with hh | ⟨p, hp, hne⟩
    · exact List.ne_nil_of_mem hm hh
    obtain ⟨hx, hp⟩ := List.mem_filter.mp hp
    have hp' := prefix_mem.mp hx
    rcases (drawn h).mp (of_decide_eq_true hp) with ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩
    · have := body_bounds hj hp; omega
    · have heq : j = i := by unfold domino at hp; omega
      subst j
      exact hne (Prod.ext hp'.1 hp.2.2)
    · unfold tip at hp; omega
  rw [split_cross, List.filter_append, he]
  simp [(ht.linked _ ht.root).1]

private theorem complete (hs : sat f) : EvolominoFeasible (board f) := by
  obtain ⟨a, d, h⟩ := choose_valid hs
  refine ⟨draw f a d, fun p hp => white_iff.mpr (pattern_white h ((drawn h).mp hp)),
    fun p hp => h.clues _ (fixed_iff.mp hp), ?_, ?_, ?_⟩
  · intro p hp
    rcases (drawn h).mp hp with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
    · exact (body_patch h hi).count hp
    · exact (dom_patch h hi).count hp
    · exact (tip_patch h hi).count hp
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · rw [main_hits h, List.length_map, List.length_range]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
      rw [side_hits h (List.mem_range.mp hi)]
      exact le_rfl
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · rw [main_hits h, List.isChain_map, List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      rw [List.length_range] at hi
      simpa using grows h hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
      rw [List.mem_range] at hi
      rw [side_hits h hi, List.map_cons, List.map_cons, List.map_nil, List.isChain_pair]
      exact side_grows h hi

/-- The board constructed from a formula is well formed, and has a solution exactly when the
formula has a satisfying assignment. The two extra spines handle zero clauses; a clause with
no literals leaves its horizontal arrow without a possible domino.

Source: derived here. -/
theorem correct (f : Formula) : WellFormed (board f) ∧ EvolominoFeasible (board f) ↔ sat f := by
  constructor
  · rintro ⟨_, S, hs⟩
    exact sound hs
  · exact fun h => ⟨wellFormed f, complete h⟩

end MetaMathlibExt.Complexity.NPComplete.Evolomino.Layout
