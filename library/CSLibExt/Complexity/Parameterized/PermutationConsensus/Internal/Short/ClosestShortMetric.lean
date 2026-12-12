/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortBranch
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestWord

/-! # Closest Short Metric -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm

/- The only length pairs of adjacent nonempty blocks whose total is at most three. -/
inductive Kind where
  | swap | left | right
  deriving DecidableEq

namespace Kind

/- Length of the first block. -/
def first : Kind → ℕ
  | .swap | .left => 1
  | .right => 2

/- Length of the second block. -/
def second : Kind → ℕ
  | .swap | .right => 1
  | .left => 2

lemma first_pos (k : Kind) : 0 < k.first := by cases k <;> decide
lemma second_pos (k : Kind) : 0 < k.second := by cases k <;> decide
lemma total_le (k : Kind) : k.first + k.second ≤ 3 := by cases k <;> decide

/- All choices at a single start, before checking the right endpoint. -/
def all : List Kind := [.swap, .left, .right]

@[simp] lemma mem_all (k : Kind) : k ∈ all := by cases k <;> simp [all]

end Kind

/- Source position of the letter after exchanging the two adjacent blocks. -/
def pull (i a b r : ℕ) : ℕ :=
  if r < i then r else if r < i + b then r + a else if r < i + b + a then r - b else r

lemma pull_lt {i a b r n : ℕ} (hi : i + a + b ≤ n) (hr : r < n) :
    pull i a b r < n := by
  unfold pull
  split <;> try omega
  split <;> try omega
  split <;> omega

lemma pull_inverse (i a b r : ℕ) : pull i b a (pull i a b r) = r := by
  by_cases h₀ : r < i
  · simp [pull, h₀]
  by_cases h₁ : r < i + b
  · have ha : ¬ r + a < i := by omega
    have hb : ¬ r + a < i + a := by omega
    have hc : r + a < i + a + b := by omega
    simp [pull, h₀, h₁, ha, hb, hc]
  by_cases h₂ : r < i + b + a
  · have ha : ¬ r - b < i := by omega
    have hb : r - b < i + a := by omega
    simp [pull, h₀, h₁, h₂, ha, hb]
    omega
  · have ha : ¬ r < i + a := by omega
    have hb : ¬ r < i + a + b := by omega
    simp [pull, h₀, h₁, h₂, ha, hb]

def pullPerm {n i a b : ℕ} (h : i + a + b ≤ n) : Perm (Fin n) where
  toFun r := ⟨pull i a b r.val, pull_lt h r.isLt⟩
  invFun r := ⟨pull i b a r.val, pull_lt (by omega : i + b + a ≤ n) r.isLt⟩
  left_inv r := Fin.ext (pull_inverse i a b r.val)
  right_inv r := Fin.ext (pull_inverse i b a r.val)

/- The exchange starting at `i`, with the exact inclusive interval as its certificate. -/
def makeMove {n : ℕ} (i : ℕ) (k : Kind) (h : i + k.first + k.second ≤ n) : ShortLocalMove n where
  lo := ⟨i, by have h₁ := k.first_pos; omega⟩
  hi := ⟨i + k.first + k.second - 1, by have h₁ := k.first_pos; omega⟩
  lo_le_hi := by
    change i ≤ i + k.first + k.second - 1
    have h₁ := k.first_pos
    omega
  width := by
    change i + k.first + k.second - 1 < i + 3
    have hs := k.total_le
    omega
  perm := pullPerm h
  fixes r hr := by
    apply Fin.ext
    change pull i k.first k.second r.val = r.val
    rw [Finset.mem_Icc] at hr
    change ¬ (i ≤ r.val ∧ r.val ≤ i + k.first + k.second - 1) at hr
    by_cases h₁ : r.val < i
    · simp [pull, h₁]
    · have h₂ : ¬ r.val < i + k.second := by have hp := k.first_pos; omega
      have h₃ : ¬ r.val < i + k.second + k.first := by omega
      simp [pull, h₁, h₂, h₃]

/- Exactly the positional moves of the short-block metric, with their canonical certificates. -/
def Legal {n : ℕ} (m : ShortLocalMove n) : Prop :=
  ∃ (i : ℕ) (k : Kind) (h : i + k.first + k.second ≤ n), m = makeMove i k h

/- Enumerate the legal moves at a single start. -/
def atStart (n i : ℕ) : List (ShortLocalMove n) :=
  Kind.all.flatMap fun k => if h : i + k.first + k.second ≤ n then [makeMove i k h] else []

lemma mem_atStart {n i : ℕ} {m : ShortLocalMove n} :
    m ∈ atStart n i ↔ ∃ (k : Kind) (h : i + k.first + k.second ≤ n), m = makeMove i k h := by
  unfold atStart
  simp only [List.mem_flatMap, Kind.mem_all, true_and]
  apply exists_congr
  intro k
  by_cases h : i + k.first + k.second ≤ n <;> simp [h]

lemma mem_atStart_iff {n i : ℕ} {m : ShortLocalMove n} :
    m ∈ atStart n i ↔ Legal m ∧ m.lo.val = i := by
  constructor
  · rintro hm
    obtain ⟨k, h, rfl⟩ := mem_atStart.mp hm
    exact ⟨⟨i, k, h, rfl⟩, rfl⟩
  · rintro ⟨⟨j, k, h, rfl⟩, hi⟩
    change j = i at hi
    subst i
    exact mem_atStart.mpr ⟨k, h, rfl⟩

lemma length_atStart_le_three (n i : ℕ) : (atStart n i).length ≤ 3 := by
  simp only [atStart, Kind.all, List.flatMap_cons, List.flatMap_nil, List.length_append]
  split <;> split <;> split <;> simp

/- The list action of exchanging adjacent blocks of lengths `a` and `b` at `i`. -/
def shortCut {α : Type*} (x : List α) (i a b : ℕ) : List α :=
  x.take i ++ (x.drop (i + a)).take b ++ (x.drop i).take a ++ x.drop (i + a + b)

private lemma length_shortCut {α : Type*} (x : List α) {i a b : ℕ}
    (h : i + a + b ≤ x.length) : (shortCut x i a b).length = x.length := by
  simp only [shortCut, List.length_append, List.length_take, List.length_drop]
  omega

private lemma getElem_shortCut {α : Type*} (x : List α) {i a b r : ℕ}
    (h : i + a + b ≤ x.length) (hr : r < x.length)
    (hr' : r < (shortCut x i a b).length) :
    (shortCut x i a b)[r] = x[pull i a b r]'(pull_lt h hr) := by
  let p := x.take i
  let q := (x.drop (i + a)).take b
  let s := (x.drop i).take a
  let t := x.drop (i + a + b)
  have hp : p.length = i := by simp only [p, List.length_take]; omega
  have hq : q.length = b := by simp only [q, List.length_take, List.length_drop]; omega
  have hs : s.length = a := by simp only [s, List.length_take, List.length_drop]; omega
  have hlist : shortCut x i a b = p ++ (q ++ (s ++ t)) := by
    simp only [shortCut, p, q, s, t, List.append_assoc]
  simp only [hlist]
  by_cases h₀ : r < i
  · rw [List.getElem_append_left (by omega : r < p.length)]
    change (x.take i)[r] = _
    simp only [List.getElem_take, pull, h₀, ite_true]
  · rw [List.getElem_append_right (by omega : p.length ≤ r)]
    by_cases h₁ : r < i + b
    · rw [List.getElem_append_left (by omega : r - p.length < q.length)]
      change ((x.drop (i + a)).take b)[r - p.length] = _
      simp only [List.getElem_take, List.getElem_drop, pull, h₀, h₁, ite_false, ite_true]
      congr 1
      omega
    · rw [List.getElem_append_right (by omega : q.length ≤ r - p.length)]
      by_cases h₂ : r < i + b + a
      · rw [List.getElem_append_left (by omega : r - p.length - q.length < s.length)]
        change ((x.drop i).take a)[r - p.length - q.length] = _
        simp only [List.getElem_take, List.getElem_drop, pull, h₀, h₁, h₂, ite_false, ite_true]
        congr 1
        omega
      · rw [List.getElem_append_right (by omega : s.length ≤ r - p.length - q.length)]
        change (x.drop (i + a + b))[r - p.length - q.length - s.length]'(by
          simp only [List.length_drop]; omega) = _
        simp only [List.getElem_drop, pull, h₀, h₁, h₂, ite_false]
        congr 1
        omega

lemma permWord_mul_makeMove {n : ℕ} (p : Perm (Fin n)) (i : ℕ) (k : Kind)
    (h : i + k.first + k.second ≤ n) :
    permWord (p * (makeMove i k h).perm) = shortCut (permWord p) i k.first k.second := by
  have hw : i + k.first + k.second ≤ (permWord p).length := by simpa only [length_permWord]
  apply List.ext_getElem (by rw [length_shortCut _ hw, length_permWord, length_permWord])
  intro r hr hr'
  have hrw : r < (permWord p).length := by simpa only [length_permWord] using hr
  rw [getElem_shortCut _ hw hrw hr']
  simp only [permWord, List.getElem_ofFn, mul_apply]
  rfl

private lemma mem_short_no_gap {x y : List ℕ} :
    y ∈ neighbors .shortBlock x ↔
      ∃ (i : ℕ) (k : Kind), i + k.first + k.second ≤ x.length ∧ y = shortCut x i k.first k.second
        := by
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
    List.mem_range'_1, List.pure_def, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have hsingle (z : List ℕ) (P : Prop) [Decidable P] :
      y ∈ (if P then [z] else []) ↔ P ∧ y = z := by by_cases h : P <;> simp [h]
  simp only [hsingle]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, l, hl, ⟨he, hs⟩, hy⟩
    subst k
    have hjl : (j = i + 1 ∧ l = i + 1 + 1) ∨ (j = i + 1 ∧ l = i + 1 + 2) ∨
        (j = i + 2 ∧ l = i + 2 + 1) := by omega
    rcases hjl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨i, .swap, by simp only [Kind.first, Kind.second]; omega, ?_⟩
      simpa [shortCut, Kind.first, Kind.second] using hy
    · refine ⟨i, .left, by simp only [Kind.first, Kind.second]; omega, ?_⟩
      simpa [shortCut, Kind.first, Kind.second] using hy
    · refine ⟨i, .right, by simp only [Kind.first, Kind.second]; omega, ?_⟩
      simpa [shortCut, Kind.first, Kind.second] using hy
  · rintro ⟨i, k, h, rfl⟩
    have ha := k.first_pos
    have hb := k.second_pos
    have hs := k.total_le
    refine ⟨i, by omega, i + k.first, by omega, i + k.first, by omega,
      i + k.first + k.second, by omega, ⟨rfl, by omega⟩, ?_⟩
    simp [shortCut]

/- The source's list neighbors are exactly the images of the three positional generators. -/
lemma neighbors_short_iff {n : ℕ} (p : Perm (Fin n)) (y : List ℕ) :
    y ∈ neighbors .shortBlock (permWord p) ↔
      ∃ m : ShortLocalMove n, Legal m ∧ permWord (p * m.perm) = y := by
  rw [mem_short_no_gap]
  constructor
  · rintro ⟨i, k, h, rfl⟩
    have h' : i + k.first + k.second ≤ n := by simpa only [length_permWord] using h
    exact ⟨makeMove i k h', ⟨i, k, h', rfl⟩, permWord_mul_makeMove p i k h'⟩
  · rintro ⟨_, ⟨i, k, h, rfl⟩, rfl⟩
    exact ⟨i, k, by simpa only [length_permWord] using h, permWord_mul_makeMove p i k h⟩

private lemma within_short_step (x y : List ℕ) (d : ℕ) :
    within (.moves .shortBlock) x y (d + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors .shortBlock x, within (.moves .shortBlock) z y d = true := by
  rw [within]
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]

lemma within_zero_iff {n : ℕ} {x y : Perm (Fin n)} {legal : ShortLocalMove n → Prop} :
    Within legal x y 0 ↔ x = y := by
  constructor
  · rintro ⟨ms, hlen, he, _⟩
    have hnil : ms = [] := by simpa using hlen
    simpa only [hnil, act_nil, mul_one] using he
  · rintro rfl
    exact ⟨[], by simp, by simp, by simp⟩

lemma within_cons_iff {n d : ℕ} {x y : Perm (Fin n)} {legal : ShortLocalMove n → Prop} :
    Within legal x y (d + 1) ↔
      x = y ∨ ∃ m : ShortLocalMove n, legal m ∧ Within legal (x * m.perm) y d := by
  constructor
  · rintro ⟨ms, hlen, he, hl⟩
    cases ms with
    | nil => exact Or.inl (by simpa only [act_nil, mul_one] using he)
    | cons m ms =>
      exact Or.inr ⟨m, hl m List.mem_cons_self, ms, by simp at hlen; omega,
        by simpa only [act_cons, mul_assoc] using he, fun q h => hl q (List.mem_cons_of_mem _ h)⟩
  · rintro (rfl | ⟨m, hm, ms, hlen, he, hl⟩)
    · exact ⟨[], by simp, by simp, by simp⟩
    · refine ⟨m :: ms, by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hlen,
        by simpa only [act_cons, mul_assoc] using he, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hm
      · exact hl q hq

/- The positional trace distance agrees with the pinned list distance, on permutation words. -/
lemma within_legal_iff_source {n : ℕ} (x y : Perm (Fin n)) (d : ℕ) :
    Within Legal x y d ↔ within (.moves .shortBlock) (permWord x) (permWord y) d = true := by
  induction d generalizing x with
  | zero =>
    simp only [within, beq_iff_eq]
    constructor
    · rintro ⟨ms, hlen, he, _⟩
      have hnil : ms = [] := by simpa using hlen
      have hxy : x = y := by simpa only [hnil, act_nil, mul_one] using he
      rw [hxy]
    · intro h
      have hxy := permWord_injective n h
      exact ⟨[], by simp, by simpa only [act_nil, mul_one] using hxy, by simp⟩
  | succ d ih =>
    rw [within_cons_iff, within_short_step]
    constructor
    · rintro (rfl | ⟨m, hm, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, (neighbors_short_iff x _).mpr ⟨m, hm, rfl⟩, (ih _).mp h⟩
    · rintro (h | ⟨z, hz, h⟩)
      · exact Or.inl (permWord_injective n h)
      · obtain ⟨m, hm, rfl⟩ := (neighbors_short_iff x z).mp hz
        exact Or.inr ⟨m, hm, (ih _).mpr h⟩

/- Interchanging the same cut in reverse exchanges the block lengths. -/
def Kind.inverse : Kind → Kind
  | .swap => .swap
  | .left => .right
  | .right => .left

@[simp] lemma Kind.first_inverse (k : Kind) : k.inverse.first = k.second := by cases k <;> rfl
@[simp] lemma Kind.second_inverse (k : Kind) : k.inverse.second = k.first := by cases k <;> rfl

lemma exists_legal_inverse {n : ℕ} {m : ShortLocalMove n} (hm : Legal m) :
    ∃ q : ShortLocalMove n, Legal q ∧ q.perm = m.perm⁻¹ := by
  obtain ⟨i, k, h, rfl⟩ := hm
  have hi : i + k.inverse.first + k.inverse.second ≤ n := by
    simp only [Kind.first_inverse, Kind.second_inverse]
    omega
  refine ⟨makeMove i k.inverse hi, ⟨i, k.inverse, hi, rfl⟩, ?_⟩
  apply Equiv.ext
  intro r
  apply Fin.ext
  change pull i k.inverse.first k.inverse.second r.val = pull i k.second k.first r.val
  simp

lemma within_legal_symm {n d : ℕ} {x y : Perm (Fin n)} (h : Within Legal x y d) :
    Within Legal y x d := by
  induction d generalizing x with
  | zero => exact within_zero_iff.mpr (within_zero_iff.mp h).symm
  | succ d ih =>
    rcases within_cons_iff.mp h with rfl | ⟨m, hm, hrest⟩
    · exact within_cons_iff.mpr (Or.inl rfl)
    obtain ⟨q, hq, he⟩ := exists_legal_inverse hm
    refine within_add (ih hrest) (within_cons_iff.mpr (Or.inr ⟨q, hq, ?_⟩))
    exact within_zero_iff.mpr (by rw [he, mul_inv_cancel_right])

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
