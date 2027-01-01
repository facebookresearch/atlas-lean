/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FreeGroupLemmas

/-!
# Positions in words made of long powers

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

A block word `Rⁿ¹ D Rⁿ² D ⋯ D Rⁿᵏ` has the period of `R`, except near the places where `D` sits
between two runs. Suppose that the runs are long and that their lengths have a common bound. If
`R D ≠ D R`, then a long subword has two indices near its ends at which every occurrence of it, in
any such block word of `R` and `D`, has the start of an `R D R` (`Code.common`). If `R` is a word in
signed letters with a nontrivial value in the free group, then a long subword does not also occur
inverted (`Code.no_inverse`). `Blocks.decompose` and `decode_anchor` describe the words in `0` and
`1` that give such block words.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Markers

variable {α : Type}

-- The word `s` occurs in `w` at the index `i`.
def At (w : List α) (i : ℕ) (s : List α) : Prop :=
  i + s.length ≤ w.length ∧ ∀ j < s.length, w[i + j]? = s[j]?

-- The letter at `i` differs from the letter `r` places later.
private def Break (w : List α) (r i : ℕ) : Prop :=
  i + r < w.length ∧ w[i]? ≠ w[i + r]?

-- The index `i` is a break, and none of the `r + d` indices before it is.
private def First (w : List α) (r d i : ℕ) : Prop :=
  Break w r i ∧ ∀ j < i, i ≤ j + r + d → ¬ Break w r j

-- The words `R D` and `D R` differ at the index `t` and at no smaller index.
private def Offset (R D : List α) (t : ℕ) : Prop :=
  t < R.length + D.length ∧ (R ++ D)[t]? ≠ (D ++ R)[t]? ∧
    ∀ j < t, (R ++ D)[j]? = (D ++ R)[j]?

-- The breaks of period `|R|` between `lo` and `hi` all lie in occurrences of `R D R`, whose starts
-- `anchor` describes. The distance between two starts is at least `2 (|R| + |D|)`.
private structure Layout (R D w : List α) (lo hi : ℕ) (anchor : ℕ → Prop) : Prop where
  window : ∀ i, anchor i → At w i (R ++ D ++ R)
  cover : ∀ j, lo ≤ j → j < hi → Break w R.length j →
    ∃ i, anchor i ∧ i ≤ j ∧ j < i + R.length + D.length
  apart : ∀ i k, anchor i → anchor k → i < k → i + 2 * (R.length + D.length) ≤ k

variable {R D w s : List α} {lo hi i k t : ℕ} {anchor : ℕ → Prop}

-- If `R D ≠ D R`, then there is a first difference.
private theorem exists_offset (hne : R ++ D ≠ D ++ R) : ∃ t, Offset R D t := by
  classical
  have h : ∃ i, i < R.length + D.length ∧ (R ++ D)[i]? ≠ (D ++ R)[i]? := by
    by_contra! h
    apply hne
    apply List.ext_getElem?
    intro i
    by_cases hi : i < R.length + D.length
    · exact h i hi
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  obtain ⟨ht, hn⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ht, hn, fun i hi => ?_⟩
  by_contra he
  exact Nat.find_min h hi ⟨hi.trans ht, he⟩

-- The middle part of `a b c` occurs at the length of `a`.
private theorem At.of_append (a b c : List α) : At (a ++ b ++ c) a.length b := by
  refine ⟨by simp, fun j hj => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

-- Breaks inside an occurrence of `s` are the breaks of `s`.
private theorem At.break_iff (h : At w k s) {i r : ℕ} (hi : i + r < s.length) :
    Break w r (k + i) ↔ Break s r i := by
  have hs := h.1
  simp only [Break, Nat.add_assoc, h.2 i (by omega), h.2 _ hi,
    show k + (i + r) < w.length by omega, hi, true_and]

-- The same for first breaks, if they have enough room to the left.
private theorem At.first_iff (h : At w k s) {i r d : ℕ} (hl : r + d ≤ i) (hi : i + r < s.length) :
    First w r d (k + i) ↔ First s r d i := by
  rw [First, First, h.break_iff hi]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ha j hj he hb
    exact ha (k + j) (by omega) (by omega) ((h.break_iff (by omega : j + r < s.length)).mpr hb)
  · intro ha j hj he hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    exact ha n (by omega) (by omega) ((h.break_iff (by omega : n + r < s.length)).mp hb)

-- The breaks inside an occurrence of `R D R` are the differences between `R D` and `D R`.
private theorem window_break (h : At w k (R ++ D ++ R)) {j : ℕ}
    (hj : j < R.length + D.length) :
    Break w R.length (k + j) ↔ (R ++ D)[j]? ≠ (D ++ R)[j]? := by
  rw [h.break_iff (by simp; omega : j + R.length < (R ++ D ++ R).length), Break]
  have h₁ : j < (R ++ D).length := by simpa
  have h₂ : (R ++ D ++ R)[j + R.length]? = (D ++ R)[j]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  rw [List.getElem?_append_left h₁, h₂, and_iff_right (by simp; omega)]

-- A start gives a first break at the distance of the first difference, if this break and the
-- `|R| + |D|` indices before it are in the range of the layout.
private theorem Layout.first_of_anchor (h : Layout R D w lo hi anchor) (hoff : Offset R D t)
    (ha : anchor i) (hl : lo + R.length + D.length ≤ i + t) (hu : i + t < hi) :
    First w R.length D.length (i + t) := by
  obtain ⟨ht, hne, hmin⟩ := hoff
  refine ⟨(window_break (h.window i ha) ht).mpr hne, fun j hj hlow hb => ?_⟩
  obtain ⟨k, hk, hkj, hjk⟩ := h.cover j (by omega) (by omega) hb
  have eq : i = k := by
    rcases lt_trichotomy i k with hlt | h | hlt
    · have := h.apart _ _ ha hk hlt; omega
    · exact h
    · have := h.apart _ _ hk ha hlt; omega
  subst k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  exact ((window_break (h.window i ha) (by omega : m < R.length + D.length)).mp hb)
    (hmin m (by omega))

-- Let `t` be the first difference. Every first break in the range of the layout has the distance
-- `t` from a start.
private theorem Layout.anchor_of_first (h : Layout R D w lo hi anchor) (hoff : Offset R D t)
    (hf : First w R.length D.length i) (hl : lo ≤ i) (hu : i < hi) :
    ∃ k, anchor k ∧ i = k + t := by
  obtain ⟨ht, hne, hmin⟩ := hoff
  obtain ⟨k, hk, hki, hik⟩ := h.cover i hl hu hf.1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hki
  refine ⟨k, hk, ?_⟩
  rcases lt_trichotomy j t with hlt | he | hlt
  · exact (((window_break (h.window _ hk) (hlt.trans ht)).mp hf.1) (hmin _ hlt)).elim
  · rw [he]
  · exact (hf.2 (k + t) (by omega) (by omega) ((window_break (h.window _ hk) ht).mpr hne)).elim

-- Let `R D ≠ D R`, and let one word occur in two layouts for `R` and `D`. Then a start in the first
-- layout is a start in the second at the same place of the common word, if it has enough room.
private theorem anchor_match {w' : List α} {lo' hi' k' : ℕ} {anchor' : ℕ → Prop}
    (h : Layout R D w lo hi anchor) (h' : Layout R D w' lo' hi' anchor') (hoff : Offset R D t)
    (hs : At w k s) (hs' : At w' k' s) (ha : anchor (k + i))
    (hl : lo + R.length + D.length ≤ k + i + t) (hu : k + i + t < hi)
    (hl' : lo' ≤ k' + i + t) (hu' : k' + i + t < hi')
    (hloc : R.length + D.length ≤ i + t) (hbound : i + t + R.length < s.length) :
    anchor' (k' + i) := by
  have hw := h.first_of_anchor hoff ha hl hu
  rw [Nat.add_assoc] at hw
  have hf := (hs'.first_iff hloc hbound).mpr ((hs.first_iff hloc hbound).mp hw)
  obtain ⟨n, hn, he⟩ := h'.anchor_of_first hoff hf (by omega) (by omega)
  rwa [show k' + i = n by omega]

-- The word `Rⁿ`.
def run (R : List α) (n : ℕ) := (List.replicate n R).flatten

theorem run_length (R : List α) (n : ℕ) : (run R n).length = n * R.length := by
  simp [run, List.length_flatten]

private theorem run_add (R : List α) (n m : ℕ) : run R (n + m) = run R n ++ run R m := by
  rw [run, List.replicate_add, List.flatten_append]
  rfl

private theorem run_one (R : List α) : run R 1 = R := by simp [run]

-- The word `Rⁿ` has no breaks.
private theorem run_periodic (R : List α) (n : ℕ) {j : ℕ}
    (hj : j + R.length < (run R n).length) : ¬ Break (run R n) R.length j := by
  intro h
  have hx := run_add R 1 n
  rw [run_one, Nat.add_comm] at hx
  have hy := run_add R n 1
  rw [run_one] at hy
  have hh := congrArg (fun l => l[j + R.length]?) (hx.symm.trans hy)
  simp only [List.getElem?_append_right (by omega : R.length ≤ j + R.length),
    Nat.add_sub_cancel, List.getElem?_append_left hj] at hh
  exact h.2 hh

private theorem At.nested {u : List α} (h : At w k s) (h' : At s i u) :
    At w (k + i) u := by
  have := h.1
  have := h'.1
  refine ⟨by omega, fun j hj => ?_⟩
  rw [Nat.add_assoc, h.2 _ (by omega), h'.2 _ hj]

-- The word `Rⁿ¹ D Rⁿ² D ⋯ D Rⁿᵏ`.
def blockWord (R D : List α) : List ℕ → List α
  | [] => []
  | [n] => run R n
  | n :: m :: l => run R n ++ D ++ blockWord R D (m :: l)

-- For each `D` in a block word, the index one `R` to its left, if the run before this `D` is at
-- least as long as `R`. Here `r` and `d` are the lengths of `R` and `D`. If all exponents are
-- positive, these are starts of occurrences of `R D R`.
def starts (r d : ℕ) : List ℕ → ℕ → Prop
  | [], _ => False
  | [_], _ => False
  | n :: m :: l, i => i + r = n * r ∨ ∃ j, starts r d (m :: l) j ∧ i = n * r + d + j

-- The first start is the start of an occurrence of `R D R`, if the first two exponents are
-- positive.
private theorem window_first (R D : List α) (n m : ℕ) (l : List ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {i : ℕ} (hi : i + R.length = n * R.length) :
    At (blockWord R D (n :: m :: l)) i (R ++ D ++ R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  have ee : i = (run R n).length := by
    rw [run_length]
    rw [Nat.add_mul, Nat.one_mul] at hi
    omega
  have he : ∃ u, blockWord R D ((1 + m) :: l) = R ++ u := by
    cases l with
    | nil => exact ⟨run R m, by rw [blockWord, run_add, run_one]⟩
    | cons a l =>
      refine ⟨run R m ++ D ++ blockWord R D (a :: l), ?_⟩
      rw [blockWord, run_add, run_one]
      simp [List.append_assoc]
  obtain ⟨u, hu⟩ := he
  rw [blockWord, add_comm 1 n, run_add, run_one, hu, ee]
  simpa only [List.append_assoc] using At.of_append (run R n) (R ++ D ++ R) u

-- If all exponents are positive, then every start is the start of an occurrence of `R D R`.
private theorem window_all (R D : List α) (l : List ℕ) (h : ∀ n ∈ l, 1 ≤ n) :
    ∀ i, starts R.length D.length l i → At (blockWord R D l) i (R ++ D ++ R) := by
  induction l with
  | nil => simp [starts]
  | cons n l ih =>
    cases l with
    | nil => simp [starts]
    | cons m l =>
      intro i hi
      rcases hi with hi | ⟨j, hj, rfl⟩
      · exact window_first R D n m l (h _ (by simp)) (h _ (by simp)) hi
      · have h₁ := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)) _ hj
        have h₂ := At.of_append (run R n ++ D) (blockWord R D (m :: l)) []
        simpa only [blockWord, List.length_append, run_length, List.append_nil] using h₂.nested h₁

-- If all exponents are positive, then every break is near some start.
private theorem break_cover (R D : List α) (l : List ℕ) (h : ∀ n ∈ l, 1 ≤ n) :
    ∀ j, Break (blockWord R D l) R.length j →
      ∃ i, starts R.length D.length l i ∧ i ≤ j ∧ j < i + R.length + D.length := by
  induction l with
  | nil => simp [blockWord, Break]
  | cons n l ih =>
    intro j hj
    cases l with
    | nil => exact (run_periodic R n hj.1 hj).elim
    | cons m l =>
      let r := R.length
      let d := D.length
      have hn : r ≤ n * r := Nat.le_mul_of_pos_left _ (h _ List.mem_cons_self)
      have hlen := hj.1
      rw [blockWord, List.length_append, List.length_append, run_length] at hlen
      by_cases hb : j + r < n * r
      · have hpre : At (blockWord R D (n :: m :: l)) 0 (run R n) := by
          rw [blockWord, List.append_assoc]
          simpa using At.of_append [] (run R n) (D ++ blockWord R D (m :: l))
        have hl : j + R.length < (run R n).length := by rw [run_length]; exact hb
        apply False.elim
        apply run_periodic R n hl
        exact (hpre.break_iff hl).mp (by simpa using hj)
      by_cases he : j < n * r + d
      · refine ⟨n * r - r, Or.inl (Nat.sub_add_cancel hn), by omega, ?_⟩
        change j < n * r - r + r + d
        omega
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      have hx := At.of_append (run R n ++ D) (blockWord R D (m :: l)) []
      rw [List.append_nil, List.length_append, run_length] at hx
      rw [blockWord] at hj
      have ha := (hx.break_iff (by unfold r d at *; omega : a + R.length <
        (blockWord R D (m :: l)).length)).mp hj
      obtain ⟨i, hi, hia, hai⟩ := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)) _ ha
      refine ⟨n * r + d + i, Or.inr ⟨i, hi, rfl⟩, by omega, ?_⟩
      unfold r d
      omega

-- Starts are far apart if the runs are long.
private theorem starts_apart (r d : ℕ) (l : List ℕ) (h : ∀ n ∈ l, 2 * (r + d) ≤ n * r) :
    ∀ i k, starts r d l i → starts r d l k → i < k → i + 2 * (r + d) ≤ k := by
  have hl (m : ℕ) (l : List ℕ) (hm : 2 * (r + d) ≤ m * r) (i : ℕ)
      (hi : starts r d (m :: l) i) : 2 * (r + d) ≤ i + r := by
    cases l with
    | nil => exact False.elim hi
    | cons a l =>
      rcases hi with h | ⟨j, _, h⟩ <;> omega
  induction l with
  | nil => simp [starts]
  | cons n l ih =>
    cases l with
    | nil => simp [starts]
    | cons m l =>
      intro i k hi hk hik
      rcases hi with hi | ⟨j, hj, rfl⟩ <;> rcases hk with hk | ⟨u, hu, rfl⟩
      · omega
      · have := hl m l (h _ (by simp)) u hu
        omega
      · omega
      · have := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) j u hj hu (by omega)
        omega

-- A block word with long runs is a layout.
private theorem block_layout (R D : List α) (l : List ℕ) (h : ∀ n ∈ l, 1 ≤ n)
    (hs : ∀ n ∈ l, 2 * (R.length + D.length) ≤ n * R.length) :
    Layout R D (blockWord R D l) 0 (blockWord R D l).length (starts R.length D.length l) :=
  ⟨window_all R D l h, fun j _ _ => break_cover R D l h j, starts_apart _ _ _ hs⟩

-- An occurrence inside an occurrence of `s` is an occurrence in `s`.
private theorem At.cancel {u : List α} (h : At w k s) (h' : At w (k + i) u)
    (hi : i + u.length ≤ s.length) : At s i u := by
  refine ⟨hi, fun j hj => ?_⟩
  rw [← h.2 _ (by omega), ← Nat.add_assoc, h'.2 j hj]

-- An occurrence cuts the word in three parts.
private theorem At.factor (h : At w i s) : ∃ a b, a.length = i ∧ w = a ++ s ++ b := by
  have hs : (w.drop i).take s.length = s := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < s.length
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, h.2 _ hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have hle := h.1
  refine ⟨w.take i, (w.drop i).drop s.length, by simp; omega, ?_⟩
  calc
    w = w.take i ++ ((w.drop i).take s.length ++ (w.drop i).drop s.length) := by simp
    _ = _ := by rw [hs, List.append_assoc]

-- If letters are added at both ends, then the shifted starts give a layout on the range where a
-- letter and the letter one period later both lie in the old word.
private theorem Layout.pad (h : Layout R D w 0 w.length anchor) (a b : List α) :
    Layout R D (a ++ w ++ b) a.length (a.length + w.length - R.length)
      (fun i => ∃ j, anchor j ∧ i = a.length + j) := by
  have hw := At.of_append a w b
  constructor
  · rintro _ ⟨j, hj, rfl⟩
    exact hw.nested (h.window _ hj)
  · intro j hj hu hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hb' := (hw.break_iff (by omega : j + R.length < w.length)).mp hb
    obtain ⟨i, hi, h₁, h₂⟩ := h.cover j (Nat.zero_le _) (by omega) hb'
    exact ⟨a.length + i, ⟨i, hi, rfl⟩, by omega, by omega⟩
  · rintro _ _ ⟨i, hi, rfl⟩ ⟨k, hk, rfl⟩ hlt
    have := h.apart i k hi hk (by omega)
    omega

-- If all exponents are positive, `|Rⁿ| + |R| + |D| ≤ M` for every run `Rⁿ`, and `j + M` is an index
-- of the word, then some start lies between `j` and `j + M`.
private theorem near_start (R D : List α) {l : List ℕ} {M : ℕ}
    (h : ∀ n ∈ l, 1 ≤ n ∧ n * R.length + R.length + D.length ≤ M) :
    ∀ j, j + M < (blockWord R D l).length →
      ∃ i, starts R.length D.length l i ∧ j ≤ i ∧ i ≤ j + M := by
  induction l with
  | nil => simp [blockWord]
  | cons n l ih =>
    have hn := h n List.mem_cons_self
    have hn' : R.length ≤ n * R.length := Nat.le_mul_of_pos_left _ hn.1
    intro j hj
    cases l with
    | nil => rw [blockWord, run_length] at hj; omega
    | cons m l =>
      rw [blockWord, List.length_append, List.length_append, run_length] at hj
      by_cases he : j + R.length ≤ n * R.length
      · exact ⟨n * R.length - R.length, Or.inl (by omega), by omega, by omega⟩
      by_cases hu : n * R.length + D.length ≤ j
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hu
        obtain ⟨i, hi, hl, hr⟩ := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)) j (by omega)
        exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by omega, by omega⟩
      have hm := h m (by simp)
      have hm' : R.length ≤ m * R.length := Nat.le_mul_of_pos_left _ hm.1
      cases l with
      | nil => rw [blockWord, run_length] at hj; omega
      | cons a l =>
        exact ⟨_, Or.inr ⟨m * R.length - R.length, Or.inl (by omega), rfl⟩, by omega, by omega⟩

-- A block word with a short word added at each end, and with runs that are long compared with `R`
-- and `D` but bounded by `M`.
structure Code (R D : List α) (M : ℕ) where
  pre : List α
  post : List α
  runs : List ℕ
  left : pre.length ≤ M
  right : post.length ≤ M
  radius : R.length + D.length ≤ M
  bounds : ∀ n ∈ runs, 1 ≤ n ∧ 2 * (R.length + D.length) ≤ n * R.length ∧
    n * R.length + R.length + D.length ≤ M

namespace Code

variable {M : ℕ} (C : Code R D M)

-- The whole word.
def raw := C.pre ++ blockWord R D C.runs ++ C.post

-- The start of an occurrence of `R D R` around some `D`, as an index of the whole word.
def Anchor (n : ℕ) := ∃ j, starts R.length D.length C.runs j ∧ n = C.pre.length + j

private theorem layout : Layout R D C.raw C.pre.length
    (C.pre.length + (blockWord R D C.runs).length - R.length) C.Anchor :=
  (block_layout R D _ (fun n hn => (C.bounds n hn).1)
    (fun n hn => (C.bounds n hn).2.1)).pad C.pre C.post

-- Every stretch of length `M` away from the ends contains an anchor.
private theorem locate {j : ℕ} (hl : M ≤ j) (hr : j + 2 * M < C.raw.length) :
    ∃ i, C.Anchor i ∧ j ≤ i ∧ i ≤ j + M := by
  have h₀ := C.left
  have h₁ := C.right
  rw [raw, List.length_append, List.length_append] at hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show C.pre.length ≤ j by omega)
  obtain ⟨i, hi, hj, hm⟩ := near_start R D (l := C.runs) (M := M)
    (fun n hn => ⟨(C.bounds n hn).1, (C.bounds n hn).2.2⟩) j (by omega)
  exact ⟨C.pre.length + i, ⟨i, hi, rfl⟩, by omega, by omega⟩

-- **Common anchors.** Let `R D ≠ D R`. A word of length at least `12 M + 1` that occurs in one code
-- has two indices, near its ends, which are anchors wherever this word occurs in a code for the
-- same `R`, `D` and `M`.
theorem common {s : List α} (hne : R ++ D ≠ D ++ R) (h : At C.raw k s)
    (hlen : 12 * M + 1 ≤ s.length) :
    ∃ i j : ℕ, 2 * M ≤ i ∧ i ≤ 3 * M ∧ i < j ∧ j + 3 * M ≤ s.length ∧
      s.length ≤ j + 4 * M ∧ ∀ C' : Code R D M, ∀ k', At C'.raw k' s →
        C'.Anchor (k' + i) ∧ C'.Anchor (k' + j) := by
  obtain ⟨t, ht⟩ := exists_offset hne
  have hrad := C.radius
  have ht' := ht.1
  have hk := h.1
  have hpos : 0 < M := by omega
  obtain ⟨i, hi, hli, hui⟩ := C.locate (j := k + 2 * M) (by omega) (by omega)
  obtain ⟨j, hj, hlj, huj⟩ := C.locate (j := k + s.length - 4 * M) (by omega) (by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  refine ⟨i, j, by omega, by omega, by omega, by omega, by omega, fun C' k' h' => ?_⟩
  have hk' := h'.1
  have hpre := C.left
  have hpre' := C'.left
  have hend := C.right
  have hend' := C'.right
  rw [raw, List.length_append, List.length_append] at hk hk'
  constructor
  · exact anchor_match C.layout C'.layout ht h h' hi (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · exact anchor_match C.layout C'.layout ht h h' hj (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

end Code

-- An occurrence stays when letters are added on the right.
private theorem At.lift_right (h : At w i s) (a : List α) : At (w ++ a) i s := by
  have := h.1
  refine ⟨by rw [List.length_append]; omega, fun j hj => ?_⟩
  rw [List.getElem?_append_left (by omega), h.2 j hj]

-- An occurrence moves when letters are added on the left.
private theorem At.lift_left (h : At w i s) (a : List α) : At (a ++ w) (a.length + i) s := by
  have := h.1
  refine ⟨by rw [List.length_append]; omega, fun j hj => ?_⟩
  rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h.2 j hj]

-- The word at an index is determined by its length.
private theorem At.unique {s' : List α} (h : At w i s) (h' : At w i s')
    (hl : s.length = s'.length) : s = s' := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < s.length
  · exact (h.2 _ hj).symm.trans (h'.2 _ (hj.trans_eq hl))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

-- Inside `Rⁿ` there is an occurrence of `R` after each index, unless the end is close.
private theorem near_run (R : List α) (n j : ℕ) (h : j + 2 * R.length ≤ n * R.length)
    (hr : 0 < R.length) : ∃ i, j ≤ i ∧ i ≤ j + R.length ∧ At (run R n) i R := by
  induction n generalizing j with
  | zero => simp at h; omega
  | succ n ih =>
    rw [Nat.succ_mul n R.length] at h
    rw [Nat.add_comm n 1, run_add, run_one]
    by_cases hj : j = 0
    · exact ⟨0, by omega, by omega, by simpa using At.of_append [] R (run R n)⟩
    by_cases hi : R.length ≤ j
    · obtain ⟨i, hi, h₁, h₂⟩ := ih (j - R.length) (by omega)
      exact ⟨_, by omega, by omega, h₂.lift_left R⟩
    · have hn : 0 < n := by by_contra! h₀; rw [show n = 0 by omega, Nat.zero_mul] at h; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [run_add, run_one]
      refine ⟨R.length, by omega, by omega, ?_⟩
      simpa only [List.append_assoc] using At.of_append R R (run R m)

-- If `R` is nonempty and every run has at least two copies of `R`, then every stretch of length
-- `4 |R| + |D|` of the block word contains an occurrence of `R`.
private theorem block_inside (R D : List α) (l : List ℕ) (hr : 0 < R.length)
    (hb : ∀ n ∈ l, 2 * R.length ≤ n * R.length) (j : ℕ)
    (hj : j + 4 * R.length + D.length ≤ (blockWord R D l).length) :
    ∃ i, j ≤ i ∧ i + R.length ≤ j + 4 * R.length + D.length ∧ At (blockWord R D l) i R := by
  induction l generalizing j with
  | nil => simp [blockWord] at hj; omega
  | cons n l ih =>
    by_cases h : j + 2 * R.length ≤ n * R.length
    · obtain ⟨i, h₁, h₂, hi⟩ := near_run R n j h hr
      refine ⟨i, h₁, by omega, ?_⟩
      cases l with
      | nil => exact hi
      | cons m t => rw [blockWord]; exact (hi.lift_right D).lift_right _
    cases l with
    | nil => rw [blockWord, run_length] at hj; omega
    | cons m l =>
      rw [blockWord, List.length_append, List.length_append, run_length] at hj
      rw [blockWord]
      by_cases he : n * R.length + D.length ≤ j
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
        obtain ⟨i, h₁, h₂, hi⟩ := ih (fun t ht => hb _ (List.mem_cons_of_mem _ ht)) j (by omega)
        have hx := hi.lift_left (run R n ++ D)
        rw [List.length_append, run_length] at hx
        exact ⟨_, by omega, by omega, hx⟩
      · obtain ⟨i, h₁, h₂, hi⟩ := near_run R m 0 (by simpa using hb m (by simp)) hr
        have hs : At (blockWord R D (m :: l)) i R := by
          cases l with
          | nil => exact hi
          | cons k l => rw [blockWord]; exact (hi.lift_right D).lift_right _
        have hx := hs.lift_left (run R n ++ D)
        rw [List.length_append, run_length] at hx
        exact ⟨_, by omega, by omega, hx⟩

-- Directly before every start there is an occurrence of `Rⁿ`, if every run has at least `n + 1`
-- copies of `R`.
private theorem before_start (R D : List α) (l : List ℕ) {n i : ℕ}
    (hb : ∀ t ∈ l, n + 1 ≤ t) (hi : starts R.length D.length l i) :
    ∃ j, j + n * R.length = i ∧ At (blockWord R D l) j (run R n) := by
  induction l generalizing i with
  | nil => exact False.elim hi
  | cons t l ih =>
    cases l with
    | nil => exact False.elim hi
    | cons u l =>
      rw [blockWord]
      rcases hi with hi | ⟨j, hj, rfl⟩
      · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (hb t List.mem_cons_self)
        rw [hv, Nat.add_mul, Nat.succ_mul] at hi
        rw [hv, Nat.add_comm (n + 1), run_add, run_add, run_one]
        refine ⟨(run R v).length, by rw [run_length]; omega, ?_⟩
        have ho := At.of_append (run R v) (run R n) R
        rw [List.append_assoc] at ho
        have ho := ho.lift_right D
        exact ho.lift_right _
      · obtain ⟨k, hk, ha⟩ := ih (fun w hw => hb _ (List.mem_cons_of_mem _ hw)) hj
        have hu := ha.lift_left (run R t ++ D)
        rw [List.length_append, run_length] at hu
        exact ⟨_, by omega, hu⟩

-- A subword of `Rⁿ` of the length of `R` is a rotation of `R`.
private theorem run_rotation (R : List α) (n : ℕ) {i : ℕ} (h : At (run R n) i s)
    (hl : s.length = R.length) (hr : 0 < R.length) :
    ∃ a b, R = a ++ b ∧ s = b ++ a := by
  induction n generalizing i with
  | zero =>
    have hz := h.1
    rw [run_length, Nat.zero_mul] at hz
    omega
  | succ n ih =>
    rw [Nat.add_comm, run_add, run_one] at h
    by_cases hi : R.length ≤ i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hlen := h.1
      rw [List.length_append] at hlen
      have hc := At.of_append R (run R n) []
      rw [List.append_nil] at hc
      exact ih (hc.cancel h (by omega))
    let a := R.take i
    let b := R.drop i
    have ha : a.length = i := by simp [a]; omega
    have he : R = a ++ b := (List.take_append_drop _ _).symm
    have hlen : s.length = (b ++ a).length := by simp [hl, a, b]; omega
    refine ⟨a, b, he, ?_⟩
    cases n with
    | zero =>
      have hi' := h.1
      simp [run] at hi'
      have hi0 : i = 0 := by omega
      rw [show b ++ a = R by simp [a, b, hi0]]
      exact h.unique (by simpa [run, hi0] using At.of_append [] R []) hl
    | succ m =>
      rw [Nat.add_comm m 1, run_add, run_one] at h
      apply h.unique _ hlen
      have hx := At.of_append a (b ++ a) (b ++ run R m)
      rw [ha] at hx
      have h₁ : R ++ (R ++ run R m) = a ++ (b ++ a) ++ (b ++ run R m) := by
        conv => lhs; lhs; rw [he]
        conv => lhs; rhs; lhs; rw [he]
        simp [List.append_assoc]
      rw [h₁]
      exact hx

/-! ### Inverted occurrences -/

section Inversion

open FreeGroup

variable {β : Type} {A D w s : List (β × Bool)}

-- An occurrence in the inverse word.
private theorem At.inv (h : At w i s) :
    At (invRev w) (w.length - (i + s.length)) (invRev s) := by
  obtain ⟨a, b, rfl, rfl⟩ := h.factor
  rw [List.length_append, List.length_append, Nat.add_sub_cancel_left, invRev_append, invRev_append,
    ← List.append_assoc, ← invRev_length (L₁ := b)]
  exact At.of_append _ _ _

-- The inverse of `A` does not occur in a power of `A`, unless `A` has trivial value.
private theorem not_inverse_run (hn : mk A ≠ 1) (n i : ℕ) : ¬ At (run A n) i (invRev A) := by
  intro h
  have hr : 0 < A.length := List.length_pos_iff.mpr (fun ha => hn (by rw [ha]; rfl))
  obtain ⟨a, b, ha, hb⟩ := run_rotation A n h invRev_length hr
  have hc : (mk b) * mk A * (mk b)⁻¹ = (mk A)⁻¹ := by
    rw [inv_mk (L := A), hb, ha, ← mul_mk, ← mul_mk]
    simp only [← mul_assoc, mul_inv_cancel_right]
  have hcom := commute_of_commute_conj hn (g := mk b)
    (by rw [hc]; exact (Commute.refl _).inv_left)
  rw [hcom.eq, mul_inv_cancel_right] at hc
  have hs : (mk A) ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hc
  exact hn (HasUniqueRoots.pow_left_injective (by decide : 2 ≠ 0) (hs.trans (one_pow _).symm))

-- **No inverted occurrences.** Let `A` have a nontrivial value, and let the runs of the first code
-- be long. Then a word of length at least `12 M + 1` that occurs in the first code does not occur
-- inverted in a code for the same `A`, `D` and `M`.
theorem Code.no_inverse {M n : ℕ} (C C' : Code A D M) (hn : FreeGroup.mk A ≠ 1)
    (hsize : 4 * A.length + D.length ≤ n * A.length)
    (hmin : ∀ t ∈ C.runs, n + 1 ≤ t)
    (hs : At C.raw i s) (hs' : At C'.raw k (invRev s)) (hlen : 12 * M + 1 ≤ s.length) :
    False := by
  have hr : 0 < A.length := List.length_pos_iff.mpr (fun ha => hn (by rw [ha]; rfl))
  have hm := C.radius
  have hw := hs.1
  obtain ⟨u, ⟨j, hj, rfl⟩, h₁, h₂⟩ := C.locate (j := i + 4 * M) (by omega) (by omega)
  obtain ⟨b, hb, hb'⟩ := before_start A D _ hmin hj
  have hm' : n * A.length ≤ M := by
    cases hruns : C.runs with
    | nil => rw [hruns] at hj; exact False.elim hj
    | cons t l =>
      have hmem : t ∈ C.runs := by rw [hruns]; simp
      have := (C.bounds _ hmem).2.2
      have := Nat.mul_le_mul_right A.length (hmin _ hmem)
      rw [Nat.succ_mul] at this
      omega
  have hpre := (hb'.lift_left C.pre).lift_right C.post
  obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le (show i ≤ C.pre.length + b by omega)
  change At C.raw (C.pre.length + b) _ at hpre
  rw [hj'] at hpre
  have hz := hs.cancel hpre (by rw [run_length]; omega)
  have hi' := hs'.nested hz.inv
  have hl := hs'.1
  rw [invRev_length, raw, List.length_append, List.length_append] at hl
  have := C'.left
  have := C'.right
  rw [run_length] at hi'
  let po := k + (s.length - (j + n * A.length))
  have hpo : C'.pre.length ≤ po := by unfold po; omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpo
  change At C'.raw po _ at hi'
  rw [ht] at hi'
  have hraw := At.of_append C'.pre (blockWord A D C'.runs) C'.post
  have hu : At (blockWord A D C'.runs) t (invRev (run A n)) := by
    apply hraw.cancel hi'
    rw [invRev_length, run_length]
    unfold po at ht
    omega
  have h₃ : t + 4 * A.length + D.length ≤ (blockWord A D C'.runs).length := by
    have := hu.1
    rw [invRev_length, run_length] at this
    omega
  obtain ⟨m, htm, hmt, hh⟩ := block_inside A D C'.runs hr
    (fun v hv => by have := (C'.bounds _ hv).2.1; omega) t h₃
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htm
  have hx := (hu.cancel hh (by rw [invRev_length, run_length]; omega)).inv
  rw [invRev_invRev] at hx
  exact not_inverse_run hn n _ hx

end Inversion

/-! ### Words with long runs of one letter -/

section Decoding

-- The word `0ᵖ 1`, with one more `0` if `b` is true.
def piece (p : ℕ) (b : Bool) : List (Fin 2) :=
  List.replicate p 0 ++ [1] ++ (bif b then [0] else [])

-- A nonempty concatenation of words `0ᵖ 1` and `0ᵖ 1 0`.
def Blocks (p : ℕ) (u : List (Fin 2)) := ∃ l : List Bool, l ≠ [] ∧ u = l.flatMap (piece p)

-- Such words are closed under concatenation.
private theorem Blocks.append {p : ℕ} {u v : List (Fin 2)} (hu : Blocks p u) (hv : Blocks p v) :
    Blocks p (u ++ v) := by
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨m, hm, rfl⟩ := hv
  exact ⟨l ++ m, by simp [hl], by simp⟩

-- They are closed under `v ↦ uᵐ v`.
theorem Blocks.shear {p : ℕ} {u v : List (Fin 2)} (hu : Blocks p u) (hv : Blocks p v) (m : ℕ) :
    Blocks p ((List.replicate m u).flatten ++ v) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, List.append_assoc]; exact hu.append ih

-- The word `0ᵖ 1` satisfies `Blocks p`.
theorem blocks_right (p : ℕ) : Blocks p (List.replicate p 0 ++ [1]) := by
  exact ⟨[false], by simp, by simp [piece]⟩

-- The word `(0ᵖ 1)ᵐ 0` satisfies `Blocks p` for `m > 0`.
theorem blocks_left (p m : ℕ) (hm : 0 < m) :
    Blocks p ((List.replicate m (List.replicate p 0 ++ [1])).flatten ++ [0]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
  exact (blocks_right p).shear ⟨[true], by simp, by simp [piece]⟩ m

-- The block word of `0` and `0 1 0`.
def core (l : List ℕ) := blockWord ([0] : List (Fin 2)) [0, 1, 0] l

private theorem core_one (n : ℕ) : core [n] = List.replicate n 0 := by
  simp [core, blockWord, run]

private theorem core_cons (n m : ℕ) (l : List ℕ) :
    core (n :: m :: l) = List.replicate n 0 ++ [0, 1, 0] ++ core (m :: l) := by
  simp [core, blockWord, run]

-- The word `0 1`, with one more `0` if `b` is true.
def tailPiece (b : Bool) : List (Fin 2) := [0, 1] ++ (bif b then [0] else [])

-- A nonempty concatenation of words `piece (p + 2) b`, with one more `0` in front if `x` is true,
-- is a block word of `0` and `0 1 0` between short ends.
private theorem parse (p : ℕ) (l : List Bool) (hl : l ≠ []) (x : Bool) :
    ∃ ns : List ℕ, ∃ b : Bool, ns ≠ [] ∧ (∀ n ∈ ns, n = p ∨ n = p + 1) ∧
      (bif x then [0] else []) ++ l.flatMap (piece (p + 2)) =
        [0] ++ core ns ++ tailPiece b := by
  induction l generalizing x with
  | nil => exact (hl rfl).elim
  | cons t l ih =>
    let n := bif x then p + 1 else p
    have hn : n = p ∨ n = p + 1 := by cases x <;> simp [n]
    have hstart : (bif x then [0] else []) ++ List.replicate (p + 2) (0 : Fin 2) =
        [0] ++ List.replicate n 0 ++ [0] := by
      rw [List.append_assoc, ← List.replicate_succ']
      cases x <;> simp only [n, Bool.cond_true, Bool.cond_false, List.nil_append,
        List.singleton_append, List.replicate_succ]
    rw [List.flatMap_cons, piece, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      hstart]
    cases l with
    | nil =>
      refine ⟨[n], t, by simp, by simpa, ?_⟩
      simp [core_one, tailPiece, List.append_assoc]
    | cons y l =>
      obtain ⟨m, b, hm, hns, he⟩ := ih (List.cons_ne_nil _ _) t
      obtain ⟨m, ms, rfl⟩ := List.exists_cons_of_ne_nil hm
      refine ⟨n :: m :: ms, b, by simp, List.forall_mem_cons.mpr ⟨hn, hns⟩, ?_⟩
      rw [core_cons]
      simp only [List.append_assoc, he]
      simp

-- A nonempty concatenation of words `0ᵖ⁺² 1` and `0ᵖ⁺² 1 0` is a block word of `0` and `0 1 0`,
-- with runs of length `p` or `p + 1`, between short ends.
theorem Blocks.decompose {p : ℕ} {u : List (Fin 2)} (h : Blocks (p + 2) u) :
    ∃ ns : List ℕ, ∃ b : Bool, ns ≠ [] ∧ (∀ n ∈ ns, n = p ∨ n = p + 1) ∧
      u = [0] ++ core ns ++ tailPiece b := by
  obtain ⟨l, hl, rfl⟩ := h
  exact parse p l hl false

-- Let all exponents in `l` be at least two, and let `j` be a start in the block word of `R` and
-- `D`. Then there is a nonempty list `l'` of positive exponents whose block word of `R` and `D` has
-- length `j`, and `core l` starts with `core l'` followed by a `0`.
theorem decode_anchor (R D : List α) (l : List ℕ)
    (hn : ∀ n ∈ l, 2 ≤ n) {j : ℕ} (hj : starts R.length D.length l j) :
    ∃ l' : List ℕ, ∃ after : List (Fin 2),
      l' ≠ [] ∧ (∀ n ∈ l', 1 ≤ n) ∧ core l = core l' ++ 0 :: after ∧
      j = (blockWord R D l').length := by
  induction l generalizing j with
  | nil => exact False.elim hj
  | cons n l ih =>
    cases l with
    | nil => exact False.elim hj
    | cons m l =>
      have h₂ := hn _ List.mem_cons_self
      rw [core_cons]
      rcases hj with hj | ⟨k, hk, rfl⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        refine ⟨[n], [0, 1, 0] ++ core (m :: l), by simp, by simp; omega, ?_, ?_⟩
        · rw [core_one, List.replicate_succ']
          simp [List.append_assoc]
        · rw [blockWord, run_length]
          rw [Nat.succ_mul] at hj
          omega
      · obtain ⟨ns, after, hns, h₁, hcore, hlen⟩ := ih
          (fun w hw => hn _ (List.mem_cons_of_mem _ hw)) hk
        obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hns
        refine ⟨n :: a :: s, after, by simp, List.forall_mem_cons.mpr ⟨by omega, h₁⟩, ?_, ?_⟩
        · rw [core_cons, hcore, List.append_assoc]
          simp [List.append_assoc]
        · rw [blockWord, List.length_append, List.length_append, run_length, hlen]

end Decoding

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Markers
