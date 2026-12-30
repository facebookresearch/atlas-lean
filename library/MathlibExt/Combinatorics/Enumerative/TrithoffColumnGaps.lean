/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TribonacciWordDigits
public import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.AtTopBot.Basic
-- Use the Tribonacci increment, its shifted value and the first-column digit test.
import all MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber
-- Reuse the zero-padded digit bound for binary digit lists.
import all MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum

/-!
# Gaps in the first column of the Trithoff array

Appending a low zero to the numeral of $n$ gives the start of the image of letter $n$
under $a\mapsto ab$, $b\mapsto ac$, $c\mapsto a$. First-column entries are precisely the
second letters of the two-letter images. A gap of three skips a one-letter image, and its
row number can be read by counting the earlier $a$'s and $b$'s.

See [Chen et al., Proposition 11,
p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=16).
-/

namespace MetaMathlibExt.TrithoffGaps

open InfiniteWord trithoff_row_number_eq

private abbrev W := tribonacciWord
private abbrev atA (n : ℕ) := W n = .a
private abbrev atB (n : ℕ) := W n = .b
private abbrev atC (n : ℕ) := W n = .c
private abbrev nonA (n : ℕ) := W n ≠ .a
private abbrev nonC (n : ℕ) := W n ≠ .c

private lemma valid_inc (w : List ℕ) (h : Valid w) : Valid (inc w) := by
  induction w with
  | nil => exact ⟨by simp [inc], by decide⟩
  | cons d w ih =>
    have hw := (valid_cons d w).mp h
    rw [inc]; split
    · rename_i ht; exact (valid_cons ..).mpr ⟨hw.1, le_rfl, fun _ => ht.2⟩
    · exact (valid_cons ..).mpr ⟨ih hw.1, by decide, by simp⟩

private def digits : ℕ → List ℕ
  | 0 => []
  | n + 1 => inc (digits n)

private lemma valid_digits (n : ℕ) : Valid (digits n) := by
  induction n with
  | zero => simp [digits, Valid]
  | succ n ih => exact valid_inc _ ih

private lemma val_digits (n : ℕ) : value (digits n) 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (value_inc_zero _ (valid_digits n)).trans (congrArg (· + 1) ih)

private lemma read_digits {w : List ℕ} (h : Valid w) : W (value w 0) =
    if w.getD 0 0 = 0 then .a else if w.getD 1 0 = 0 then .b else .c :=
  tribonacciWord_eq_of_isTribonacciRepr _ w ⟨h.1, h.2, rfl⟩

private lemma first_column : column = nonA := by
  funext n; apply propext
  have hd := read_digits (valid_digits n)
  have hc := column_iff (digits n) (valid_digits n)
  rw [val_digits] at hd hc
  rw [hc]; unfold nonA; rw [hd]
  have := digit_bound _ (valid_digits n).1 0
  split_ifs <;> simp_all [-List.getD_eq_getElem?_getD] <;> omega

private def start (n : ℕ) := value (digits n) 1

private lemma classify (n : ℕ) :
    (atA n ↔ (digits n).getD 0 0 = 0) ∧ (nonC n ↔ free (digits n) = true) := by
  have hd := read_digits (valid_digits n); rw [val_digits] at hd
  have h₀ := digit_bound _ (valid_digits n).1 0
  have h₁ := digit_bound _ (valid_digits n).1 1
  unfold atA nonC; rw [hd]; unfold free
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₀ with h | h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h' | h' <;> rw [h, h'] <;> decide

private lemma length_image (n : ℕ) : start (n + 1) = start n + (if nonC n then 2 else 1) := by
  change value (inc (digits n)) 1 = _
  rw [value_inc _ (valid_digits n), start]; simp only [(classify n).2]
  congr 1; unfold gap
  by_cases h : (digits n).getD 0 0 = 0
  · simp only [free, h, ite_true]; rfl
  · cases free (digits n) <;> simp only [h, ite_false, Bool.false_eq_true, ite_true] <;> rfl

private lemma head_image (n : ℕ) : atA (start n) := by
  let w := digits n
  have hv : Valid (0 :: w) := (valid_cons ..).mpr ⟨valid_digits n, by decide, by simp⟩
  have h := read_digits hv
  simpa [atA, start, value_cons, w] using h

private lemma second_image {n : ℕ} (h : nonC n) :
    W (start n + 1) = if atA n then .b else .c := by
  let w := digits n
  have hv : Valid (1 :: w) := (valid_cons ..).mpr
    ⟨valid_digits n, le_rfl, fun _ => (classify n).2.mp h⟩
  have eq := read_digits hv
  rw [value_cons] at eq
  change W (1 * 1 + value w 1) = _ at eq
  simpa [start, w, (classify n).1, Nat.add_comm] using eq

private lemma start_mono : StrictMono start := strictMono_nat_of_lt_succ fun n => by
  rw [length_image]; split <;> omega

-- Prefix counts at each image boundary. Every image supplies one a; only images of
-- a supply b's, and only images of b supply c's.
private lemma counts (n : ℕ) : Nat.count atA (start n) = n ∧
    Nat.count atB (start n) = Nat.count atA n ∧ Nat.count atC (start n) = Nat.count atB n ∧
    Nat.count nonA (start n) = Nat.count nonC n ∧
    Nat.count nonC (start n) = n + Nat.count atA n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨ha, hb, hc, hu, hv⟩ := ih
    have hfirst : W (start n) = .a := head_image n
    rw [length_image]
    rcases (show W n = .a ∨ W n = .b ∨ W n = .c by cases W n <;> simp) with e | e | e
    · have h2 := second_image (n := n) (by simp [nonC, e])
      simp only [atA, e, ite_true] at h2
      simp [nonC, nonA, atA, atB, atC, e, Nat.count_succ, hfirst, h2] at ha hb hc hu hv ⊢
      omega
    · have h2 := second_image (n := n) (by simp [nonC, e])
      simp only [atA, e, reduceCtorEq, ite_false] at h2
      simp [nonC, nonA, atA, atB, atC, e, Nat.count_succ, hfirst, h2] at ha hb hc hu hv ⊢
      omega
    · simp [nonC, nonA, atA, atB, atC, e, Nat.count_succ, hfirst] at ha hb hc hu hv ⊢
      omega

private abbrev posB (k : ℕ) := start (start k) + 1
private abbrev posC (k : ℕ) := start (posB k) + 1

private lemma letterB (k : ℕ) : atB (posB k) := by
  have ha : W (start k) = .a := head_image k
  simpa [atA, ha] using second_image (n := start k) (by simp [nonC, ha])

private lemma letterC (k : ℕ) : atC (posC k) := by
  have hb : W (posB k) = .b := letterB k
  simpa [atA, hb] using second_image (n := posB k) (by simp [nonC, hb])

private lemma countB (k : ℕ) : Nat.count atB (posB k) = k := by
  rw [posB, Nat.count_succ, (counts _).2.1, (counts k).1]
  simp [atB, show W (start (start k)) = .a from head_image _]

private lemma countC (k : ℕ) : Nat.count atC (posC k) = k := by
  rw [posC, Nat.count_succ, (counts _).2.2.1, countB]
  simp [atC, show W (start (posB k)) = .a from head_image _]

private lemma nthA (k : ℕ) : Nat.nth atA k = start k := by
  simpa only [(counts k).1] using Nat.nth_count (head_image k)

private lemma nthB (k : ℕ) : Nat.nth atB k = posB k := by
  simpa only [countB] using Nat.nth_count (letterB k)

private lemma nthC (k : ℕ) : Nat.nth atC k = posC k := by
  simpa only [countC] using Nat.nth_count (letterC k)

private lemma rankC (k : ℕ) : Nat.count nonC (posC k) = (start k + 1) + (posB k + 1) := by
  rw [posC, Nat.count_succ, (counts _).2.2.2.2]
  have ha : Nat.count atA (posB k) = start k + 1 := by
    rw [posB, Nat.count_succ, (counts _).1, ite_eq_left (head_image _)]
  rw [ha]; have hh : nonC (start (posB k)) := by
    simp [nonC, show W (start (posB k)) = .a from head_image _]
  rw [ite_eq_left hh]; omega

private lemma c_followed {t : ℕ} (h : atC t) : atA (t + 1) := by
  obtain ⟨v, _, hv, hnext⟩ :=
    start_mono.tendsto_atTop.exists_le_lt_succ (show start 0 ≤ t from Nat.zero_le _)
  have hn : start v ≠ t := by
    rintro rfl; simp [atC, show W (start v) = .a from head_image _] at h
  have hstep := length_image v
  have eq : t + 1 = start (v + 1) := by split at hstep <;> omega
  exact eq ▸ head_image _

private lemma infinite_nonC : (Set.ofPred nonC).Infinite := by
  apply (Set.infinite_range_of_injective start_mono.injective).mono
  rintro _ ⟨k, rfl⟩; change W (start k) ≠ .c; rw [head_image]; decide

-- The non-a from a two-letter image has the same zero-based rank as the
-- non-c whose image it is. This gives a column entry without a rank offset.
private lemma col_entry {u : ℕ} (hu : nonC u) :
    Nat.nth nonA (Nat.count nonC u) = start u + 1 := by
  have hs := second_image hu
  have h : nonA (start u + 1) := by unfold nonA; rw [hs]; split <;> decide
  have rank : Nat.count nonA (start u + 1) = Nat.count nonC u := by
    rw [Nat.count_succ, (counts u).2.2.2.1]
    simp [nonA, show W (start u) = .a from head_image _]
  simpa only [rank] using Nat.nth_count h

private lemma gap_at (u : ℕ) (hu : nonC u) :
    Nat.nth nonA (Nat.count nonC u + 1) = start u + 1 + (if atC (u + 1) then 3 else 2) := by
  have hl := length_image u
  rw [ite_eq_left hu] at hl
  have hr := Nat.count_succ nonC u
  rw [ite_eq_left hu] at hr
  by_cases hc : atC (u + 1)
  · have hn : ¬ nonC (u + 1) := fun h => h hc
    have after : nonC (u + 2) := by
      have ha : W (u + 2) = .a := c_followed hc
      simp [nonC, ha]
    have hs := length_image (u + 1)
    rw [ite_eq_right hn] at hs
    change start (u + 2) = start (u + 1) + 1 at hs
    have rc := Nat.count_succ nonC (u + 1)
    rw [ite_eq_right hn, add_zero, hr] at rc
    rw [ite_eq_left hc, ← rc, col_entry after]; omega
  · rw [ite_eq_right hc, ← hr, col_entry hc, hl]

private lemma skip_iff (i : ℕ) : atC (Nat.nth nonC i + 1) ↔
    ∃ k, i + 1 = (Nat.nth atA k + 1) + (Nat.nth atB k + 1) := by
  let u := Nat.nth nonC i
  have hu : nonC u := Nat.nth_mem_of_infinite infinite_nonC i
  have hi : Nat.count nonC u = i := Nat.count_nth_of_infinite infinite_nonC i
  have hr : Nat.count nonC (u + 1) = i + 1 := by rw [Nat.count_succ, ite_eq_left hu, hi]
  constructor
  · intro hc
    let k := Nat.count atC (u + 1)
    have he : posC k = u + 1 := (nthC k).symm.trans (Nat.nth_count hc)
    exact ⟨k, by rw [nthA, nthB, ← rankC, he, hr]⟩
  · rintro ⟨k, h⟩; rw [nthA, nthB, ← rankC] at h
    let v := start (posB k)
    have hv : nonC v := by simp [v, nonC, show W (start (posB k)) = .a from head_image _]
    change i + 1 = Nat.count nonC (v + 1) at h
    rw [Nat.count_succ, ite_eq_left hv] at h
    have he : u = v := Nat.count_injective hu hv (by omega)
    change atC (u + 1); rw [he]; exact letterC k

private lemma gaps (i : ℕ) :
    (Nat.nth nonA (i + 1) = Nat.nth nonA i + 2 ∨ Nat.nth nonA (i + 1) = Nat.nth nonA i + 3) ∧
    (Nat.nth nonA (i + 1) = Nat.nth nonA i + 3 ↔
      ∃ k, i + 1 = (Nat.nth atA k + 1) + (Nat.nth atB k + 1)) := by
  let u := Nat.nth nonC i
  have h := gap_at u (Nat.nth_mem_of_infinite infinite_nonC i)
  have e := col_entry (Nat.nth_mem_of_infinite infinite_nonC i)
  rw [Nat.count_nth_of_infinite infinite_nonC i] at e h
  change Nat.nth nonA i = start u + 1 at e
  rw [← e] at h
  rw [← skip_iff i]
  change _ ∧ (_ ↔ atC (u + 1))
  split at h
  · rename_i hc; refine ⟨Or.inr h, fun _ => hc, fun _ => h⟩
  · rename_i hc; refine ⟨Or.inl h, fun h3 => False.elim (by omega), fun h3 => False.elim (hc h3)⟩

end MetaMathlibExt.TrithoffGaps

namespace MetaMathlibExt

open TrithoffGaps in
/-- **Gaps in the first column of the Trithoff array.** Let $f_1 < f_2 < \cdots$ be the positive
integers whose Tribonacci representation ends in the digit $1$ (OEIS A003265, the first column
of the Trithoff array). For every $j \ge 1$ the difference $f_{j+1} - f_j$ is $2$ or $3$, and
$f_{j+1} - f_j = 3$ exactly when $j = p_a(k) + p_b(k)$ for some $k \ge 1$, where $p_a(k)$ and
$p_b(k)$ are the positions, counted from $1$, of the $k$-th occurrences of the letters $a$ and
$b$ in the infinite Tribonacci word.

The paper identifies these sums $p_a(k) + p_b(k)$, that is A003144 + A003145, with A305373.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 11 (`jis-2025-25.5.4-prop-11`). -/
public theorem trithoff_first_column_sub (i : ℕ) :
    (Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) (i + 1) =
        Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) i + 2 ∨
      Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) (i + 1) =
          Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) i + 3) ∧
    (Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) (i + 1) =
        Nat.nth (fun m => 0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) i + 3 ↔
      ∃ k, i + 1 = (Nat.nth (fun m => InfiniteWord.tribonacciWord m = .a) k + 1) +
        (Nat.nth (fun m => InfiniteWord.tribonacciWord m = .b) k + 1)) := by
  have h := gaps i
  rw [← first_column] at h
  exact h

end MetaMathlibExt
