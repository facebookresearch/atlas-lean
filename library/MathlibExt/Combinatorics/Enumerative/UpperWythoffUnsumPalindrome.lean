/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsum
import all MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsum
import MathlibExt.Combinatorics.Words.FibonacciFactorization
import Mathlib.Tactic.FinCases

/-!
# Palindromes between upper Wythoff unsum markers

Read each Fibonacci block of the unsum recognizer as a list of gaps, starting at the
unsum three positions past the block boundary. The blocks have eight possible forms.
In the initial block, every completed word between markers is a singleton or a central
Fibonacci word flanked by two threes.
-/

namespace MetaMathlibExt.upperWythoffUnsumPalindrome_reverse

open upperWythoffUnsumPalindrome_head_getLast

-- Read false as 5 and true as 3. Removing the last two letters of letters (n + 1)
-- gives central n. Its omitted suffix alternates between 53 and 35.
private def letters (n : ℕ) : List ℕ := (fibWord n).map fun b => if b then 3 else 5

private theorem letters_rec (n : ℕ) : letters (n + 2) = letters (n + 1) ++ letters n := by
  simp [letters, fibWord_add_two]

private def central : ℕ → List ℕ
  | 0 => []
  | 1 => [5]
  | n + 2 => letters (n + 2) ++ central n

private theorem central_swap (n : ℕ) : central (n + 2) = letters (n + 1) ++ central (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change letters (n + 3) ++ central (n + 1) = letters (n + 2) ++ central (n + 2)
    rw [letters_rec (n + 1), List.append_assoc, ← ih]

private def ending : ℕ → List ℕ
  | 0 => [5, 3]
  | n + 1 => (ending n).reverse

private theorem letters_ending : ∀ n, letters (n + 1) = central n ++ ending n
  | 0 | 1 => rfl
  | n + 2 => by rw [letters_rec (n + 1), letters_ending n, central, ending, ending,
      List.reverse_reverse, List.append_assoc]

private theorem central_reverse : ∀ n, (central n).reverse = central n
  | 0 | 1 => rfl
  | n + 2 => by
    calc
      (central (n + 2)).reverse =
          central n ++ ending n ++ central (n + 1) := by
        rw [central, letters_ending (n + 1), List.reverse_append, List.reverse_append,
          central_reverse n, central_reverse (n + 1), ending, List.reverse_reverse,
          List.append_assoc]
      _ = central (n + 2) := by rw [← letters_ending, central_swap]

private def enclosed (w : List ℕ) : List ℕ := 3 :: w ++ [3]

private def blocks : ℕ → List (List ℕ)
  | 0 => [[3], [3], [3, 3]]
  | n + 1 => blocks n ++ [enclosed (central n), enclosed (central (n + 1))]

-- At level zero the gap list starts at unsum 3 (gap index 2). The eight gaps
-- before the first marker bring us to index 10. The final 3 starts the next word.
private def initialGaps (n : ℕ) : List ℕ :=
  [1, 1, 1, 2, 2, 1, 2, 1] ++ (blocks n).flatMap (2 :: ·) ++ [2, 3]

private theorem initialGaps_succ (n : ℕ) : initialGaps (n + 1) =
    initialGaps n ++ central n ++ [3, 2, 3] ++ central (n + 1) ++ [3, 2, 3] := by
  simp [initialGaps, blocks, enclosed, List.append_assoc]

-- Each row is classified by its base gaps and the classes of its children.
private def kind (i : RowIndex) : Fin 8 :=
  #[0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 5, 5, 7, 4, 7, 7, 4, 4, 7, 6, 5, 7, 6, 7, 6,
    5, 5, 7, 6, 7, 7, 4, 7, 6, 7, 7, 6, 7, 7, 4, 4, 7, 6, 7, 7, 6, 7, 6, 7, 6, 7,
    7, 6, 6, 5, 5, 7, 6, 7, 7, 6, 7, 6, 7, 4, 4, 7, 6, 6, 5, 5, 7, 4, 4][i.val]!

-- Cases 0, 1 and 2 contain the initial block or two marker endings. Cases 3, 4 and 5
-- contain one marker ending, and cases 6 and 7 are ordinary finite Fibonacci words.
-- A marker ending 323 completes one palindrome and starts the next.
private def gaps (n : ℕ) : Fin 8 → List ℕ
  | 0 => initialGaps n
  | 1 => central n ++ [3, 2, 3] ++ central (n + 1) ++ [3, 2, 3]
  | 2 => central (n + 1) ++ [3, 2, 3] ++ central (n + 2) ++ [3, 2, 3]
  | 3 => central (n + 2) ++ [3, 2, 3] ++ letters (n + 2)
  | 4 => central (n + 2) ++ [3, 2, 3]
  | 5 => central (n + 3) ++ [3, 2, 3]
  | 6 => letters (n + 3)
  | 7 => letters (n + 4)

private def childrenKinds : Fin 8 → Fin 8 × Option (Fin 8)
  | 0 => (0, some 1)
  | 1 => (2, none)
  | 2 => (3, some 4)
  | 3 => (5, some 6)
  | 4 => (5, none)
  | 5 => (7, some 4)
  | 6 => (7, none)
  | 7 => (7, some 6)

private theorem kind_step : ∀ i : RowIndex, childrenKinds (kind i) =
    (kind (nextRow i false), if (frame i).short then none else some (kind (nextRow i true))) := by
  decide +kernel

private theorem gaps_step (n : ℕ) (k : Fin 8) :
    gaps (n + 1) k = gaps n (childrenKinds k).1 ++
      ((childrenKinds k).2.elim [] (gaps n)) := by
  fin_cases k <;> simp only [childrenKinds, Option.elim, gaps, List.append_nil]
  · rw [initialGaps_succ]; simp [List.append_assoc]
  · rw [central_swap (n + 1)]; simp [List.append_assoc]
  · rw [central]; simp [List.append_assoc]
  · exact letters_rec _

-- The gaps describe exactly the marked positions of a predicate, including both endpoints.
private def Traces (u : ℕ → Prop) (x : ℕ) : List ℕ → Prop
  | [] => u x
  | d :: ds => 0 < d ∧ (∀ j < d, u (x + j) ↔ j = 0) ∧ Traces u (x + d) ds

private instance decidableTraces (u : ℕ → Prop) [DecidablePred u] (x : ℕ) (ds : List ℕ) :
    Decidable (Traces u x ds) := by
  induction ds generalizing x with
  | nil => exact inferInstanceAs (Decidable (u x))
  | cons d ds ih =>
    unfold Traces
    letI := ih (x + d)
    infer_instance

private theorem traces_start {u : ℕ → Prop} {x : ℕ} {ds : List ℕ} (h : Traces u x ds) : u x := by
  cases ds with
  | nil => exact h
  | cons d ds => simpa using (h.2.1 0 h.1).mpr rfl

private theorem traces_congr {u v : ℕ → Prop} {x y : ℕ} {ds : List ℕ} (h : Traces u x ds)
    (he : ∀ j ≤ ds.sum, u (x + j) ↔ v (y + j)) : Traces v y ds := by
  induction ds generalizing x y with
  | nil =>
    change u x at h
    change v y
    simpa using (he 0 (by simp)).mp (by simpa using h)
  | cons d ds ih =>
    simp only [List.sum_cons] at he
    refine ⟨h.1, fun j hj => (he j (by omega)).symm.trans (h.2.1 j hj), ih h.2.2 ?_⟩
    intro j hj
    simpa only [Nat.add_assoc] using he (d + j) (by omega)

private theorem traces_append {u : ℕ → Prop} {x : ℕ} {as bs : List ℕ}
    (ha : Traces u x as) (hb : Traces u (x + as.sum) bs) : Traces u x (as ++ bs) := by
  induction as generalizing x with
  | nil => simpa using hb
  | cons d as ih =>
    exact ⟨ha.1, ha.2.1, ih ha.2.2 (by simpa [Nat.add_assoc] using hb)⟩

private theorem base_gaps : ∀ i : RowIndex, (gaps 0 (kind i)).sum = width 0 (frame i).short ∧
    Traces (fun z => baseMissing (frame i) z = true) 1 (gaps 0 (kind i)) := by
  decide +kernel

private theorem frame_step (n : ℕ) (i : RowIndex) (x : Bool)
    (hx : ((frame i).short && x) = false) {z : ℕ} (hz : z < width n false + 8) :
    missing (n + 1) (frame i) (offset n x + z) ↔ missing n (frame (nextRow i x)) z := by
  rw [← transitions i x hx]
  exact missing_advance n (frame i) x hz

private theorem level_gaps (n : ℕ) (i : RowIndex) :
    (gaps n (kind i)).sum = width n (frame i).short ∧
      Traces (missing n (frame i)) 1 (gaps n (kind i)) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨hlen, h⟩ := base_gaps i
    exact ⟨hlen, traces_congr h fun j _ => baseMissing_spec _ _⟩
  | succ n ih =>
    have childShort (x : Bool) (hx : ((frame i).short && x) = false) :
        (frame (nextRow i x)).short = x := by rw [← transitions i x hx]; rfl
    obtain ⟨hl, hleft⟩ := ih (nextRow i false)
    rw [childShort false (Bool.and_false _)] at hl
    have left := traces_congr (v := missing (n + 1) (frame i)) (y := 1) hleft
      (fun j hj => by
        simpa [offset] using (frame_step n i false (Bool.and_false _) (z := 1 + j) (by omega)).symm)
    rw [gaps_step, kind_step]
    cases hs : (frame i).short with
    | true =>
      simpa [hs, (widths n).2] using And.intro hl left
    | false =>
      have hx : ((frame i).short && true) = false := by simp [hs]
      obtain ⟨hr, hright⟩ := ih (nextRow i true)
      rw [childShort true hx] at hr
      have bounds := widthBounds n
      simp only [Bool.false_eq_true, ite_false, Option.elim, List.sum_append, hl, hr, (widths n).1,
        true_and]
      apply traces_append left
      apply traces_congr hright
      intro j hj
      rw [hl, show 1 + width n false + j = offset n true + (1 + j) by simp [offset]; omega]
      exact (frame_step n i true hx (by omega)).symm

-- Use the left child of a larger root so that the last unsum of the block is
-- still strictly inside the Fibonacci word where missing_root applies.
private theorem initial_trace (n : ℕ) : Traces IsUpperWythoffUnsum 3 (initialGaps n) := by
  obtain ⟨hlen, h⟩ := level_gaps n 1
  have hshort : (frame 1).short = false := by decide +kernel
  have hk : kind 1 = 0 := by decide
  rw [hk] at h hlen
  rw [hshort] at hlen
  change (initialGaps n).sum = width n false at hlen
  refine traces_congr h fun j hj => ?_
  change j ≤ (initialGaps n).sum at hj
  have hg := widthBounds n
  have hroot : frame 0 = root := by decide +kernel
  have ht := frame_step n 0 false (Bool.and_false _) (z := 1 + j) (by omega)
  rw [hroot] at ht
  simp only [offset, Bool.false_eq_true, ite_false, Nat.zero_add] at ht
  have hw := (widths n).1
  exact ht.symm.trans ((missing_root (n + 1) (1 + j) (by omega)).trans (by
    rw [show 1 + j + 2 = 3 + j by omega]))

private theorem next_nth {p : ℕ → Prop} (hp : (Set.ofPred p).Infinite) {k x d : ℕ}
    (hk : Nat.nth p k = x) (hd : 0 < d) (hend : p (x + d))
    (hmid : ∀ j < d, p (x + j) → j = 0) : Nat.nth p (k + 1) = x + d := by
  have hle := (Nat.nth_add_one_le_iff hp hend).mpr (by omega : Nat.nth p k < x + d)
  have hlt : Nat.nth p k < Nat.nth p (k + 1) := Nat.nth_strictMono hp (Nat.lt_succ_self k)
  by_contra! h
  let j := Nat.nth p (k + 1) - x
  have he : x + j = Nat.nth p (k + 1) := by dsimp [j]; omega
  have := hmid j (by omega) (he ▸ Nat.nth_mem_of_infinite hp (k + 1))
  omega

private def Reads (k : ℕ) (ds : List ℕ) : Prop :=
  (List.range' k ds.length).map upperWythoffUnsumGap = ds

private theorem reads_cons {k d : ℕ} {ds : List ℕ} :
    Reads k (d :: ds) ↔ upperWythoffUnsumGap k = d ∧ Reads (k + 1) ds := by
  simp [Reads, List.range'_succ]

private theorem reads_split {k : ℕ} {as bs : List ℕ} (h : Reads k (as ++ bs)) :
    Reads k as ∧ Reads (k + as.length) bs := by
  unfold Reads at *
  rw [List.length_append, ← List.range'_append_1, List.map_append] at h
  exact List.append_inj h (by simp)

private theorem reads_trace {k x : ℕ} {ds : List ℕ} (hk : unsum k = x)
    (h : Traces IsUpperWythoffUnsum x ds) : Reads k ds := by
  induction ds generalizing k x with
  | nil => rfl
  | cons d ds ih =>
    have he := next_nth infiniteUnsums hk h.1 (traces_start h.2.2) (fun j hj => (h.2.1 j hj).mp)
    refine reads_cons.mpr ⟨?_, ih he h.2.2⟩
    change unsum (k + 1) - unsum k = d
    rw [show unsum (k + 1) = x + d from he, hk, Nat.add_sub_cancel_left]

private theorem central_no_two (n : ℕ) : 2 ∉ central n := by
  have h : 2 ∉ letters (n + 1) := by simp [letters, List.mem_map]
  rw [letters_ending] at h
  exact fun hc => h (List.mem_append_left _ hc)

private theorem blocks_spec (n : ℕ) : ∀ w ∈ blocks n, w.reverse = w ∧ 2 ∉ w := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro w hw
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | rfl | rfl
    · exact ih w h
    all_goals simp [enclosed, central_reverse, central_no_two]

private theorem blocks_length (n : ℕ) : (blocks n).length = 2 * n + 3 := by
  induction n with
  | zero => decide
  | succ n ih => simp [blocks, ih, Nat.mul_add]

-- Enumerate the delimiters of the explicit list of blocks using the same nth operation
-- as the definition of the markers. The extra 2 at the end closes the last block.
private theorem read_words {ws : List (List ℕ)} {j a : ℕ}
    (h : Reads a (ws.flatMap (2 :: ·) ++ [2, 3])) (ha : upperWythoffUnsumMarker j = a)
    (hws : ∀ w ∈ ws, 2 ∉ w) {t : ℕ} (ht : t < ws.length) :
    upperWythoffUnsumWord (j + t) = ws[t] := by
  induction ws generalizing j a t with
  | nil => simp at ht
  | cons w ws ih =>
    change Reads a (2 :: ((w ++ ws.flatMap (2 :: ·)) ++ [2, 3])) at h
    rw [List.append_assoc] at h
    obtain ⟨hw, hrest⟩ := reads_split (reads_cons.mp h).2
    have h2 : upperWythoffUnsumGap (a + 1 + w.length) = 2 := by
      cases ws with
      | nil => exact (reads_cons.mp hrest).1
      | cons w' ws => exact (reads_cons.mp hrest).1
    have ha10 : 10 ≤ a := by
      rw [← ha]
      exact (Nat.nth_mem_of_infinite infiniteMarkers j).1
    have hn := next_nth infiniteMarkers ha (d := 1 + w.length) (by omega)
      (show IsUpperWythoffUnsumMarker (a + (1 + w.length)) from
        ⟨by omega, by simpa [Nat.add_assoc] using h2⟩) (by
        intro s hs hm
        by_contra! hne
        have hg : upperWythoffUnsumGap (a + s) ∈ w := by
          rw [← hw]
          exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        exact (hws w List.mem_cons_self) (hm.2 ▸ hg))
    change upperWythoffUnsumMarker (j + 1) = _ at hn
    cases t with
    | zero =>
      change upperWythoffUnsumWord j = w
      rw [upperWythoffUnsumWord, ha, hn, show a + (1 + w.length) - a - 1 = w.length by omega]
      exact hw
    | succ t =>
      rw [show j + (t + 1) = j + 1 + t by omega]
      exact ih hrest (by simpa [Nat.add_assoc] using hn)
        (fun v hv => hws v (List.mem_cons_of_mem _ hv)) (by simpa using ht)

private theorem _root_.MetaMathlibExt.upperWythoffUnsumPalindrome_tendsto.word_eq_block
    {n j : ℕ} (hj : j < (blocks n).length) : upperWythoffUnsumWord j = (blocks n)[j] := by
  have h₃ : unsum 2 = 3 := nth_unsum (by decide) (by decide +kernel) (by decide +kernel)
  have h := reads_trace h₃ (initial_trace n)
  unfold initialGaps at h
  have hblocks : Reads 10 ((blocks n).flatMap (2 :: ·) ++ [2, 3]) := by
    rw [List.append_assoc] at h
    exact (reads_split h).2
  simpa only [Nat.zero_add] using read_words hblocks upperWythoffUnsumMarker_zero_one.1
    (fun w h => (blocks_spec n w h).2) hj

private theorem word_reverse (j : ℕ) :
    (upperWythoffUnsumWord j).reverse = upperWythoffUnsumWord j := by
  have hj : j < (blocks j).length := by rw [blocks_length]; omega
  have hw := upperWythoffUnsumPalindrome_tendsto.word_eq_block hj
  rw [hw]
  exact (blocks_spec j _ (List.getElem_mem _)).1

/- Finite prefix for opaque regression tests: the first five gap words are 3, 3, 33, 33, 353. -/
public theorem _root_.MetaMathlibExt.upperWythoffUnsumWord_eq_of_lt_five {j : ℕ} (hj : j < 5) :
    upperWythoffUnsumWord j = ([[3], [3], [3, 3], [3, 3], [3, 5, 3]] : List (List ℕ))[j] := by
  exact upperWythoffUnsumPalindrome_tendsto.word_eq_block (n := 1) hj

private theorem ending_eq (n : ℕ) : ending n = if Odd n then [3, 5] else [5, 3] := by
  induction n with
  | zero => simp [ending]
  | succ n ih =>
    rw [ending, ih]
    by_cases h : Odd n <;> simp [h, Nat.odd_add_one]

private theorem central_eq_take (n : ℕ) :
    central n = ((fibWord (n + 1)).map fun b => if b then 3 else 5).take
      ((fibWord (n + 1)).length - 2) := by
  have hlen : (ending n).length = 2 := by
    rw [ending_eq]
    split <;> rfl
  have htake : (letters (n + 1)).take ((letters (n + 1)).length - 2) = central n := by
    rw [letters_ending, List.length_append, hlen, Nat.add_sub_cancel, List.take_left]
  simpa only [letters, List.length_map] using htake.symm

end MetaMathlibExt.upperWythoffUnsumPalindrome_reverse

namespace MetaMathlibExt

open upperWythoffUnsumPalindrome_reverse in
/-- **Equal pairs of words between upper Wythoff unsum markers.** Let $g_0,g_1,\ldots$ be the
successive gaps between positive integers that are not sums of two distinct upper Wythoff numbers.
Mark the indices $i \ge 10$ for which $g_i=2$, and number the words strictly between consecutive
markers starting at zero. For every $k \ge 0$, word $2k+1$ is equal to word $2k$.

Source: Wieb Bosma, René Bruin, Robbert Fokkink, Jonathan Grube, Anniek Reuijl, and Thian Tromp,
*Using Walnut to Solve Problems from the OEIS*, [conclusion following Lemma 6, p. 6](https://cs.uwaterloo.ca/journals/JIS/VOL28/Fokkink/fokkink9.pdf#page=6). -/
public theorem upperWythoffUnsumWord_odd_eq_even (k : ℕ) :
    upperWythoffUnsumWord (2 * k + 1) = upperWythoffUnsumWord (2 * k) := by
  cases k with
  | zero =>
    rw [upperWythoffUnsumPalindrome_tendsto.word_eq_block (n := 0) (by decide : 2 * 0 + 1 < _),
      upperWythoffUnsumPalindrome_tendsto.word_eq_block (n := 0) (by decide : 2 * 0 < _)]
    rfl
  | succ k =>
    have len := blocks_length k
    have nonempty : blocks k ≠ [] := List.ne_nil_of_length_pos (by omega)
    have endWord : (blocks k).getLast nonempty = enclosed (central k) := by
      cases k <;> simp [blocks, central, enclosed]
    have hi : 2 * (k + 1) < (blocks k).length := by omega
    have hj : 2 * (k + 1) + 1 < (blocks (k + 1)).length := by rw [blocks_length]; omega
    rw [upperWythoffUnsumPalindrome_tendsto.word_eq_block hj,
      upperWythoffUnsumPalindrome_tendsto.word_eq_block hi]
    simp only [blocks, List.getElem_append_right (by omega : (blocks k).length ≤ 2 * (k + 1) + 1),
      show 2 * (k + 1) + 1 - (blocks k).length = 0 by omega, List.getElem_cons_zero]
    simp only [show 2 * (k + 1) = (blocks k).length - 1 by omega,
      List.getElem_length_sub_one_eq_getLast, endWord]

/-- **The gap words are palindromes.** Let $g_k$ be the $k$-th gap between
consecutive unsums (OEIS A260317), counted from zero, and let $m_0 < m_1 < \cdots$ be the
markers, the indices $k \ge 10$ with $g_k = 2$, in increasing order. For $i \ge 1$ let $W_i$
be the word of the gaps $g_k$ with $m_{2i-2} < k < m_{2i-1}$, in increasing order of $k$. Then
for every $i \ge 1$, the word $W_i$ read backwards is $W_i$ itself.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 4 (`jis-2025-25.3.8-lem-4`). -/
public theorem upperWythoffUnsumPalindrome_reverse {i : ℕ} (hi : 1 ≤ i) :
    (upperWythoffUnsumPalindrome i).reverse = upperWythoffUnsumPalindrome i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simpa only [upperWythoffUnsumPalindrome, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
    using upperWythoffUnsumPalindrome_reverse.word_reverse (2 * k)

/-!
## References

* Wieb Bosma, René Bruin, Robbert Fokkink, Jonathan Grube, Anniek Reuijl, and Thian Tromp,
  *Using Walnut to Solve Problems from the OEIS*, Journal of Integer Sequences 28 (2025),
  Article 25.3.8, Section 2, Lemmas 4 and 7, and Lemma 8 (p. 7).
  For Lemma 8 we use the alternating suffix of the finite Fibonacci word, as in
  the setup for Lemma 9.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Fokkink/fokkink9.html
-/

open upperWythoffUnsumPalindrome_reverse in
/-- **The central Fibonacci word of each gap palindrome.** For every natural number $n$, the gap
word $W_{n+2}$ consists of a leading $3$, the finite Fibonacci word $f_{n+1}$ with its last two
letters removed and $0,1$ coded as $5,3$, respectively, and a final $3$. -/
public theorem upperWythoffUnsumPalindrome_eq_fibWord (n : ℕ) :
    upperWythoffUnsumPalindrome (n + 2) = 3 ::
      (((fibWord (n + 1)).map fun b => if b then 3 else 5).take ((fibWord (n + 1)).length - 2)) ++
      [3] := by
  rw [← central_eq_take]
  change upperWythoffUnsumPalindrome (n + 2) = enclosed (central n)
  have hindex : (blocks n).length - 1 = 2 * (n + 2) - 2 := by rw [blocks_length]; omega
  have hlast : (blocks n).length - 1 < (blocks n).length := by rw [blocks_length]; omega
  rw [upperWythoffUnsumPalindrome, ← hindex,
    upperWythoffUnsumPalindrome_tendsto.word_eq_block hlast, List.getElem_length_sub_one_eq_getLast]
  cases n <;> simp [blocks, central, enclosed]

open upperWythoffUnsumPalindrome_reverse in
private theorem palindrome_add_two_eq_enclosed (n : ℕ) :
    upperWythoffUnsumPalindrome (n + 2) = enclosed (central n) := by
  rw [upperWythoffUnsumPalindrome_eq_fibWord, ← central_eq_take, enclosed]

open upperWythoffUnsumPalindrome_reverse in
/-- **When one palindrome is a prefix of the next.** Let $g_k$ be the $k$-th gap between
consecutive unsums (OEIS A260317), counted from zero, and let $m_0 < m_1 < \cdots$ be the
markers, the indices $k \ge 10$ with $g_k = 2$, in increasing order. For $i \ge 1$ let $W_i$
be the word of the gaps $g_k$ with $m_{2i-2} < k < m_{2i-1}$, in increasing order of $k$. Then
for every $i \ge 1$, the word $W_i$ is a prefix of $W_{i+1}$ if and only if $i$ is odd.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 7 (`jis-2025-25.3.8-lem-7`). -/
public theorem upperWythoffUnsumPalindrome_isPrefix_succ_iff {i : ℕ} (hi : 1 ≤ i) :
    upperWythoffUnsumPalindrome i <+: upperWythoffUnsumPalindrome (i + 1) ↔ Odd i := by
  have hword := palindrome_add_two_eq_enclosed
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  cases n with
  | zero =>
    rw [show 1 + 0 = 1 by rfl, upperWythoffUnsumPalindrome_one, hword 0]
    decide
  | succ n =>
    cases n with
    | zero =>
      change upperWythoffUnsumPalindrome (0 + 2) <+:
        upperWythoffUnsumPalindrome (1 + 2) ↔ Odd 2
      rw [hword 0, hword 1]
      decide
    | succ n =>
      rw [show 1 + (n + 1 + 1) = n + 1 + 2 by omega, hword (n + 1), hword (n + 2)]
      -- Cancel the shared initial three and central word, then compare the next digit.
      change 3 :: (central (n + 1) ++ [3]) <+:
        3 :: ((letters (n + 2) ++ central n) ++ [3]) ↔ Odd (n + 1 + 2)
      rw [letters_ending (n + 1), List.prefix_cons_inj]
      simp only [List.append_assoc, List.prefix_self_append_iff,
        List.singleton_prefix_iff_head?_eq_some, ending_eq]
      have hparity : Odd (n + 1 + 2) ↔ Odd (n + 1) := by simp only [Nat.odd_iff]; omega
      by_cases h : Odd (n + 1) <;> simp [h, hparity]

open upperWythoffUnsumPalindrome_reverse in
private theorem length_letters_eq_fib : ∀ n, (letters n).length = Nat.fib (n + 2)
  | 0 => by simp [letters, fibWord_zero]
  | 1 => by rw [letters, ← fibWord_factorization 0]; decide
  | n + 2 => by
    rw [letters_rec, List.length_append, length_letters_eq_fib (n + 1), length_letters_eq_fib n,
      Nat.fib_add_two (n := n + 2), Nat.add_comm]

open upperWythoffUnsumPalindrome_reverse in
/-- **Recursion for the words $W_i$ of the unsum gap sequence.** For each $i$ let $V_i$ be the
word $W_i$ with its first and last digit removed, write $|W|$ for the length of a word $W$, and
denote concatenation of words by juxtaposition. For every $i \ge 2$: if $i$ is odd, then
$W_{i+1} = W_i \, 5 \, V_{i-1} \, 3$; if $i$ is even, then $W_{i+1} = 3 \, V_i \, 5 \, W_{i-1}$;
and in both cases $|W_{i+1}| = |W_i| + |W_{i-1}|$. Moreover $|W_1| = 1$, $|W_2| = 2$, and
$|W_i| = F_{i+1}$ for every $i \ge 1$, where $F_m$ is the $m$-th Fibonacci number ($F_0 = 0$,
$F_1 = 1$).

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 8 (`jis-2025-25.3.8-lem-8`). -/
public theorem upperWythoffUnsumPalindrome_succ :
    (∀ i, 2 ≤ i →
      (Odd i → upperWythoffUnsumPalindrome (i + 1) = upperWythoffUnsumPalindrome i ++
        5 :: (upperWythoffUnsumPalindrome (i - 1)).tail.dropLast ++ [3]) ∧
      (Even i → upperWythoffUnsumPalindrome (i + 1) =
        3 :: (upperWythoffUnsumPalindrome i).tail.dropLast ++
          5 :: upperWythoffUnsumPalindrome (i - 1)) ∧
      (upperWythoffUnsumPalindrome (i + 1)).length =
        (upperWythoffUnsumPalindrome i).length + (upperWythoffUnsumPalindrome (i - 1)).length) ∧
    (upperWythoffUnsumPalindrome 1).length = 1 ∧ (upperWythoffUnsumPalindrome 2).length = 2 ∧
    ∀ i, 1 ≤ i → (upperWythoffUnsumPalindrome i).length = Nat.fib (i + 1) := by
  have hword := palindrome_add_two_eq_enclosed
  have hlen (i : ℕ) (hi : 1 ≤ i) : (upperWythoffUnsumPalindrome i).length = Nat.fib (i + 1) := by
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => rw [upperWythoffUnsumPalindrome_one]; decide
      | succ n =>
        rw [hword n]
        have hletters := congrArg List.length (letters_ending n)
        have hending : (ending n).length = 2 := by rw [ending_eq]; split <;> rfl
        simp only [List.length_append, hending] at hletters
        rw [← length_letters_eq_fib (n + 1)]
        simp only [enclosed, List.length_cons, List.length_append, List.length_nil]
        omega
  refine ⟨?_, hlen 1 (by decide), hlen 2 (by decide), hlen⟩
  intro i hi
  suffices (Odd i → upperWythoffUnsumPalindrome (i + 1) = upperWythoffUnsumPalindrome i ++
        5 :: (upperWythoffUnsumPalindrome (i - 1)).tail.dropLast ++ [3]) ∧
      (Even i → upperWythoffUnsumPalindrome (i + 1) =
        3 :: (upperWythoffUnsumPalindrome i).tail.dropLast ++
          5 :: upperWythoffUnsumPalindrome (i - 1)) by
    refine ⟨this.1, this.2, ?_⟩
    rw [hlen (i + 1) (by omega), hlen i (by omega), hlen (i - 1) (by omega),
      Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.fib_add_two (n := i), Nat.add_comm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  cases k with
  | zero =>
    refine ⟨fun ho => ?_, fun _ => ?_⟩
    · simp only [Nat.odd_iff] at ho
      omega
    · rw [show 2 + 0 + 1 = 1 + 2 by decide, show 2 + 0 = 0 + 2 by decide,
        show 0 + 2 - 1 = 1 by decide, hword 1, hword 0, upperWythoffUnsumPalindrome_one]
      rfl
  | succ n =>
    have hodd : Odd (2 + (n + 1)) ↔ Odd (n + 1) := by simp only [Nat.odd_iff]; omega
    have heven : Even (2 + (n + 1)) ↔ ¬ Odd (n + 1) := by
      simp only [Nat.even_iff, Nat.odd_iff]
      omega
    rw [hodd, heven, show 2 + (n + 1) + 1 = (n + 2) + 2 by omega,
      show 2 + (n + 1) = (n + 1) + 2 by omega,
      show n + 1 + 2 - 1 = n + 2 by omega, hword (n + 2), hword (n + 1), hword n,
      central, letters_ending (n + 1), ending_eq]
    constructor
    · intro h
      simp only [ite_eq_left h, enclosed, List.tail_cons, List.dropLast_concat, List.cons_append,
        List.nil_append, List.append_assoc]
    · intro h
      simp only [ite_eq_right h, enclosed, List.tail_cons, List.dropLast_concat, List.cons_append,
        List.nil_append, List.append_assoc]

end MetaMathlibExt
