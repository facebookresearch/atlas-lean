/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring

/-!
# Partitions in a diagonal class with more parts than the initial staircase

Let `α` be a partition of `n` with diagonal sequence `δ(α) = (d_j)_{j ≥ 1}`, set `d_0 = 0`, and
let `q` and `L` be natural numbers with `d_j = j` for all `1 ≤ j ≤ q`, `d_{q+1} ≠ q + 1`,
`d_L ≠ 0` and `d_{L+1} = 0`. Put `b_i = max(d_i - d_{i+1}, 0)`. For every `k > q`, the number of
partitions of `n` with exactly `k` parts whose diagonal sequence equals `δ(α)` is
`C(b_{k-1} + b_k, b_{k-1} + 1) ∏_{i=q}^{k-2} C(b_i + b_{i+1} + 1, b_i + 1) ∏_{i=k}^{L-1}
C(b_i + b_{i+1}, b_i)`, where `C(a, b)` is a binomial coefficient. For `k > L` both sides are `0`.

## Proof outline

Row `i` of a partition, counted from `0`, ends on the diagonal `α_i + i`, where `α_i = 0` for
the rows past the last part. For the rows `0, …, L` these ends form a word whose steps go up by
at most one and which ends at `L`. The diagonal sequence fixes the multiset of its letters,
`b_m + 1` copies of each `m` with `q ≤ m ≤ L`, and every such arrangement comes from exactly one
partition of the class.

For `q < k ≤ L`, a partition of the class has exactly `k` parts when its rows `k, …, L` are
empty, so that its word ends with `k, k + 1, …, L`, and its row `k - 1` is not, so that the
letter just before this suffix is at least `k`. Removing the suffix and appending the letter
`k + 1` gives a word that ends at `k + 1`: the last step goes up by at most one exactly when the
letter before it is at least `k`. Its letters are `b_m + 1` copies of each `m` with `q ≤ m < k`,
`b_m` copies of each `m` with `k ≤ m ≤ L`, and the final `k + 1`. In such a word, deleting the
smallest letter `a < k` leaves a word of the same kind, and the deleted copies stand in blocks
immediately before the letters `a + 1`. So deleting `q, …, k - 1` in turn multiplies the count
by the numbers of ways to distribute their copies into these blocks:
`C(b_a + b_{a+1} + 1, b_a + 1)` for `a ≤ k - 2`, and `C(b_{k-1} + b_k, b_{k-1} + 1)` for
`a = k - 1`, which is `0` when there are no letters `k`. What remains are the arrangements of
`b_m` copies of each `m` with `k ≤ m ≤ L` whose steps go up by at most one, followed by
`k + 1`, and there are `∏_{i=k}^{L-1} C(b_i + b_{i+1}, b_i)` of them. For `k > L` no partition of
the class has `k` parts, since its row `L` is empty, and `b_k = 0`.

Neubauer and Vargas prove the count by induction on `n`, removing the first column; the proof
here instead counts the words of row ends directly.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25
  (2025), Article A60, pp. 1–17, Proposition 9 (p. 10). The words of row ends play the role of
  the vn-arrangements of its Section 4 (Proposition 6, p. 8, and the proof of Proposition 8,
  p. 10).
* The row-end words, their bijection with a diagonal class (`rowEnds_bijOn`), the deletion of
  the smallest letter (`ncard_words_peel`) and the count of arrangements with no prescribed last
  letter (`ncard_freeWords`) are the helpers of `card_diagonalClass_eq_prod_choose` in
  `MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences`.
-/

namespace MetaMathlibExt

namespace card_diagonalClass_filter_card_parts_eq_of_lt

open Finset YoungDiagram card_diagonalClass_eq_prod_choose

/-! ### Partitions with exactly `k` parts -/

-- Past the last nonzero diagonal, every diagonal is empty.
private theorem diagonalSequence_eq_zero_of_lt {n : ℕ} {p : Nat.Partition n} {L : ℕ}
    (hL' : diagonalSequence p.parts (L + 1) = 0) {m : ℕ} (hm : L < m) :
    diagonalSequence p.parts m = 0 := by
  rw [diagonalSequence_eq, card_eq_zero, filter_eq_empty_iff]
  intro i hi hle
  have hi' := mem_range.mp hi
  by_cases hiL : i ≤ L
  · have := add_le_of_diagonalSequence hL' hiL
    omega
  · have := rowLen_eq_zero_of_diagonalSequence hL' (show L ≤ i by omega)
    omega

-- Row `i` is nonempty exactly when there are more than `i` parts.
private theorem pos_rowLen_iff {n : ℕ} (β : Nat.Partition n) (i : ℕ) :
    0 < (ofPartition β).rowLen i ↔ i < β.parts.card := by
  rw [← colLen_zero_eq_card_parts, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]

-- A partition whose diagonal `L + 1` is empty has at most `L` parts.
private theorem card_parts_le_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) : β.parts.card ≤ L := by
  by_contra! hc
  exact ((pos_rowLen_iff β L).mpr hc).ne' (rowLen_eq_zero_of_diagonalSequence h le_rfl)

-- The row-end letters of `p` are those of the rows before `k`, namely `b_m + 1` copies of each
-- `m < k` and `b_m` copies of each `m ≥ k`, and one copy of each of `k, …, L`.
private theorem rowEnds_eq_add_Icc {n : ℕ} (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hqk : q ≤ k) (hkL : k ≤ L) :
    (rowEnds p L : Multiset ℕ) =
      (∑ m ∈ Ico q k, Multiset.replicate
          (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m +
        ∑ m ∈ Icc k L, Multiset.replicate
          (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1)) m) + (Icc k L).val := by
  rw [rowEnds_eq_sum_replicate p q L hq hq' hL hL', ← Ico_add_one_right_eq_Icc q L,
    ← sum_Ico_consecutive _ hqk (show k ≤ L + 1 by omega), Ico_add_one_right_eq_Icc k L,
    ← sum_multiset_singleton (Icc k L),
    add_assoc (∑ m ∈ Ico q k, Multiset.replicate
      (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m),
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [Multiset.replicate_add, Multiset.replicate_one]

/-! ### Counting the words -/

-- Delete the letters `a, …, a + r - 1` in turn from words that end above all of them.
private theorem ncard_words_peel_Ico (r : ℕ) : ∀ (a : ℕ) (c : ℕ → ℕ) (H : Multiset ℕ)
    (top : ℕ), (∀ x ∈ H, a + r ≤ x) → a + r ≤ top → H.count (a + r) = c (a + r) →
    (words (∑ m ∈ Ico a (a + r), Multiset.replicate (c m) m + H) top).ncard =
      (words H top).ncard * ∏ m ∈ Ico a (a + r), (comps (c m) (c (m + 1))).ncard := by
  induction r with
  | zero =>
    intro a c H top _ _ _
    simp
  | succ r ih =>
    intro a c H top hH htop hcount
    have hIco : Ico a (a + (r + 1)) = insert a (Ico (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Ico]
      omega
    have hF : ∀ x ∈ ∑ m ∈ Ico (a + 1) (a + 1 + r), Multiset.replicate (c m) m + H,
        a + 1 ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
        rw [Multiset.eq_of_mem_replicate hxm]
        exact (mem_Ico.mp hm).1
      · have := hH x hx
        omega
    have hcountF :
        (∑ m ∈ Ico (a + 1) (a + 1 + r), Multiset.replicate (c m) m + H).count (a + 1) =
          c (a + 1) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using hcount
      · rw [Multiset.count_add, Multiset.count_sum', sum_eq_single (a + 1)]
        · rw [Multiset.count_replicate_self,
            Multiset.count_eq_zero.mpr fun hx => by have := hH _ hx; omega, Nat.add_zero]
        · intro m _ hm
          rw [Multiset.count_replicate, ite_eq_right hm]
        · intro h
          exact absurd (mem_Ico.mpr ⟨le_rfl, by omega⟩) h
    rw [hIco, sum_insert (by simp), prod_insert (by simp),
      add_assoc (Multiset.replicate (c a) a), ncard_words_peel a (c a) top _ (by omega) hF,
      hcountF, ih (a + 1) c H top (fun x hx => by have := hH x hx; omega) (by omega)
        (by rw [show a + 1 + r = a + (r + 1) by omega]; exact hcount)]
    ring

-- The block counts: below `k - 1` both neighbours carry an extra copy, and at `k - 1` the
-- `b_k` letters `k` give the blocks, so there are none when `b_k = 0`.
private theorem prod_ncard_comps {q j : ℕ} (hqj : q ≤ j) (b c : ℕ → ℕ)
    (hc : ∀ m ≤ j, c m = b m + 1) (hcj : c (j + 1) = b (j + 1)) :
    ∏ m ∈ Ico q (j + 1), (comps (c m) (c (m + 1))).ncard =
      (b j + b (j + 1)).choose (b j + 1) *
        ∏ m ∈ Ico q j, (b m + b (m + 1) + 1).choose (b m + 1) := by
  rw [prod_Ico_succ_top hqj, mul_comm, hc j le_rfl, hcj]
  congr 1
  · rcases Nat.eq_zero_or_pos (b (j + 1)) with h0 | hpos
    · have hempty : comps (b j + 1) 0 = ∅ := by
        ext g
        simp only [comps, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hlen
        rw [List.length_eq_zero_iff.mp hlen]
        simp
      rw [h0, hempty, Set.ncard_empty, Nat.add_zero, Nat.choose_succ_self]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hi, ncard_comps i (b j + 1)]
      congr 1
      omega
  · apply prod_congr rfl
    intro m hm
    have hm' := mem_Ico.mp hm
    rw [hc m (by omega), hc (m + 1) (by omega), ncard_comps (b (m + 1)) (b m + 1)]
    congr 1
    omega

-- The count of the words for `k = j + 1`: delete the letters `q, …, j`, then remove the final
-- letter `j + 2` from an arrangement of letters at least `j + 1`.
private theorem ncard_words_eq {q j L : ℕ} (hqj : q ≤ j) (hjL : j + 1 ≤ L) (b : ℕ → ℕ) :
    (words (∑ m ∈ Ico q (j + 1), Multiset.replicate (b m + 1) m +
        ∑ m ∈ Icc (j + 1) L, Multiset.replicate (b m) m + {j + 1 + 1}) (j + 1 + 1)).ncard =
      (b j + b (j + 1)).choose (b j + 1) *
        (∏ i ∈ Ico q j, (b i + b (i + 1) + 1).choose (b i + 1)) *
        ∏ i ∈ Ico (j + 1) L, (b i + b (i + 1)).choose (b i) := by
  set c : ℕ → ℕ := fun m => if m ≤ j then b m + 1 else b m with hcdef
  have hc : ∀ m ≤ j, c m = b m + 1 := fun m hm => by simp [hcdef, hm]
  have hcj : c (j + 1) = b (j + 1) := by simp [hcdef]
  set G := ∑ m ∈ Icc (j + 1) L, Multiset.replicate (b m) m with hGdef
  have hG : ∀ x ∈ G, j + 1 ≤ x := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.eq_of_mem_replicate hxm]
    exact (mem_Icc.mp hm).1
  have hA : ∑ m ∈ Ico q (j + 1), Multiset.replicate (b m + 1) m =
      ∑ m ∈ Ico q (q + (j + 1 - q)), Multiset.replicate (c m) m := by
    rw [show q + (j + 1 - q) = j + 1 by omega]
    exact sum_congr rfl fun m hm => by rw [hc m (by have := (mem_Ico.mp hm).2; omega)]
  have hcount : (G + {j + 1 + 1}).count (q + (j + 1 - q)) = c (q + (j + 1 - q)) := by
    rw [show q + (j + 1 - q) = j + 1 by omega, hcj, Multiset.count_add, hGdef,
      Multiset.count_sum', sum_eq_single (j + 1)]
    · simp
    · intro m _ hm
      rw [Multiset.count_replicate, ite_eq_right hm]
    · intro h
      exact absurd (mem_Icc.mpr ⟨le_rfl, hjL⟩) h
  rw [hA, add_assoc, ncard_words_peel_Ico (j + 1 - q) q c (G + {j + 1 + 1}) (j + 1 + 1)
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with hx | hx
        · have := hG x hx
          omega
        · rw [Multiset.mem_singleton.mp hx]
          omega)
      (by omega) hcount,
    show q + (j + 1 - q) = j + 1 by omega, prod_ncard_comps hqj b c hc hcj,
    ← ncard_freeWords_eq_words (j + 1) G hG]
  have hfree := ncard_freeWords (L - (j + 1)) (j + 1) b
  rw [show j + 1 + (L - (j + 1)) = L by omega, ← hGdef] at hfree
  rw [hfree]
  ring

end card_diagonalClass_filter_card_parts_eq_of_lt

open card_diagonalClass_filter_card_parts_eq_of_lt Finset in
/-- **Partitions in a diagonal class with more parts than the initial staircase.** Let $\alpha$
be a partition of $n$ with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$,
and let $q, L \ge 0$ be integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$,
$d_L \ne 0$ and $d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then for every $k > q$ the
number of partitions of $n$ with exactly $k$ parts whose diagonal sequence equals
$\delta(\alpha)$ is
$$\binom{b_{k-1} + b_k}{b_{k-1} + 1} \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
\prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$

For $k > L$ both sides are $0$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 9. -/
public theorem card_diagonalClass_filter_card_parts_eq_of_lt {n : ℕ}
    (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hk : q < k) :
    ((diagonalClass p).filter fun β => β.parts.card = k).card =
      ((diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k) +
            (diagonalSequence p.parts k - diagonalSequence p.parts (k + 1))).choose
          (diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k + 1) *
        (∏ i ∈ Finset.Ico q (k - 1),
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) *
        ∏ i ∈ Finset.Ico k L,
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2))).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) := by
  by_cases hkL : k ≤ L
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have bij := card_diagonalClass_eq_prod_choose.rowEnds_bijOn_filter_card_parts p hL' hkL
      (rowEnds_eq_add_Icc p q L (j + 1) hq hq' hL hL' hk.le hkL)
    rw [Nat.add_sub_cancel, ← Set.ncard_coe_finset, bij.ncard_eq,
      ncard_words_eq (by omega) hkL
        (fun m => diagonalSequence p.parts m - diagonalSequence p.parts (m + 1))]
  · have hzero : ((diagonalClass p).filter fun β => β.parts.card = k) = ∅ := by
      rw [filter_eq_empty_iff]
      intro β hβ hcard
      have h := card_parts_le_of_diagonalSequence (L := L) (β := β)
        (by rw [mem_diagonalClass_iff.mp hβ]; exact hL')
      omega
    rw [hzero, card_empty, diagonalSequence_eq_zero_of_lt hL' (show L < k by omega),
      diagonalSequence_eq_zero_of_lt hL' (show L < k + 1 by omega)]
    simp

end MetaMathlibExt
