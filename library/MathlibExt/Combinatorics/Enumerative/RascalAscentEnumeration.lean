/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Combinatorics.Enumerative.RascalWords
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.NodupEquivFin

/-!
# Enumeration of pattern-avoiding ascent sequences

For natural numbers `k ≤ n`, the ascent sequences of length `n + 1` with exactly `k` ascents
that avoid `001` and `210` have an increasing prefix and a run of `k`s, possibly followed by a
nonempty constant tail of a smaller letter. The classification `ascentSeqAvoid_form` supplies
all candidates; verifying the two forms in the other direction gives a finite enumeration.
For `k > n` there are no such words.

## References

* Amelia Gibbs and Brian K. Miceli, *Two Combinatorial Interpretations of Rascal Numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.8.2, pp. 1–21, Lemma 16 and Theorem 17.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

private theorem wordAscents_range'_append (s k : ℕ) (w : List ℕ) :
    wordAscents (List.range' s (k + 1) ++ w) = k + wordAscents ((s + k) :: w) := by
  induction k generalizing s with
  | zero => simp [List.range'_succ]
  | succ k ih =>
    calc
      _ = 1 + wordAscents (List.range' (s + 1) (k + 1) ++ w) := by
        simp only [List.range'_succ, List.cons_append, wordAscents, Nat.lt_succ_self, ite_true]
      _ = _ := by
        rw [ih, show s + 1 + k = s + (k + 1) by omega]
        omega

/-- The word `0, 1, …, k` followed by `w` has `k` ascents plus the ascents of `k :: w`. -/
private theorem wordAscents_range_succ_append (k : ℕ) (w : List ℕ) :
    wordAscents (List.range (k + 1) ++ w) = k + wordAscents (k :: w) := by
  rw [List.range_eq_range', wordAscents_range'_append, Nat.zero_add]

/-- The word `0, 1, …, k - 1` has `k - 1` ascents (none when `k = 0`). -/
private theorem wordAscents_range (k : ℕ) : wordAscents (List.range k) = k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simpa [wordAscents] using wordAscents_range_succ_append k []

private theorem wordAscents_eq_zero_of_pairwise_ge (w : List ℕ)
    (hw : w.Pairwise (· ≥ ·)) : wordAscents w = 0 := by
  induction w using wordAscents.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    have h := List.pairwise_cons.mp hw
    have hab := h.1 b (by simp)
    simp [wordAscents, not_lt_of_ge hab, ih h.2]

private theorem isAscentSeq_range_append (k : ℕ) (t : List ℕ) (ht : ∀ x ∈ t, x ≤ k) :
    IsAscentSeq (List.range (k + 1) ++ t) := by
  constructor
  · intro h
    rw [List.getElem_append_left (by simp), List.getElem_range]
  · intro i hi
    by_cases hik : i < k + 1
    · rw [List.getElem_append_left (by simpa using hik), List.getElem_range,
        List.take_append_of_le_length (by simp; omega)]
      have htake : (List.range (k + 1)).take i = List.range i := by
        rw [show k + 1 = i + (k + 1 - i) by omega, List.range_add]
        simp
      rw [htake, wordAscents_range]
      omega
    · have hlen : (List.range (k + 1)).length ≤ i := by simp; omega
      rw [List.getElem_append_right hlen]
      have hit : i - (List.range (k + 1)).length < t.length := by
        simp only [List.length_append] at hi
        omega
      have hle := ht _ (List.getElem_mem hit)
      rw [List.take_append, List.take_of_length_le hlen, wordAscents_range_succ_append]
      omega

private theorem avoids001210_blocks (k m r x : ℕ) (hx : x ≤ k) :
    Avoids001210 (List.range k ++ List.replicate m k ++ List.replicate r x) := by
  let w := List.range k ++ List.replicate m k ++ List.replicate r x
  have hget (i : Fin w.length) : w.get i =
      if i.val < k then i.val else if i.val < k + m then k else x := by
    change w[i.val] = _
    simp only [w, List.getElem_append, List.length_append, List.length_range,
      List.length_replicate, List.getElem_range, List.getElem_replicate]
    split_ifs <;> omega
  intro a b c h
  change List.Sublist [a, b, c] w at h
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  have hij : (f 0).val < (f 1).val := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have hjl : (f 1).val < (f 2).val := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have ha : a = w.get (f 0) := hf 0
  have hb : b = w.get (f 1) := hf 1
  have hc : c = w.get (f 2) := hf 2
  rw [hget] at ha hb hc
  split_ifs at ha hb hc <;> omega

private theorem ascentSeqAvoid_blocks_spec (k m r x : ℕ) (hm : 0 < m) (hx : x ≤ k) :
    let w := List.range k ++ List.replicate m k ++ List.replicate r x
    IsAscentSeq w ∧ Avoids001210 w ∧ wordAscents w = k := by
  dsimp only
  have hsplit : List.range k ++ List.replicate m k ++ List.replicate r x =
      List.range (k + 1) ++ (List.replicate (m - 1) k ++ List.replicate r x) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
    simp [List.range_succ, List.append_assoc]
  refine ⟨?_, avoids001210_blocks k m r x hx, ?_⟩
  · rw [hsplit]
    apply isAscentSeq_range_append
    intro a ha
    simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact le_rfl
    · exact hx
  · rw [hsplit, wordAscents_range_succ_append, wordAscents_eq_zero_of_pairwise_ge, Nat.add_zero]
    rw [← List.cons_append, ← List.replicate_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate_of_refl, List.pairwise_replicate_of_refl, ?_⟩
    intro a ha b hb
    rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
    exact hx

/-- **Finite enumeration of ascent sequences avoiding 001 and 210.** For natural numbers
`k ≤ n`, the number of ascent sequences of length `n + 1` with exactly `k` ascents avoiding
`001` and `210` is the cardinality of the following finite set: the word `0, …, k - 1`
followed by `n + 1 - k` copies of `k`, and, for every `1 ≤ y ≤ n - k` and `x < k`, the same
prefix followed by `y` copies of `k` and `n + 1 - k - y` copies of `x`. If `k > n`, the count
is zero. -/
public theorem apkCard_succ_eq_card_image (n k : ℕ) :
    apkCard (n + 1) k =
      if k ≤ n then
        (insert (List.range k ++ List.replicate (n + 1 - k) k)
          ((Finset.univ : Finset (Fin (n - k) × Fin k)).image fun p =>
            List.range k ++ List.replicate (p.1.val + 1) k ++
              List.replicate (n - k - p.1.val) p.2.val)).card
      else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, apkCard]
    apply Nat.subtype_card
    intro w
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨p, rfl⟩)
      · have h := ascentSeqAvoid_blocks_spec k (n + 1 - k) 0 k (by omega) le_rfl
        refine ⟨by simp; omega, ?_⟩
        simpa using h
      · have hb := p.1.isLt
        have h := ascentSeqAvoid_blocks_spec k (p.1.val + 1) (n - k - p.1.val) p.2.val
          (by omega) p.2.isLt.le
        exact ⟨by simp; omega, h⟩
    · intro hw
      rcases ascentSeqAvoid_form (n + 1) k ⟨w, hw⟩ with h | ⟨y, x, hy, hyn, hx, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨(⟨y - 1, by omega⟩, ⟨x, hx⟩), ?_⟩
        change List.range k ++ List.replicate (y - 1 + 1) k ++
          List.replicate (n - k - (y - 1)) x = w
        rw [show y - 1 + 1 = y by omega, show n - k - (y - 1) = n + 1 - k - y by omega]
        exact h.symm
  · rw [ite_eq_right hkn, apkCard]
    apply Nat.card_eq_zero.mpr
    refine Or.inl ⟨fun w => ?_⟩
    rcases ascentSeqAvoid_form (n + 1) k w with h | ⟨y, x, hy, hyn, hx, h⟩
    · have hword := w.2.2.2.2
      rw [h, show n + 1 - k = 0 by omega, List.replicate_zero, List.append_nil] at hword
      rw [wordAscents_range] at hword
      omega
    · omega

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
