/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Nth
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Late records of the Tribonacci successor

For a real root of the Tribonacci cubic and any choice of Tribonacci representations,
both successor record sequences eventually contain each fixed sign-compatible digit
past the initial sign index. The proof bounds finite sums of absolute digit errors,
adds a missing digit using successor normalization, and compares records with the
supremum of the signed successor errors. Both record predicates are infinite.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 3 (`jis-2025-25.5.4-prop-4`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem root_bounds (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    9 / 5 < α ∧ α < 19 / 10 := by
  have hp : 0 < α := by
    by_contra! hn
    have hcube : α ^ 3 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hn
      nlinarith
    nlinarith [sq_nonneg (α + 1 / 2)]
  have h1 : 1 < α := by
    by_contra! hn
    have := mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hn)
    nlinarith
  constructor
  · by_contra! hn
    have h2 := mul_nonneg hp.le (sub_nonneg.mpr hn)
    have h3 := mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hn)
    nlinarith
  · by_contra! hn
    have h2 := mul_nonneg hp.le (sub_nonneg.mpr hn)
    have h3 := mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hn)
    nlinarith
private def digitError (α : ℝ) (n : ℕ) : ℝ :=
  tribonacci (n + 1) - α * tribonacci n
private theorem error_pair (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    digitError α (n + 2) + (α - 1) * digitError α (n + 1) +
      (α ^ 2 - α - 1) * digitError α n = 0 := by
  have ha : α * (α ^ 2 - α - 1) = 1 := by nlinarith [hα]
  unfold digitError
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [tribonacci.eq_4 n]
  push_cast
  calc
    _ = (1 - α * (α ^ 2 - α - 1)) * tribonacci n := by ring
    _ = 0 := by rw [ha]; ring
private theorem error_three (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    digitError α (n + 3) = (2 + α - α ^ 2) * digitError α n +
      (2 - α) * digitError α (n + 1) := by
  have hp := error_pair α hα n
  have hr : digitError α (n + 3) =
      digitError α (n + 2) + digitError α (n + 1) + digitError α n := by
    unfold digitError
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [tribonacci.eq_4 (n + 1), tribonacci.eq_4 n]
    push_cast
    ring
  nlinarith [hp]
private theorem coefficient_bounds (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    0 < 2 + α - α ^ 2 ∧ 0 < 2 - α ∧
      (2 + α - α ^ 2) + (2 - α) ≤ 4 / 5 := by
  obtain ⟨hl, hu⟩ := root_bounds α hα
  constructor
  · have h := mul_pos (by linarith : 0 < 2 - α) (by linarith : 0 < α + 1)
    nlinarith
  constructor
  · linarith
  · have h := mul_pos (by linarith : 0 < α - 9 / 5) (by linarith : 0 < α + 9 / 5)
    nlinarith
private theorem error_abs_sum_bound (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (L : ℕ) :
    ∑ n ∈ Finset.range L, |digitError α n| ≤ 15 := by
  obtain ⟨hc, hd, hsum⟩ := coefficient_bounds α hα
  obtain ⟨hl, hu⟩ := root_bounds α hα
  have hfirst : ∑ n ∈ Finset.range 3, |digitError α n| ≤ 3 := by
    norm_num [Finset.sum_range_succ, digitError, tribonacci]
    rw [abs_of_neg (by linarith : 1 - α < 0)]
    linarith
  have habs (n : ℕ) : |digitError α (n + 3)| ≤
      (2 + α - α ^ 2) * |digitError α n| + (2 - α) * |digitError α (n + 1)| := by
    rw [error_three α hα n]
    calc
      _ ≤ |(2 + α - α ^ 2) * digitError α n| +
          |(2 - α) * digitError α (n + 1)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hd]
  have hsub (k : ℕ) (hk : k ≤ L + 3) :
      ∑ n ∈ Finset.range k, |digitError α n| ≤
        ∑ n ∈ Finset.range (L + 3), |digitError α n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (by intro n _ _; exact abs_nonneg _)
  have hshift : ∑ n ∈ Finset.range L, |digitError α (n + 1)| ≤
      ∑ n ∈ Finset.range (L + 3), |digitError α n| := by
    have h := hsub (L + 1) (by omega)
    simpa [Finset.sum_range_succ', digitError, tribonacci] using h
  have htail : ∑ n ∈ Finset.range L, |digitError α (n + 3)| ≤
      ((2 + α - α ^ 2) + (2 - α)) *
        ∑ n ∈ Finset.range (L + 3), |digitError α n| := by
    calc
      _ ≤ ∑ n ∈ Finset.range L,
          ((2 + α - α ^ 2) * |digitError α n| +
            (2 - α) * |digitError α (n + 1)|) :=
        Finset.sum_le_sum (fun n _ => habs n)
      _ = (2 + α - α ^ 2) * (∑ n ∈ Finset.range L, |digitError α n|) +
          (2 - α) * (∑ n ∈ Finset.range L, |digitError α (n + 1)|) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
        have ha := mul_le_mul_of_nonneg_left (hsub L (by omega)) hc.le
        have hb := mul_le_mul_of_nonneg_left hshift hd.le
        nlinarith
  have htotal : (∑ n ∈ Finset.range (L + 3), |digitError α n|) =
      (∑ n ∈ Finset.range 3, |digitError α n|) +
        ∑ n ∈ Finset.range L, |digitError α (n + 3)| := by
    rw [show L + 3 = 3 + L by omega, Finset.sum_range_add]
    simp only [Nat.add_comm]
  have hn : 0 ≤ ∑ n ∈ Finset.range (L + 3), |digitError α n| :=
    Finset.sum_nonneg (fun n _ => abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hsum hn
  have hlarge : ∑ n ∈ Finset.range (L + 3), |digitError α n| ≤ 15 := by
    nlinarith
  exact (hsub L (by omega)).trans hlarge
private theorem error_not_both_zero (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    ¬ (digitError α n = 0 ∧ digitError α (n + 1) = 0) := by
  have ha : α * (α ^ 2 - α - 1) = 1 := by nlinarith [hα]
  have hq : 0 < α ^ 2 - α - 1 := by
    obtain ⟨hl, _⟩ := root_bounds α hα
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ α) h
    linarith
  induction n with
  | zero => norm_num [digitError, tribonacci]
  | succ n ih =>
    rintro ⟨hn, hn'⟩
    have hr := error_pair α hα n
    have hz : digitError α n = 0 := by
      simp only [Nat.add_assoc, Nat.reduceAdd] at hn hn'
      rw [hn, hn'] at hr
      nlinarith
    exact ih ⟨hz, hn⟩
private theorem signed_error_positive (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (σ : ℝ) (hσ : σ ≠ 0) (n : ℕ) :
    0 < σ * digitError α n ∨ 0 < σ * digitError α (n + 1) ∨
      0 < σ * digitError α (n + 2) := by
  obtain ⟨hl, _⟩ := root_bounds α hα
  have ha : α * (α ^ 2 - α - 1) = 1 := by nlinarith [hα]
  have hq : 0 < α ^ 2 - α - 1 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ α) h
    linarith
  have hp : 0 < α - 1 := by linarith
  by_contra! h
  obtain ⟨h0, h1, h2⟩ := h
  have hr : σ * digitError α (n + 2) + (α - 1) * (σ * digitError α (n + 1)) +
      (α ^ 2 - α - 1) * (σ * digitError α n) = 0 := by
    calc
      _ = σ * (digitError α (n + 2) + (α - 1) * digitError α (n + 1) +
          (α ^ 2 - α - 1) * digitError α n) := by ring
      _ = 0 := by rw [error_pair α hα n]; ring
  have hz0 : σ * digitError α n = 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hp.le h1
    nlinarith
  have hz1 : σ * digitError α (n + 1) = 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hq.le h0
    nlinarith
  exact error_not_both_zero α hα n
    ⟨(mul_eq_zero.mp hz0).resolve_left hσ, (mul_eq_zero.mp hz1).resolve_left hσ⟩
private theorem signed_error_infinite (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (σ : ℝ) (hσ : σ ≠ 0) : Set.Infinite {n : ℕ | 0 < σ * digitError α n} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  rcases signed_error_positive α hα σ hσ (n + 1) with h | h | h
  · exact ⟨n + 1, h, by omega⟩
  · exact ⟨n + 1 + 1, h, by omega⟩
  · exact ⟨n + 1 + 2, h, by omega⟩
private def insertDigit (w : List ℕ) (i : ℕ) : List ℕ :=
  (List.range (w.length + i + 1)).map fun j => w.getD j 0 + if j = i then 1 else 0
private theorem insertDigit_sum (w : List ℕ) (i : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (insertDigit w i).length, (insertDigit w i).getD j 0 * f j =
      (∑ j ∈ Finset.range w.length, w.getD j 0 * f j) + f i := by
  unfold insertDigit
  simp only [List.length_map, List.length_range]
  have he : (∑ j ∈ Finset.range (w.length + i + 1),
      ((List.range (w.length + i + 1)).map fun j =>
        w.getD j 0 + if j = i then 1 else 0).getD j 0 * f j) =
      ∑ j ∈ Finset.range (w.length + i + 1),
        (w.getD j 0 + if j = i then 1 else 0) * f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp
  rw [he]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  have hold : (∑ j ∈ Finset.range (w.length + i + 1), w.getD j 0 * f j) =
      ∑ j ∈ Finset.range w.length, w.getD j 0 * f j := by
    rw [Nat.add_assoc, Finset.sum_range_add]
    have hz : (∑ j ∈ Finset.range (i + 1), w.getD (w.length + j) 0 * f (w.length + j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [List.getD_eq_default _ _ (by omega), zero_mul]
    rw [hz, add_zero]
  rw [hold]
  simp [Finset.sum_ite_eq', Finset.mem_range]
private theorem insertDigit_binary (w : List ℕ) (i : ℕ)
    (hw : ∀ d ∈ w, d ≤ 1) (hi : w.getD i 0 = 0) :
    ∀ d ∈ insertDigit w i, d ≤ 1 := by
  intro d hd
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
  by_cases hj : j = i
  · subst j
    rw [hi]
    simp
  · simp only [ite_eq_right hj, add_zero]
    by_cases hlt : j < w.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hw _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
private theorem shiftedValue_sum (w : List ℕ) :
    tribonacciValue (0 :: w) = ∑ j ∈ Finset.range w.length, w.getD j 0 * tribonacci (j + 4) := by
  simp [tribonacciValue, Finset.sum_range_succ', Nat.add_assoc]
private theorem insertDigit_out (α : ℝ) (R : ℕ → List ℕ)
    (hR : ∀ n, IsTribonacciRepr (R n) n) (n i : ℕ) (hi : (R n).getD i 0 = 0) :
    (tribonacciValue (0 :: R (tribonacciValue (insertDigit (R n) i))) : ℝ) -
        α * tribonacciValue (insertDigit (R n) i) =
      (tribonacciValue (0 :: R n) : ℝ) - α * n + digitError α (i + 3) := by
  have hv := insertDigit_sum (R n) i (fun j => tribonacci (j + 3))
  change tribonacciValue (insertDigit (R n) i) = tribonacciValue (R n) + tribonacci (i + 3) at hv
  have hval : tribonacciValue (R n) = n := (hR n).2.2
  rw [hval] at hv
  have hs := insertDigit_sum (R n) i (fun j => tribonacci (j + 4))
  rw [← shiftedValue_sum, ← shiftedValue_sum] at hs
  have hb := insertDigit_binary (R n) i (hR n).1 hi
  rw [tribonacciValue_cons_zero_of_noncanonical _ _ _ hb rfl
    (hR (tribonacciValue (insertDigit (R n) i)))] at hs
  have hv' := congrArg (fun k : ℕ => (k : ℝ)) hv
  have hs' := congrArg (fun k : ℕ => (k : ℝ)) hs
  simp only [Nat.cast_add] at hv' hs'
  rw [hs', hv']
  simp only [digitError, Nat.add_assoc, Nat.reduceAdd]
  ring
private def successorError (α : ℝ) (R : ℕ → List ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  σ * ((tribonacciValue (0 :: R n) : ℝ) - α * n)
private theorem successorError_bound (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) (σ : ℝ) (n : ℕ) :
    |successorError α R σ n| ≤ |σ| * 15 := by
  have hval : tribonacciValue (R n) = n := (hR n).2.2
  have he : (tribonacciValue (0 :: R n) : ℝ) - α * n =
      ∑ j ∈ Finset.range (R n).length, ((R n).getD j 0 : ℝ) * digitError α (j + 3) := by
    calc
      _ = (tribonacciValue (0 :: R n) : ℝ) - α * tribonacciValue (R n) := by rw [hval]
      _ = _ := by
        rw [shiftedValue_sum]
        unfold tribonacciValue digitError
        push_cast
        simp only [Nat.add_assoc, Nat.reduceAdd, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hdigits (j : ℕ) : ((R n).getD j 0 : ℝ) ≤ 1 := by
    by_cases hj : j < (R n).length
    · rw [List.getD_eq_getElem _ _ hj]
      exact_mod_cast (hR n).1 _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      norm_num
  have htail : (∑ j ∈ Finset.range (R n).length, |digitError α (j + 3)|) ≤ 15 := by
    have hb := error_abs_sum_bound α hα ((R n).length + 3)
    rw [show (R n).length + 3 = 3 + (R n).length by omega, Finset.sum_range_add] at hb
    have hn : 0 ≤ ∑ j ∈ Finset.range 3, |digitError α j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    simpa only [Nat.add_comm] using (le_add_of_nonneg_left hn).trans hb
  have habs : |(tribonacciValue (0 :: R n) : ℝ) - α * n| ≤ 15 := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun j _ => ?_)).trans htail
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hdigits j)
  unfold successorError
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
private theorem successorError_no_max (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) (σ : ℝ) (hσ : σ ≠ 0)
    (n : ℕ) : ∃ m, successorError α R σ n < successorError α R σ m := by
  have hi : ∃ i, (R n).length ≤ i ∧ 0 < σ * digitError α (i + 3) := by
    rcases signed_error_positive α hα σ hσ ((R n).length + 3) with h | h | h
    · exact ⟨(R n).length, le_refl _, h⟩
    · refine ⟨(R n).length + 1, by omega, ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · refine ⟨(R n).length + 2, by omega, ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  obtain ⟨i, hi, hpos⟩ := hi
  have hz : (R n).getD i 0 = 0 := List.getD_eq_default _ _ hi
  refine ⟨tribonacciValue (insertDigit (R n) i), ?_⟩
  unfold successorError
  rw [insertDigit_out α R hR n i hz, mul_add]
  linarith
open scoped Classical in
private theorem records_infinite (f : ℕ → ℝ) (hf : ∀ n, ∃ m, f n < f m) :
    Set.Infinite {n | 0 < n ∧ ∀ m < n, f m < f n} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (a + 1)) f (by simp)
  obtain ⟨b, hb⟩ := hf k
  have hex : ∃ n, f k < f n := ⟨b, hb⟩
  let n := Nat.find hex
  have hn : f k < f n := Nat.find_spec hex
  have ha : a < n := by
    by_contra! h
    have := hmax n (Finset.mem_range.mpr (by omega))
    linarith
  refine ⟨n, ⟨by omega, ?_⟩, ha⟩
  intro m hm
  have hle : f m ≤ f k := le_of_not_gt (Nat.find_min hex hm)
  exact hle.trans_lt hn
open scoped Classical in
private theorem late_record_digit (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) (σ : ℝ) (hσ : σ ≠ 0)
    (i : ℕ) (hi : 0 < σ * digitError α (i + 3)) :
    ∃ N₀, ∀ N > N₀, (R (Nat.nth (fun n => 0 < n ∧
      ∀ m < n, successorError α R σ m < successorError α R σ n) N)).getD i 0 = 1 := by
  let f := successorError α R σ
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨|σ| * 15, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (le_abs_self _).trans (successorError_bound α hα R hR σ n)
  have hsup (n : ℕ) : f n ≤ sSup (Set.range f) := le_csSup hbdd (Set.mem_range_self n)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) hi)
  have hinf := records_infinite f (successorError_no_max α hα R hR σ hσ)
  refine ⟨a, fun N hN => ?_⟩
  let n := Nat.nth (fun n => 0 < n ∧ ∀ m < n, f m < f n) N
  have hrec : 0 < n ∧ ∀ m < n, f m < f n := Nat.nth_mem_of_infinite hinf N
  have hle : N ≤ n := (Nat.nth_strictMono hinf).id_le N
  have han : a < n := by omega
  have hsmall := hrec.2 a han
  have hd : (R n).getD i 0 ≤ 1 := by
    by_cases hlt : i < (R n).length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact (hR n).1 _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  by_contra hn
  have hz : (R n).getD i 0 = 0 := by
    change (R n).getD i 0 ≠ 1 at hn
    omega
  have he : f (tribonacciValue (insertDigit (R n) i)) = f n + σ * digitError α (i + 3) := by
    dsimp [f, successorError]
    rw [insertDigit_out α R hR n i hz, mul_add]
  have hupper := hsup (tribonacciValue (insertDigit (R n) i))
  linarith
private theorem signed_nth_ge_three (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (σ : ℝ) (hσ : σ ≠ 0) (t : ℕ) (ht : 1 < t) :
    3 ≤ Nat.nth (fun n => 0 < σ * digitError α n) (t - 1) := by
  have hinf := signed_error_infinite α hα σ hσ
  have hfirst := Nat.nth_mem_of_infinite hinf 0
  have htarget := Nat.nth_mem_of_infinite hinf (t - 1)
  have hlt := Nat.nth_strictMono hinf (show 0 < t - 1 by omega)
  have hnzero : Nat.nth (fun n => 0 < σ * digitError α n) 0 ≠ 0 := by
    intro h
    rw [h] at hfirst
    norm_num [digitError, tribonacci] at hfirst
  by_contra! hn
  have h1 : Nat.nth (fun n => 0 < σ * digitError α n) 0 = 1 := by omega
  have h2 : Nat.nth (fun n => 0 < σ * digitError α n) (t - 1) = 2 := by omega
  rw [h1] at hfirst
  rw [h2] at htarget
  norm_num [digitError, tribonacci] at hfirst htarget
  obtain ⟨hl, _⟩ := root_bounds α hα
  have := mul_nonpos_of_nonneg_of_nonpos hfirst.le (by linarith : 1 - α ≤ 0)
  linarith
private theorem signed_eventually_contains (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) (σ : ℝ) (hσ : σ ≠ 0)
    (t : ℕ) (ht : 1 < t) :
    ∃ N₀, ∀ N > N₀, (R (Nat.nth (fun n => 0 < n ∧
      ∀ m < n, successorError α R σ m < successorError α R σ n) N)).getD
        (Nat.nth (fun i => 0 < σ * digitError α i) (t - 1) - 3) 0 = 1 := by
  let j := Nat.nth (fun i => 0 < σ * digitError α i) (t - 1)
  have hj : 3 ≤ j := signed_nth_ge_three α hα σ hσ t ht
  have hp : 0 < σ * digitError α j :=
    Nat.nth_mem_of_infinite (signed_error_infinite α hα σ hσ) (t - 1)
  have he : j - 3 + 3 = j := by omega
  exact late_record_digit α hα R hR σ hσ (j - 3) (by simpa only [he] using hp)

/-- **Late records use $T_{P(t)}$ and $T_{Q(t)}$.** Let $T_n$ be the Tribonacci numbers
($T_0 = T_1 = 0$, $T_2 = 1$, $T_{n+3} = T_{n+2} + T_{n+1} + T_n$) and let $\alpha$ be a real
number with $\alpha^3 = \alpha^2 + \alpha + 1$. For each $n$ fix a Tribonacci representation
$R(n) = (r_0, r_1, \dots, r_{\ell-1})$ of $n$: digits in $\{0, 1\}$ with no three consecutive
ones and $n = \sum_i r_i T_{i+3}$. Let $\mathrm{out}(n) = \sum_i r_i T_{i+4}$ be the Tribonacci
successor of $n$. Call $n$ a positive record if $n > 0$ and
$\mathrm{out}(m) - \alpha m < \mathrm{out}(n) - \alpha n$ for every $m < n$, and a negative
record if $n > 0$ and $\mathrm{out}(n) - \alpha n < \mathrm{out}(m) - \alpha m$ for every
$m < n$. Let $P(1) < P(2) < \cdots$ list the indices $i$ with $T_{i+1} - \alpha T_i > 0$, and
$Q(1) < Q(2) < \cdots$ those with $T_{i+1} - \alpha T_i < 0$. Let $t > 1$. If
$n_0 < n_1 < \cdots$ are the positive records, there is $N_0$ such that for every $N > N_0$ the
representation $R(n_N)$ has digit $1$ at index $P(t) - 3$, that is, it uses $T_{P(t)}$. If
$n'_0 < n'_1 < \cdots$ are the negative records, there is $N_0$ such that for every $N > N_0$
the representation $R(n'_N)$ has digit $1$ at index $Q(t) - 3$, that is, it uses $T_{Q(t)}$.

The paper states part 3 for negative records with $P(t)$; following its remark that similar
statements hold for negative differences, it is read with $Q(t)$, since a negative record uses
only indices $i$ with $T_{i+1} - \alpha T_i < 0$ (Proposition 4, part 1).

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 3 (`jis-2025-25.5.4-prop-4`). -/
public theorem tribonacciSucc_record_eventually_contains (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n)
    (t : ℕ) (ht : 1 < t) :
    (∃ N₀, ∀ N > N₀, (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
        (tribonacciValue (0 :: R m) : ℝ) - α * m < tribonacciValue (0 :: R n) - α * n) N)).getD
      (Nat.nth (fun i => 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i) (t - 1) - 3) 0 = 1) ∧
    ∃ N₀, ∀ N > N₀, (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
        (tribonacciValue (0 :: R n) : ℝ) - α * n < tribonacciValue (0 :: R m) - α * m) N)).getD
      (Nat.nth (fun i => (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0) (t - 1) - 3) 0 = 1 := by
  constructor
  · simpa only [successorError, digitError, one_mul] using
      signed_eventually_contains α hα R hR 1 (by norm_num) t ht
  · simpa only [successorError, digitError, neg_one_mul, neg_lt_neg_iff, neg_pos] using
      signed_eventually_contains α hα R hR (-1) (by norm_num) t ht

end

end MetaMathlibExt
