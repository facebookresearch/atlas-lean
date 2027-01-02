/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval and a progression with large integer step

We compare sums and differences by counting cross-differences with positive step index.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
  with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58,
  pp. 1–24, Lemma 17 (p. 18). https://math.colgate.edu/~integers/aa58/aa58.pdf
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- **A nonnegative real outside the natural casts is not an integer cast.** If a nonnegative
real number $x$ is not the cast of any natural number, then it is not the cast of any integer. -/
public theorem not_int_of_not_nat (x : ℝ) (hx : 0 ≤ x)
    (hxN : x ∉ Set.range ((↑) : ℕ → ℝ)) (k : ℤ) : x ≠ k := by
  rintro rfl
  have hk : 0 ≤ k := by exact_mod_cast hx
  exact hxN ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg hk⟩

/-- **Signed count.** If $0\in A$ and $S\subseteq(A-A)_{>0}$, then $2|S|+1\le|A-A|$. -/
public theorem signed_card_le (A S : Finset ℝ) (hzero : 0 ∈ A)
    (hS : S ⊆ A - A) (hpos : ∀ z ∈ S, 0 < z) :
    2 * S.card + 1 ≤ (A - A).card := by
  classical
  have h0 : 0 ∉ S := fun hz => lt_irrefl _ (hpos 0 hz)
  have hSN : Disjoint S (-S) := by
    refine Finset.disjoint_left.mpr fun z hz hn => ?_
    exact (neg_lt_zero.mpr (hpos z hz)).not_ge (hpos _ (Finset.mem_neg'.mp hn)).le
  have hsub : insert 0 (S ∪ -S) ⊆ A - A := by
    refine Finset.insert_subset (Finset.Nonempty.zero_mem_sub ⟨0, hzero⟩)
      (Finset.union_subset hS ?_)
    simpa only [neg_sub] using Finset.neg_subset_neg hS
  have h := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp [Finset.mem_neg', h0]),
    Finset.card_union_of_disjoint hSN, Finset.card_neg, ← two_mul] at h

/-- **Sumset bound.** For $A=I_n\cup J(x,m,d)$, $|A+A|\le\max(2n-1,0)+n(m+1)+2m+1$. -/
public theorem sum_card_le (n m : ℕ) (x d : ℝ) :
    ((realIntervalSet n ∪ realAPSet x m d) +
      (realIntervalSet n ∪ realAPSet x m d)).card ≤
      (2 * n - 1) + n * (m + 1) + (2 * m + 1) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet x m d
  have hI : I + I ⊆ realIntervalSet (2 * n - 1) := by
    simp only [Finset.add_subset_iff, I, realIntervalSet, Finset.forall_mem_image, Finset.mem_range]
    intro i hi j hj
    exact Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), Nat.cast_add i j⟩
  have hJ : J + J ⊆ realAPSet (2 * x) (2 * m) d := by
    simp only [Finset.add_subset_iff, J, realAPSet, Finset.forall_mem_image, Finset.mem_range]
    intro i hi j hj
    exact Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
  have hAP (a : ℝ) (k : ℕ) : (realAPSet a k d).card ≤ k + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have h₀ := (Finset.card_le_card hI).trans_eq (card_realIntervalSet _)
  have h₁ : (I + J).card ≤ n * (m + 1) :=
    Finset.card_add_le.trans (Nat.mul_le_mul (card_realIntervalSet n).le (hAP x m))
  have h₂ := (Finset.card_le_card hJ).trans (hAP _ _)
  change ((I ∪ J) + (I ∪ J)).card ≤ _
  rw [Finset.union_add, Finset.add_union, Finset.add_union, add_comm J I,
    ← Finset.union_assoc, Finset.union_right_idem]
  exact (Finset.card_union_le _ _).trans <| add_le_add
    ((Finset.card_union_le _ _).trans (add_le_add h₀ h₁)) h₂

/-- **Interval plus progression with non-integer start and integer step at least $n$ is not MSTD.**
Let $n \ge 3$, $m \ge 2$ and $d \ge n$ be natural numbers, and let $x$ be a real number with
$0 < x < n - 1$ that is not a natural number. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 17
(`integers-2026-A58-lem-17`). -/
public theorem not_isMSTDSet_intervalAP_overlap_large_diff (n m d : ℕ) (x : ℝ) (hn : 3 ≤ n)
    (hm : 2 ≤ m) (hd : n ≤ d)
    (hxN : x ∉ Set.range ((↑) : ℕ → ℝ)) (hx₀ : 0 < x) (hx₁ : x < (n : ℝ) - 1) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m (d : ℝ)) := by
  classical
  let A := realIntervalSet n ∪ realAPSet x m (d : ℝ)
  let P := (Finset.range (n - 1)).image fun i : ℕ => (i : ℝ) + 1
  let Q := (Finset.range m).image fun j : ℕ => ((j : ℝ) + 1) * d
  let C := (Finset.range n ×ˢ Finset.range m).image
    fun p : ℕ × ℕ => x + ((p.2 : ℝ) + 1) * d - p.1
  have hdn : (n : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith only [hx₀, hx₁, hdn]
  have hstep (j : ℕ) : (n : ℝ) ≤ ((j : ℝ) + 1) * d :=
    hdn.trans (le_mul_of_one_le_left hdpos.le (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have memI (i : ℕ) (hi : i < n) : (i : ℝ) ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  have memJ (j : ℕ) (hj : j ≤ m) : x + j * (d : ℝ) ∈ A :=
    Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hzero : 0 ∈ A := by simpa using memI 0 (by omega)
  have hP : P.card = n - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact_mod_cast add_right_cancel h
  have hQ : Q.card = m := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact_mod_cast add_right_cancel (mul_right_cancel₀ (ne_of_gt hdpos) h)
  have hC : C.card = n * m := by
    rw [Finset.card_image_iff.mpr ?_, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro p hp q hq heq
    have hp' := (Finset.mem_range.mp (Finset.mem_product.mp hp).1).trans_le hd
    have hq' := (Finset.mem_range.mp (Finset.mem_product.mp hq).1).trans_le hd
    have eq : (p.2 + 1) * d + q.1 = (q.2 + 1) * d + p.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_assoc x, add_assoc x] at heq
      exact_mod_cast add_left_cancel heq
    -- Both interval indices are smaller than the step, so reduction modulo d recovers them.
    have h₁ : q.1 = p.1 := by
      simpa only [Nat.mul_add_mod_of_lt hq', Nat.mul_add_mod_of_lt hp'] using congrArg (· % d) eq
    rw [h₁] at eq
    have h₂ := Nat.mul_right_cancel (Nat.cast_pos.mp hdpos) (Nat.add_right_cancel eq)
    exact Prod.ext h₁.symm (Nat.add_right_cancel h₂)
  have hPQ : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun z hp hq => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hq
    have hiR : (i : ℝ) + 1 < n := by
      exact_mod_cast Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hi)
    exact hiR.not_ge ((hstep j).trans_eq heq)
  have hdisj : Disjoint (P ∪ Q) C := by
    refine Finset.disjoint_left.mpr fun z hz hc => ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, (k : ℝ) = z := by
      rcases Finset.mem_union.mp hz with hp | hq
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i + 1, by simp⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨(i + 1) * d, by simp⟩
    obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hc
    apply not_int_of_not_nat x hx₀.le hxN (k - (p.2 + 1) * d + p.1)
    push_cast
    linarith only [heq]
  have hdiffs : ∀ z ∈ (P ∪ Q) ∪ C, z ∈ A - A ∧ 0 < z := by
    simp only [Finset.forall_mem_union, P, Q, C, Finset.forall_mem_image, Finset.mem_product,
      Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      refine ⟨Finset.subset_sub_left hzero ?_, by positivity⟩
      simpa using memI (i + 1) (Nat.lt_sub_iff_add_lt.mp hi)
    · intro j hj
      have hxA : x ∈ A := by simpa using memJ 0 (Nat.zero_le m)
      refine ⟨?_, by positivity⟩
      simpa using Finset.sub_mem_sub (memJ (j + 1) hj) hxA
    · rintro ⟨a, j⟩ ⟨ha, hj⟩
      refine ⟨?_, sub_pos.mpr ?_⟩
      · simpa using Finset.sub_mem_sub (memJ (j + 1) hj) (memI a ha)
      · exact (Nat.cast_lt.mpr ha).trans_le ((hstep j).trans (le_add_of_nonneg_left hx₀.le))
  have hdiff := signed_card_le A ((P ∪ Q) ∪ C) hzero
    (fun _ hz => (hdiffs _ hz).1) (fun _ hz => (hdiffs _ hz).2)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint hPQ, hP, hQ, hC] at hdiff
  have hsum := sum_card_le n m x (d : ℝ)
  change (A + A).card ≤ (2 * n - 1) + n * (m + 1) + (2 * m + 1) at hsum
  have hnm := Nat.mul_le_mul_left n hm
  rw [Nat.mul_add, Nat.mul_one] at hsum
  rw [Nat.mul_comm n 2, two_mul] at hnm
  change ¬ (A - A).card < (A + A).card
  omega

end MetaMathlibExt
