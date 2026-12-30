/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Maya
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tableau growth with rational Maya weights

The column word of a standard tableau records the positive column index of each successive
entry. Its prefix counts are column heights: at every prefix they decrease weakly from left to
right. Adding at a white site preserves this condition because the active suffix contains the
preceding column but not the insertion column.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture* (Definitions 1.1–1.2 and the
  tableau growth operators in §3)][hikita2026stanleyStembridge].
-/

namespace StanleyStembridge

/-- A standard tableau encoded by the columns of its successive entries. Positivity fixes the
first column at one; the prefix inequalities say that every intermediate shape is a
Young diagram. -/
public structure GrowthTableau (n : ℕ) where
  /-- Column of each consecutive entry, from smallest to largest. -/
  word : List ℕ
  /-- There is one column index for each entry. -/
  length_eq : word.length = n
  /-- Column zero is a sentinel, not a cell. -/
  no_zero : 0 ∉ word
  /-- At every prefix the heights of consecutive positive columns are weakly decreasing. -/
  ballot : ∀ k j, (word.take k).count (j + 2) ≤ (word.take k).count (j + 1)
  deriving DecidableEq

namespace GrowthTableau

/-- The unique tableau with no cells. -/
@[expose] public def empty : GrowthTableau 0 := ⟨[], rfl, by simp, by simp⟩

/-- The occupied sites for threshold `r` are the origin and the columns of all entries larger
than `r`, equivalently the columns whose current top is larger than `r`. -/
@[expose] public def active {n : ℕ} (T : GrowthTableau n) (r : ℕ) : Finset ℕ :=
  insert 0 (T.word.drop r).toFinset

private theorem final_counts {n : ℕ} (T : GrowthTableau n) (r c : ℕ)
    (hc : c ∈ Maya.white (T.active r)) (j : ℕ) :
    (T.word ++ [c]).count (j + 2) ≤ (T.word ++ [c]).count (j + 1) := by
  have hbase := T.ballot T.word.length j
  rw [List.take_length] at hbase
  have hw := Finset.mem_sdiff.mp hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw.1
  by_cases he : d = j + 1
  · subst d
    have hseen : j + 1 ∈ T.word.drop r := by simpa [active] using hd
    have hnot : j + 2 ∉ T.word.drop r :=
      fun h => hw.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
    have hpos := List.count_pos_iff.mpr hseen
    have hz := List.count_eq_zero.mpr hnot
    have hprefix := T.ballot r j
    have split (i : ℕ) : T.word.count i = (T.word.take r).count i + (T.word.drop r).count i :=
      (congrArg (List.count i) (List.take_append_drop r T.word)).symm.trans List.count_append
    simp only [List.count_append, List.count_singleton]
    simp [split, hz]
    omega
  · have hne : d.succ ≠ j + 2 := by omega
    simp only [List.count_append, List.count_singleton]
    split_ifs <;> simp_all
    omega

/-- Insert the new largest entry at a white site. This is again a standard tableau. -/
@[expose] public def grow {n : ℕ} (T : GrowthTableau n) (r c : ℕ)
    (hc : c ∈ Maya.white (T.active r)) :
    GrowthTableau (n + 1) where
  word := T.word ++ [c]
  length_eq := by simp [T.length_eq]
  no_zero := by
    have h := (Finset.mem_sdiff.mp hc).2
    have hne : c ≠ 0 := fun he => h (he ▸ Finset.mem_insert_self ..)
    simp [T.no_zero, hne.symm]
  ballot k j := by
    by_cases hk : k ≤ T.word.length
    · rw [List.take_append_of_le_length hk]
      exact T.ballot k j
    · rw [List.take_of_length_le (by simp; omega)]
      exact final_counts T r c hc j

/-- The rational growth operator at threshold `r` on the vector space with standard tableaux
of size `n` as basis. Each permitted insertion is weighted by the corresponding Maya weight. -/
@[expose] public noncomputable def omegaAt {n : ℕ} (r : ℕ) :
    (GrowthTableau n →₀ ℚ) →ₗ[ℚ] (GrowthTableau (n + 1) →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun T => ∑ c : Maya.white (T.active r),
    Finsupp.single (T.grow r c c.property) (Maya.weight (T.active r) c)

/-- On a basis tableau the operator is the sum of its single-box extensions. -/
public theorem omegaAt_basis {n : ℕ} (r : ℕ) (T : GrowthTableau n) :
    omegaAt r (Finsupp.single T 1) = ∑ c : Maya.white (T.active r),
      Finsupp.single (T.grow r c c.property) (Maya.weight (T.active r) c) := by
  simp [omegaAt]

/-- A growth step at any threshold preserves coefficientwise nonnegativity. -/
public theorem omegaAt_nonneg {n : ℕ} (r : ℕ) (x : GrowthTableau n →₀ ℚ) (hx : ∀ T, 0 ≤ x T)
    (U : GrowthTableau (n + 1)) : 0 ≤ omegaAt r x U := by
  classical
  simp only [omegaAt, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun T _ => mul_nonneg (hx T) ?_
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Finsupp.single_apply]
  split
  · exact (Maya.weight_pos_of_mem_white (Finset.mem_insert_self ..) c.property).le
  · exact le_rfl

end GrowthTableau
end StanleyStembridge
