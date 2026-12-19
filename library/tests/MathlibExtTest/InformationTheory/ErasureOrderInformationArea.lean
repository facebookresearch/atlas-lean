/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureOrderInformationArea
import Mathlib.Tactic

/-! # Bit ambiguity averaged over erasure patterns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161. Vadhan asks about ordinary minimum weight, dimension and systematic coordinate projections. The incremental ambiguity criterion and area identity are derived here. -/

open MathlibExt.InformationTheory.ErasureOrderInformationArea Finset Submodule Module
namespace ErasureOrderInformationAreaTest

-- A systematic pair (a,b) plus the redundant symbol a+b. Any two reveal the remaining one.
private abbrev V := Fin 2 → ℚ
private def columns : Fin 3 → V := ![![1,0],![0,1],![1,1]]
example : ¬ Ambiguous (K := ℚ) columns {0,1} 2 := by
  rintro ⟨f,h,e,ne⟩
  have H : columns 2 = columns 0 + columns 1 := by funext i; fin_cases i <;> norm_num [columns]
  exact ne (by rw [H,f.map_add,h.map_add,e 0 (by simp),e 1 (by simp)])

-- Given just the first symbol, the other two are genuinely ambiguous: choosing the second
-- coordinate as functional gives an explicit competitor to the zero functional.
example : Ambiguous (K := ℚ) columns {0} 2 := by
  refine ⟨LinearMap.proj 1,0,?_,?_⟩
  · intro j hj; obtain rfl := mem_singleton.mp hj; norm_num [columns]
  · norm_num [columns]

private theorem sum_col : columns 2 = columns 0 + columns 1 := by
  funext i; fin_cases i <;> norm_num [columns]

-- Revealed first, the redundant symbol is ambiguous.
example : Ambiguous (K := ℚ) columns ∅ 2 := by
  refine ⟨LinearMap.proj 0, 0, by simp, ?_⟩
  norm_num [columns]

-- Both orders below have the indicators `1, 1, 0`: the last symbol adds nothing. Both totals
-- are two, the rank of the columns.
example : gain (K := ℚ) columns ∅ [0, 1, 2] = 2 ∧ gain (K := ℚ) columns ∅ [2, 1, 0] = 2 := by
  have m0 : columns 0 ∉ seen (K := ℚ) columns ∅ := by
    rw [← criterion]; exact ⟨LinearMap.proj 0, 0, by simp, by norm_num [columns]⟩
  have m1 : columns 1 ∉ seen (K := ℚ) columns {0} := by
    rw [← criterion]
    refine ⟨LinearMap.proj 1, 0, ?_, by norm_num [columns]⟩
    intro j hj; obtain rfl := mem_singleton.mp hj; norm_num [columns]
  have m2 : columns 2 ∈ seen (K := ℚ) columns {1, 0} := by
    rw [sum_col]
    exact add_mem (subset_span ⟨0, by simp, rfl⟩) (subset_span ⟨1, by simp, rfl⟩)
  have m2' : columns 2 ∉ seen (K := ℚ) columns ∅ := by
    rw [← criterion]; exact ⟨LinearMap.proj 0, 0, by simp, by norm_num [columns]⟩
  have m1' : columns 1 ∉ seen (K := ℚ) columns {2} := by
    rw [← criterion]
    refine ⟨LinearMap.proj 1, LinearMap.proj 0, ?_, by norm_num [columns]⟩
    intro j hj; obtain rfl := mem_singleton.mp hj; norm_num [columns]
  have m0' : columns 0 ∈ seen (K := ℚ) columns {1, 2} := by
    have : columns 0 = columns 2 - columns 1 := by rw [sum_col]; abel
    rw [this]
    exact sub_mem (subset_span ⟨2, by simp, rfl⟩) (subset_span ⟨1, by simp, rfl⟩)
  exact ⟨by simp [gain, m0, m1, m2], by simp [gain, m2', m1', m0']⟩

-- A repeated first column `e₁, e₁, e₂`. The orders `0, 1, 2` and `0, 2, 1` have the different
-- indicators `1, 0, 1` and `1, 1, 0`.
private def repeated : Fin 3 → V := ![![1,0],![1,0],![0,1]]

private theorem ambiguous_empty : Ambiguous (K := ℚ) repeated ∅ 0 :=
  ⟨LinearMap.proj 0, 0, by simp, by norm_num [repeated]⟩

private theorem not_ambiguous_copy (S : Finset (Fin 3)) (h : 0 ∈ S) :
    ¬ Ambiguous (K := ℚ) repeated S 1 := by
  rintro ⟨a, b, eq, ne⟩
  exact ne (eq 0 h)

private theorem ambiguous_second (S : Finset (Fin 3)) (h : 2 ∉ S) :
    Ambiguous (K := ℚ) repeated S 2 := by
  refine ⟨LinearMap.proj 1, 0, ?_, by norm_num [repeated]⟩
  intro j hj
  fin_cases j
  · norm_num [repeated]
  · norm_num [repeated]
  · exact absurd hj h

example : (Ambiguous (K := ℚ) repeated ∅ 0 ∧ ¬ Ambiguous (K := ℚ) repeated {0} 1 ∧
      Ambiguous (K := ℚ) repeated {0, 1} 2) ∧
    (Ambiguous (K := ℚ) repeated ∅ 0 ∧ Ambiguous (K := ℚ) repeated {0} 2 ∧
      ¬ Ambiguous (K := ℚ) repeated {0, 2} 1) :=
  ⟨⟨ambiguous_empty, not_ambiguous_copy _ (by decide), ambiguous_second _ (by decide)⟩,
    ambiguous_empty, ambiguous_second _ (by decide), not_ambiguous_copy _ (by decide)⟩

-- The totals of these two orders agree by `area`, without computing them.
example : gain (K := ℚ) repeated ∅ [0, 1, 2] = gain (K := ℚ) repeated ∅ [0, 2, 1] := by
  have a := area (K := ℚ) repeated ∅ [0, 1, 2]
  have b := area (K := ℚ) repeated ∅ [0, 2, 1]
  have e : (∅ : Finset (Fin 3)) ∪ [0, 1, 2].toFinset = ∅ ∪ [0, 2, 1].toFinset := by decide
  rw [e] at a
  exact Nat.add_left_cancel (a.trans b.symm)

-- Repeated column over `ℚ`: two copies of `1`. Along the identity order the first copy is
-- ambiguous and the second is not, and `levels` gives total rank one.
private def twice : Fin 2 → ℚ := ![1, 1]

open Classical in
example : (∑ j : Fin 2, ∑ _r : Unit,
    if Ambiguous (K := ℚ) twice ((List.ofFn (Equiv.refl (Fin 2))).take j.val).toFinset
      ((Equiv.refl (Fin 2)) j) then (1 : ℚ) else 0) = 1 := by
  rw [levels (K := ℚ) (fun _ => 1) (by simp) twice (fun _ => Equiv.refl (Fin 2))]
  have : seen (K := ℚ) twice univ = span ℚ {1} := by
    unfold seen; congr 1; ext x; simp [twice]
  rw [this, finrank_span_singleton one_ne_zero]; norm_num

example : Ambiguous (K := ℚ) twice ∅ 0 ∧ ¬ Ambiguous (K := ℚ) twice {0} 1 := by
  rw [criterion, criterion]
  refine ⟨?_, ?_⟩
  · simp [seen, twice]
  · exact not_not.mpr (subset_span ⟨0, by simp, by simp [twice]⟩)

end ErasureOrderInformationAreaTest
