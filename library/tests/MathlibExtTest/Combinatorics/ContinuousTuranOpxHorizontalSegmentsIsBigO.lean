/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxHorizontalSegmentsIsBigO

/-!
# Tests for separated horizontal segments

The first family is empty. The second has two segments of different lengths, a degenerate
segment, and heights that are not monotone in the order of the intervals.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxHorizontalSegmentsIsBigO

open MetaMathlibExt Set

example : (fun n : ℝ => opx n ∅) =O[Filter.atTop] (fun n : ℝ => n) := by
  simpa using opx_horizontal_segments_isBigO (k := 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

example : (fun n : ℝ => opx n (Icc (-4) (-2) ×ˢ {3} ∪ Icc 0 0 ×ˢ {-1} ∪ Icc 1 4 ×ˢ {2}))
    =O[Filter.atTop] (fun n : ℝ => n) := by
  let a : Fin 3 → ℝ := ![-4, 0, 1]
  let b : Fin 3 → ℝ := ![-2, 0, 4]
  let y : Fin 3 → ℝ := ![3, -1, 2]
  have hab (i : Fin 3) : a i ≤ b i := by fin_cases i <;> norm_num [a, b]
  have hx (i j : Fin 3) (h : i ≠ j) : Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> norm_num [a, b, Set.mem_Icc] at * <;> linarith
  have hy : Function.Injective y := by
    intro i j he
    fin_cases i <;> fin_cases j <;> norm_num [y] at *
  have he : (⋃ i, Icc (a i) (b i) ×ˢ {y i}) =
      Icc (-4) (-2) ×ˢ {3} ∪ Icc 0 0 ×ˢ {-1} ∪ Icc 1 4 ×ˢ {2} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  simpa only [he] using opx_horizontal_segments_isBigO a b y hab hx hy

end MathlibExtTest.Combinatorics.ContinuousTuranOpxHorizontalSegmentsIsBigO
