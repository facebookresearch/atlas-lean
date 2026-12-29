/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ExtendSmall
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ExtendFifteen
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ExtendSixteen
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.FifteenToTwentyA
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.FifteenToTwentyB
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.FifteenToTwentyC
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyA
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyB
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyC
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyD
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyE
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyF
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyG
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyH
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneA
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneB
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneC
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneD
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneE
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneF
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneG
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixteenToTwentyOneH

/-!
# Assembling the extension tables

For a fixed edge cap, subtract the core and root edges to obtain the row budget. Each source
representative has its own list of relabeling entries for the complete extension search at that
budget.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- For the fixed edge cap `cap`, each source matrix `r` in `ps` admits a list of entries
certifying the complete extension search into `cs` for `d` rows of sizes in `[d - 1, k)` with
budget `cap - (arcs r / 2 + d)`. -/
def Steps (ps cs : List (Array ℕ)) (k d cap : ℕ) : Prop :=
  ∀ r ∈ ps, Extension r k d (cap - (arcs r / 2 + d)) cs

/-- Transport a checked extension to the budget obtained by counting arcs, using `Eq.mpr`. -/
private theorem adjust {r : Array ℕ} {cs : List (Array ℕ)} {k d cap room : ℕ}
    (h : Extension r k d room cs) (he : cap - (arcs r / 2 + d) = room) :
    Extension r k d (cap - (arcs r / 2 + d)) cs :=
  Eq.mpr (congrFun (congrArg (Extension r k d) he) cs) h

/-- For each member of `c8` with 20 ordered edges there is a list of entries certifying the
complete four-row extension search into `c13` with rows of size three and edge cap 26. -/
theorem step8To13 (r : Array ℕ) (h : r ∈ c8) (he : arcs r = 20) :
    Extension r 4 4 (26 - (arcs r / 2 + 4)) c13 := by
  have hall : c8.all (fun a => arcs a != 20 || a == c8[0]!) = true := by decide +kernel
  have eq : r = c8[0]! := by simpa [he] using List.all_eq_true.mp hall r h
  rw [eq]
  exact adjust extend8To13_0 (by decide +kernel)

/-- For each member of `c11` there is a list of entries certifying the complete extension
search into `c15` with root degree 3, row sizes in `[2, 5)` and edge cap 26. -/
theorem steps11To15 : Steps c11 c15 5 3 26 := by
  intro r hr
  simp only [c11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adjust extend11To15_0 (by decide +kernel)
  · exact adjust extend11To15_1 (by decide +kernel)
  · exact adjust extend11To15_2 (by decide +kernel)
  · exact adjust extend11To15_3 (by decide +kernel)
  · exact adjust extend11To15_4 (by decide +kernel)
  · exact adjust extend11To15_5 (by decide +kernel)
  · exact adjust extend11To15_6 (by decide +kernel)

/-- For each member of `c12` there is a list of entries certifying the complete extension
search into `c15` with root degree 2, row sizes in `[1, 5)` and edge cap 26. -/
theorem steps12To15 : Steps c12 c15 5 2 26 := by
  intro r hr
  simp only [c12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact adjust extend12To15_0 (by decide +kernel)
  · exact adjust extend12To15_1 (by decide +kernel)
  · exact adjust extend12To15_2 (by decide +kernel)

/-- For each member of `c13` there is a list of entries certifying the complete extension
search into `c16` with root degree 2, row sizes in `[1, 5)` and edge cap 33. -/
theorem steps13To16 : Steps c13 c16 5 2 33 := by
  intro r hr
  simp only [c13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact adjust extend13To16_0 (by decide +kernel)

/-- For each member of `c15` there is a list of entries certifying the complete extension
search into `c20` with root degree 4, row sizes in `[3, 6)` and edge cap 44. -/
theorem steps15To20 : Steps c15 c20 6 4 44 := by
  intro r hr
  simp only [c15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adjust extend15To20_0 (by decide +kernel)
  · exact adjust extend15To20_1 (by decide +kernel)
  · exact adjust extend15To20_2 (by decide +kernel)
  · exact adjust extend15To20_3 (by decide +kernel)
  · exact adjust extend15To20_4 (by decide +kernel)
  · exact adjust extend15To20_5 (by decide +kernel)
  · exact adjust extend15To20_6 (by decide +kernel)
  · exact adjust extend15To20_7 (by decide +kernel)

/-- For each member of `c16` there is a list of entries certifying the complete extension
search into `c20` with root degree 3, row sizes in `[2, 6)` and edge cap 44. -/
theorem steps16To20 : Steps c16 c20 6 3 44 := by
  intro r hr
  simp only [c16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adjust extend16To20_0 (by decide +kernel)
  · exact adjust extend16To20_1 (by decide +kernel)
  · exact adjust extend16To20_2 (by decide +kernel)
  · exact adjust extend16To20_3 (by decide +kernel)
  · exact adjust extend16To20_4 (by decide +kernel)
  · exact adjust extend16To20_5 (by decide +kernel)
  · exact adjust extend16To20_6 (by decide +kernel)
  · exact adjust extend16To20_7 (by decide +kernel)
  · exact adjust extend16To20_8 (by decide +kernel)
  · exact adjust extend16To20_9 (by decide +kernel)
  · exact adjust extend16To20_10 (by decide +kernel)
  · exact adjust extend16To20_11 (by decide +kernel)
  · exact adjust extend16To20_12 (by decide +kernel)
  · exact adjust extend16To20_13 (by decide +kernel)
  · exact adjust extend16To20_14 (by decide +kernel)
  · exact adjust extend16To20_15 (by decide +kernel)
  · exact adjust extend16To20_16 (by decide +kernel)
  · exact adjust extend16To20_17 (by decide +kernel)
  · exact adjust extend16To20_18 (by decide +kernel)
  · exact adjust extend16To20_19 (by decide +kernel)
  · exact adjust extend16To20_20 (by decide +kernel)
  · exact adjust extend16To20_21 (by decide +kernel)
  · exact adjust extend16To20_22 (by decide +kernel)
  · exact adjust extend16To20_23 (by decide +kernel)
  · exact adjust extend16To20_24 (by decide +kernel)
  · exact adjust extend16To20_25 (by decide +kernel)
  · exact adjust extend16To20_26 (by decide +kernel)
  · exact adjust extend16To20_27 (by decide +kernel)
  · exact adjust extend16To20_28 (by decide +kernel)
  · exact adjust extend16To20_29 (by decide +kernel)
  · exact adjust extend16To20_30 (by decide +kernel)
  · exact adjust extend16To20_31 (by decide +kernel)
  · exact adjust extend16To20_32 (by decide +kernel)
  · exact adjust extend16To20_33 (by decide +kernel)
  · exact adjust extend16To20_34 (by decide +kernel)
  · exact adjust extend16To20_35 (by decide +kernel)
  · exact adjust extend16To20_36 (by decide +kernel)
  · exact adjust extend16To20_37 (by decide +kernel)
  · exact adjust extend16To20_38 (by decide +kernel)
  · exact adjust extend16To20_39 (by decide +kernel)
  · exact adjust extend16To20_40 (by decide +kernel)
  · exact adjust extend16To20_41 (by decide +kernel)
  · exact adjust extend16To20_42 (by decide +kernel)
  · exact adjust extend16To20_43 (by decide +kernel)

/-- For each member of `c16` there is a list of entries certifying the complete extension
search into `c21` with root degree 4, row sizes in `[3, 6)` and edge cap 51. -/
theorem steps16To21 : Steps c16 c21 6 4 51 := by
  intro r hr
  simp only [c16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adjust extend16To21_0 (by decide +kernel)
  · exact adjust extend16To21_1 (by decide +kernel)
  · exact adjust extend16To21_2 (by decide +kernel)
  · exact adjust extend16To21_3 (by decide +kernel)
  · exact adjust extend16To21_4 (by decide +kernel)
  · exact adjust extend16To21_5 (by decide +kernel)
  · exact adjust extend16To21_6 (by decide +kernel)
  · exact adjust extend16To21_7 (by decide +kernel)
  · exact adjust extend16To21_8 (by decide +kernel)
  · exact adjust extend16To21_9 (by decide +kernel)
  · exact adjust extend16To21_10 (by decide +kernel)
  · exact adjust extend16To21_11 (by decide +kernel)
  · exact adjust extend16To21_12 (by decide +kernel)
  · exact adjust extend16To21_13 (by decide +kernel)
  · exact adjust extend16To21_14 (by decide +kernel)
  · exact adjust extend16To21_15 (by decide +kernel)
  · exact adjust extend16To21_16 (by decide +kernel)
  · exact adjust extend16To21_17 (by decide +kernel)
  · exact adjust extend16To21_18 (by decide +kernel)
  · exact adjust extend16To21_19 (by decide +kernel)
  · exact adjust extend16To21_20 (by decide +kernel)
  · exact adjust extend16To21_21 (by decide +kernel)
  · exact adjust extend16To21_22 (by decide +kernel)
  · exact adjust extend16To21_23 (by decide +kernel)
  · exact adjust extend16To21_24 (by decide +kernel)
  · exact adjust extend16To21_25 (by decide +kernel)
  · exact adjust extend16To21_26 (by decide +kernel)
  · exact adjust extend16To21_27 (by decide +kernel)
  · exact adjust extend16To21_28 (by decide +kernel)
  · exact adjust extend16To21_29 (by decide +kernel)
  · exact adjust extend16To21_30 (by decide +kernel)
  · exact adjust extend16To21_31 (by decide +kernel)
  · exact adjust extend16To21_32 (by decide +kernel)
  · exact adjust extend16To21_33 (by decide +kernel)
  · exact adjust extend16To21_34 (by decide +kernel)
  · exact adjust extend16To21_35 (by decide +kernel)
  · exact adjust extend16To21_36 (by decide +kernel)
  · exact adjust extend16To21_37 (by decide +kernel)
  · exact adjust extend16To21_38 (by decide +kernel)
  · exact adjust extend16To21_39 (by decide +kernel)
  · exact adjust extend16To21_40 (by decide +kernel)
  · exact adjust extend16To21_41 (by decide +kernel)
  · exact adjust extend16To21_42 (by decide +kernel)
  · exact adjust extend16To21_43 (by decide +kernel)

set_option maxHeartbeats 7000000 in
-- Compare the ordered edge counts for the 44 possible cores.
/-- Every matrix in `c16` has at least 64 ordered edges. -/
theorem arcs16 (r : Array ℕ) (hr : r ∈ c16) : 64 ≤ arcs r := by
  have h : c16.all (fun a => decide (64 ≤ arcs a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

set_option maxHeartbeats 7000000 in
-- Compute the ordered edge counts of all fifteen representatives.
/-- Every matrix in `c20` has 88 ordered edges. -/
theorem arcs20 (r : Array ℕ) (hr : r ∈ c20) : arcs r = 88 := by
  have h : c20.all (fun a => decide (arcs a = 88)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- Every matrix in `c21` has 102 ordered edges. -/
theorem arcs21 (r : Array ℕ) (hr : r ∈ c21) : arcs r = 102 := by
  have h : c21.all (fun a => decide (arcs a = 102)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
