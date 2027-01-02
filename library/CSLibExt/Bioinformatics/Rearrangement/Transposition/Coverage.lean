/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersI
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersII
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersIII
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersIV
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersV
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersVI
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersVII
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersVIII
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersIX
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.OrdersX

/-!
# Coverage of the local certificates

Every order formed by merging two or three triples has a checked plan whenever each gap
of the distinguished triple is crossed.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges

/-- Every relative order of two backward triples passes the coverage test. -/
theorem six_valid : sixOrders.all (passes 6) = true := by decide

private theorem nine_valid : nineOrders.all (passes 9) = true := by
  have eq : sixOrders = [[0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 3, 4, 2, 5], [0, 1, 3, 4, 5,
      2], [0, 3, 1, 2, 4, 5], [0, 3, 1, 4, 2, 5], [0, 3, 1, 4, 5, 2], [0, 3, 4, 1, 2, 5], [0, 3, 4,
      1, 5, 2], [0, 3, 4, 5, 1, 2], [3, 0, 1, 2, 4, 5], [3, 0, 1, 4, 2, 5], [3, 0, 1, 4, 5, 2], [3,
      0, 4, 1, 2, 5], [3, 0, 4, 1, 5, 2], [3, 0, 4, 5, 1, 2], [3, 4, 0, 1, 2, 5], [3, 4, 0, 1, 5,
      2], [3, 4, 0, 5, 1, 2], [3, 4, 5, 0, 1, 2]] := by
    decide
  simp only [nineOrders, eq, List.flatMap_cons, List.flatMap_nil, List.all_nil, List.all_append,
      nine0, nine1, nine2, nine3, nine4, nine5, nine6, nine7, nine8, nine9, nine10, nine11, nine12,
      nine13, nine14, nine15, nine16, nine17, nine18, nine19, Bool.and_self]

/-- For every required ordering of two or three triples there is a checked three-cut witness. -/
theorem find_checked_plan {k : ℕ} {ord : List ℕ} (ho : (k = 6 ∧ ord ∈ sixOrders) ∨
    (k = 9 ∧ ord ∈ nineOrders))
    (hn : needed k ord = true) : ∃ a b c, checkState (groupState k ord) a b c = true := by
  have h : passes k ord = true := by
    rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact List.all_eq_true.1 six_valid ord h
    · exact List.all_eq_true.1 nine_valid ord h
  cases eq : chooseCuts ord with
  | none => simp [passes, hn, eq] at h
  | some v => exact ⟨v.1, v.2.1, v.2.2, by simpa [passes, hn, eq] using h⟩

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges
