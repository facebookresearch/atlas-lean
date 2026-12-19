/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeSatDecPolyManyOneRedGraphColoringCFourCFiveFree
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

/-- The reduction supplies a polynomial-time function preserving both answers. -/
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      (∀ x, Cslib.CookLevin.satDec x = graphColoringCFourCFiveFreeDec (reduce x)) :=
  satDec_polyManyOneRed_graphColoringCFourCFiveFree

open Cslib.CookLevin

/-- A nonempty satisfiable formula and a contradictory formula produce opposite answers. -/
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      graphColoringCFourCFiveFreeDec (reduce (encodeCNF [[(0, true)]])) = true ∧
      graphColoringCFourCFiveFreeDec
        (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨reduce, hp, hc⟩ := satDec_polyManyOneRed_graphColoringCFourCFiveFree
  refine ⟨reduce, hp, ?_, ?_⟩
  · rw [← hc]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_singleton] at hC
    subst C
    exact ⟨0, true, by simp, rfl⟩
  · rw [← hc, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨y, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)

/-- An accepted nonempty SAT instance yields a decoded graph satisfying every restriction. -/
example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    ∃ i : GraphColoring.GraphColoringInstance,
      MetaMathlibExt.BitstringEncoding.bitDecode
        (reduce (encodeCNF [[(0, true)]])) = some i ∧
      GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
      ¬ (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph i) ∧
      ¬ (SimpleGraph.cycleGraph 5).IsIndContained (GraphColoring.Graph i) ∧
      GraphColoring.GraphColoringFeasible i := by
  obtain ⟨reduce, hp, hc⟩ := satDec_polyManyOneRed_graphColoringCFourCFiveFree
  have hs : satDec (encodeCNF [[(0, true)]]) = true := by
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_singleton] at hC
    subst C
    exact ⟨0, true, by simp, rfl⟩
  rw [hc] at hs
  cases hd : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) (reduce (encodeCNF [[(0, true)]])) with
  | none => simp [graphColoringCFourCFiveFreeDec, hd] at hs
  | some i =>
    have hi : WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
      simpa only [graphColoringCFourCFiveFreeDec, hd, decide_eq_true_eq] using hs
    exact ⟨reduce, hp, i, hd, hi.1.1, hi.1.2.1.1, hi.1.2.1.2,
      hi.1.2.2.1, hi.1.2.2.2, hi.2⟩

/-- Invalid input is rejected on both sides of the reduction. -/
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧ graphColoringCFourCFiveFreeDec (reduce []) = false := by
  obtain ⟨reduce, hp, hc⟩ := satDec_polyManyOneRed_graphColoringCFourCFiveFree
  refine ⟨reduce, hp, ?_⟩
  rw [← hc]
  exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by rfl)

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
