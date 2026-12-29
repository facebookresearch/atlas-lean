/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# GRAPH K-COLORABILITY on (C₄, C₅)-free graphs belongs to NP

Use the sparse certificate and length bound from `GraphColoring.Verification.graphColoringDec_iff`.
Check the color bound on decoded inputs and use `GraphColoring.exists_isPolyTime_isIndContained`
to search for each forbidden induced cycle among tuples of edge endpoints. Every vertex of a cycle
is incident to an edge, so this suffices even when the binary vertex count is exponentially larger
than the edge list. The number of coordinates is fixed independently of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Verification (ok gcCheck isPolyTime_gcCheck sound complete witnessBound
  eval_witnessBound witness_length_le)
open DecodedInputTests

private def Endpoint (es : List (ℕ × ℕ)) (u : ℕ) : Prop :=
  ∃ e ∈ es, u = e.1 ∨ u = e.2

private def Linked (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private def Matches {k : ℕ} (H : SimpleGraph (Fin k)) (es : List (ℕ × ℕ)) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, Endpoint es (f i)) ∧
    ∀ i j, (f i = f j ↔ i = j) ∧ (Linked es (f i) (f j) ↔ H.Adj i j)

private theorem matches_iff {k : ℕ} {H : SimpleGraph (Fin k)} (hH : ∀ i, ∃ j, H.Adj i j)
    {a : GraphColoringInstance} (ha : GraphColoring.WellFormed a) :
    Matches H a.2.1 ↔ H.IsIndContained (Graph a) := by
  constructor
  · rintro ⟨f, hf, h⟩
    have hlt (i) : f i < a.1 := by
      obtain ⟨e, he, hi⟩ := hf i
      rcases hi with hi | hi
      · rw [hi]; exact (ha.2 e he).1
      · rw [hi]; exact (ha.2 e he).2.1
    let g : Fin k → Fin a.1 := fun i => ⟨f i, hlt i⟩
    have hinj : Function.Injective g := fun i j hij => (h i j).1.mp (congrArg Fin.val hij)
    exact ⟨⟨⟨g, hinj⟩, fun {i j} => (joins_iff (E := a.2.1) (g i) (g j)).symm.trans (h i j).2⟩⟩
  · rintro ⟨g⟩
    refine ⟨fun i => (g i).val, ?_, fun i j => ⟨Fin.ext_iff.symm.trans g.injective.eq_iff,
      (joins_iff (E := a.2.1) (g i) (g j)).trans g.map_rel_iff⟩⟩
    intro i
    obtain ⟨j, hij⟩ := hH i
    rcases ((joins_iff (E := a.2.1) (g i) (g j)).mpr (g.map_rel_iff.mpr hij)).2 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

private theorem cycle_matches {a : GraphColoringInstance} (ha : GraphColoring.WellFormed a)
    (k : ℕ) : Matches (SimpleGraph.cycleGraph (k + 2)) a.2.1 ↔
      (SimpleGraph.cycleGraph (k + 2)).IsIndContained (Graph a) := by
  apply matches_iff _ ha
  intro i
  exact ⟨i - 1, by rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp⟩

/-! ## Restricting the graph coloring verifier -/

private def restrictions (i : GraphColoringInstance) : Prop :=
  (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ ¬ Matches (SimpleGraph.cycleGraph 4) i.2.1 ∧
    ¬ Matches (SimpleGraph.cycleGraph 5) i.2.1

-- Bit-string views for the empty-list and noncanonical endpoint examples.
private def edges (x : List Bool) : List (ℕ × ℕ) := (bitDecode x).getD []

private def Restriction (x : List Bool) : Prop :=
  restrictions (decodeNat (firstFrame x), edges (firstFrame (afterFrame x)),
    decodeNat (afterFrame (afterFrame x)))

private theorem wellFormed_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    WellFormed i ↔ restrictions i := by
  simp only [WellFormed, restrictions, hw, true_and, cycle_matches hw 2, cycle_matches hw 3]

private def check (i : GraphColoringInstance) (cs : List (ℕ × ℕ)) : Prop :=
  ok i.1 i.2.2 i.2.1 cs = true ∧ restrictions i

private theorem checkPoly : Checks (fun z : GraphColoringInstance × List (ℕ × ℕ) =>
    check z.1 z.2) := by
  have hi : Reads (fun z : GraphColoringInstance × List (ℕ × ℕ) => z.1) := Reads.self.fst
  have hk := hi.snd.snd
  have bounds := (Checks.lt (Reads.const 0) hk).and (Checks.lt hi.fst hk).not
  -- The coloring check uses the input color bound, not one color per vertex.
  have coloring : Checks (fun z : GraphColoringInstance × List (ℕ × ℕ) =>
      ok z.1.1 z.1.2.2 z.1.2.1 z.2 = true) := by
    refine ⟨_, (StreamScan.polyPair polyFirstFrame polyAfterFrame).comp isPolyTime_gcCheck, ?_⟩
    rintro s ⟨i, cs⟩ hs
    obtain ⟨hx, hc⟩ := decode_pair_fields hs
    simp only [Function.comp_apply, gcCheck, hx, hc]
  obtain ⟨p, hp, spec⟩ := coloring.and bounds
  obtain ⟨c4, ht4, h4⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.cycleGraph 4) (by decide)
  obtain ⟨c5, ht5, h5⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.cycleGraph 5) (by decide)
  refine ⟨_, IsPolyTime.combine Bool.and hp (polyFirstFrame.comp
    (IsPolyTime.combine Bool.and (polyNotB ht4) (polyNotB ht5))), ?_⟩
  rintro s ⟨i, cs⟩ hs
  simp only [check, Function.comp_apply, Bool.and_eq_true, spec hs,
    Bool.not_eq_true', ← Bool.not_eq_true, not_lt, and_assoc]
  -- The induced-subgraph tests need well-formedness only after the coloring check succeeds.
  refine and_congr_right fun hok => ?_
  have hw : GraphColoring.WellFormed i := (sound hok).1
  have hx := (decode_pair_fields hs).1
  rw [h4 _ _ hx hw, h5 _ _ hx hw, ← wellFormed_iff hw]
  simp only [WellFormed, hw, true_and, and_assoc]

/-- **GRAPH K-COLORABILITY ON (C₄, C₅)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringCFourCFiveFree_mem_NP :
    graphColoringCFourCFiveFreeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable GraphColoringInstance := polyDecodable_prod hn (polyDecodable_prod hE hn)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
    hi hE witnessBound (fun x => ?_) checkPoly (fun i cs h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := GraphColoringInstance) x <;>
      simp [graphColoringCFourCFiveFreeDec, hx]
  · obtain ⟨hw, hf⟩ := sound h.1
    exact ⟨(wellFormed_iff hw).mpr h.2, hf⟩
  · obtain ⟨n, es, K⟩ := i
    obtain ⟨cs, hok, hlen, hb⟩ := complete hg.1.1 hg.2
    refine ⟨cs, ⟨hok, (wellFormed_iff hg.1.1).mp hg.1⟩, ?_⟩
    have hm := decoded_middle_list_length_le hx
    have hsize := witness_length_le cs (2 * es.length) hb
    rw [hlen] at hsize
    rw [eval_witnessBound]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
