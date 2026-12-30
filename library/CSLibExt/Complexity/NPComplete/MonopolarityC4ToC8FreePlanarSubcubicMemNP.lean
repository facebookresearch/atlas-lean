/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.PlanarSubcubic
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage

/-!
# MONOPOLARITY on planar subcubic graphs without induced cycles of lengths four to eight

Ordinary monopolarity recognition checks the edge list. On well-formed inputs the remaining
checks use the same graph in the GRAPH COLORING encoding. Each forbidden cycle is a fixed
pattern without isolated vertices, so the induced-subgraph tests only need edge endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic

open BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MaximumLeafSpanningTree (gcInst decode_gcInst)
open MonopolarGraphRecognition (monopolarGraphRecognitionDec monopolarGraphRecognition_mem_NP)

private theorem cycleTests (r : ℕ) :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x (i : GraphColoring.GraphColoringInstance),
      bitDecode x = some i → GraphColoring.WellFormed i →
        (t x = true ↔ ∀ k, 4 ≤ k → k ≤ r + 3 → ¬ (cycleGraph k).IsIndContained
          (GraphColoring.Graph i)) := by
  induction r with
  | zero =>
    refine ⟨fun _ => true, (polyConst []).comp polyIsEmpty, fun _ _ _ _ => ?_⟩
    exact iff_of_true rfl fun k hk hk' => by omega
  | succ r ih =>
    obtain ⟨t, ht, htest⟩ := ih
    obtain ⟨c, hc, hcycle⟩ := GraphColoring.exists_isPolyTime_isIndContained
      (cycleGraph (r + 1 + 3)) (fun v => by
        rw [← degree_pos_iff_exists_adj, cycleGraph_degree_three_le]
        decide)
    refine ⟨fun x => t x && !c x, IsPolyTime.combine Bool.and ht (polyNotB hc), ?_⟩
    intro x i hx hw
    rw [Bool.and_eq_true, htest x i hx hw, Bool.not_eq_true', ← Bool.not_eq_true, hcycle x i hx hw]
    constructor
    · rintro ⟨h, hlast⟩ k hk hk'
      by_cases e : k = r + 1 + 3
      · exact e.symm ▸ hlast
      exact h k hk (by omega)
    · exact fun h => ⟨fun k hk hk' => h k hk (by omega), h _ (by omega) le_rfl⟩

/-- **MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem monopolarityC4ToC8FreePlanarSubcubic_mem_NP :
    monopolarityC4ToC8FreePlanarSubcubicDec ∈ Cslib.Complexity.NP := by
  obtain ⟨L, hL, hplan⟩ := GraphColoring.exists_mem_NP_planar_subcubic
  obtain ⟨t, ht, hcycles⟩ := cycleTests 5
  let f := fun x => gcInst (firstFrame x) (afterFrame x)
  have hf : IsPolyTime f := by
    simpa only [f, gcInst, List.append_assoc] using
      polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  have h := Cslib.Complexity.and_mem_NP hL (Cslib.Complexity.P_subset_NP (a := t) ht)
  have he : monopolarityC4ToC8FreePlanarSubcubicDec =
      fun x => monopolarGraphRecognitionDec x && (L (f x) && t (f x)) := by
    funext x
    rw [Bool.eq_iff_iff]
    unfold monopolarityC4ToC8FreePlanarSubcubicDec monopolarGraphRecognitionDec
    cases hx : bitDecode (α := MonopolarityInstance) x with
    | none => simp
    | some i =>
      obtain ⟨n, E⟩ := i
      obtain ⟨hn, hE⟩ := decode_pair_fields hx
      have hd : bitDecode (f x) = some (n, E, n) := by
        unfold f
        rw [decode_gcInst _ _ hE, (Option.some.inj hn : decodeNat (firstFrame x) = n)]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hw, hp, hdg, hc⟩, hm⟩
        exact ⟨⟨hw, hm⟩, (hplan _ _ hd hw).mpr ⟨hp, hdg⟩, (hcycles _ _ hd hw).mpr hc⟩
      · rintro ⟨⟨hw, hm⟩, hp, hc⟩
        obtain ⟨hp, hdg⟩ := (hplan _ _ hd hw).mp hp
        exact ⟨⟨hw, hp, hdg, (hcycles _ _ hd hw).mp hc⟩, hm⟩
  rw [he]
  exact Cslib.Complexity.and_mem_NP monopolarGraphRecognition_mem_NP (comp_mem_NP h hf)

end MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic
