/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthCubicMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage

/-!
# PARTITION INTO CLIQUES on planar cubic graphs belongs to NP

`partitionIntoCliquesCubicPlanar_mem_NP` proves that the restriction of PARTITION INTO CLIQUES to
planar cubic graphs belongs to `Cslib.Complexity.NP`. The problem and its sources are recorded in
`CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open ChromaticNumberPlanarMaxDegreeFour (chromaticNumberPlanarMaxDegreeFourDec
  chromaticNumberPlanarMaxDegreeFour_mem_NP)
open PartitionIntoCliques (PartitionIntoCliquesInstance)
open PartitionIntoCliquesMaxDegree (partitionIntoCliquesMaxDegreeDec
  partitionIntoCliquesMaxDegree_mem_NP)
open TreewidthCubic (treewidthCubicDec treewidthCubic_mem_NP)

/-- NP is closed under pointwise intersection. -/
private theorem inf_mem_NP {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ NP) (h₂ : L₂ ∈ NP) :
    L₁ ⊓ L₂ ∈ NP := by
  obtain ⟨p, U, hU, sU, cU⟩ := MinimumCycleBasisSpanningTree.bounded_verifier h₁
  obtain ⟨q, V, hV, sV, cV⟩ := MinimumCycleBasisSpanningTree.bounded_verifier h₂
  have first := (isPolyTime_swap.comp polyFirstFrame.map_fst).comp isPolyTime_swap
  have after := (isPolyTime_swap.comp polyAfterFrame.map_fst).comp isPolyTime_swap
  refine ⟨2 * p + 1 + q, fun z => U (z.1, firstFrame z.2) && V (z.1, afterFrame z.2),
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair (first.comp hU) (after.comp hV),
    fun x => ?_⟩
  change (L₁ x && L₂ x) = true ↔ _
  simp only [Bool.and_eq_true]
  refine ⟨fun ⟨hx, hy⟩ => ?_, fun ⟨w, _, hx, hy⟩ => ⟨sU x _ hx, sV x _ hy⟩⟩
  obtain ⟨a, ha, hUa⟩ := cU x hx
  obtain ⟨b, hb, hVb⟩ := cV x hy
  refine ⟨delimit a ++ b, ?_, by simpa using ⟨hUa, hVb⟩⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-- If `x` decodes to the instance `(n, E, K)`, then `graphQuery x` decodes to `(n, E, n)`. -/
private def graphQuery (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyGraphQuery : IsPolyTime graphQuery :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

/-- A graph on `n` vertices has treewidth at most `n`. -/
private theorem treewidthAtMost_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    Treewidth.TreewidthAtMost G n :=
  ⟨1, ⊥, fun _ => Finset.univ, ⟨.of_subsingleton, by simp, by simp, fun v => by
    have : Nonempty {x : Fin 1 | v ∈ (Finset.univ : Finset (Fin n))} := ⟨0, by simp⟩
    exact .of_subsingleton⟩, by simp⟩

/-- A bit string `x` is a yes-instance of PARTITION INTO CLIQUES on planar cubic graphs exactly when
it is one on graphs of maximum degree at most `3` and `graphQuery x` is a yes-instance both of
TREEWIDTH on cubic graphs and of CHROMATIC NUMBER on planar graphs of maximum degree at most `4`. -/
private theorem decision_iff (x : List Bool) :
    partitionIntoCliquesCubicPlanarDec x = true ↔ partitionIntoCliquesMaxDegreeDec 3 x = true ∧
      treewidthCubicDec (graphQuery x) = true ∧
        chromaticNumberPlanarMaxDegreeFourDec (graphQuery x) = true := by
  classical
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesCubicPlanarDec, partitionIntoCliquesMaxDegreeDec, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    have hE := (decode_pair_fields hr).1
    have hq : bitDecode (α := PartitionIntoCliquesInstance) (graphQuery x) = some (n, E, n) := by
      simp only [graphQuery, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        undelimit_delimit, Option.bind_some, hn, hE, Option.map_some]
    simp only [partitionIntoCliquesCubicPlanarDec, partitionIntoCliquesMaxDegreeDec,
      treewidthCubicDec, chromaticNumberPlanarMaxDegreeFourDec, hx, hq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hp, hc⟩, hf⟩
      refine ⟨⟨⟨hw, fun v => (hc v).le⟩, hf⟩, ⟨⟨hw.1, hc⟩, treewidthAtMost_card _⟩,
        ⟨hw.1, hw.2.1.trans_le hw.2.2, le_rfl, hp, fun v => (hc v).trans_le (by decide)⟩, ?_⟩
      simpa [GraphColoring.GraphColoringFeasible] using
        (GraphColoring.Graph (n, E, n)).colorable_of_fintype
    · rintro ⟨⟨hw, hf⟩, ⟨⟨-, hc⟩, -⟩, ⟨-, -, -, hp, -⟩, -⟩
      exact ⟨⟨hw.1, hp, hc⟩, hf⟩

/-- **PARTITION INTO CLIQUES on planar cubic graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesCubicPlanar_mem_NP :
    partitionIntoCliquesCubicPlanarDec ∈ Cslib.Complexity.NP := by
  have h : partitionIntoCliquesCubicPlanarDec = partitionIntoCliquesMaxDegreeDec 3 ⊓
      (treewidthCubicDec ⊓ chromaticNumberPlanarMaxDegreeFourDec) ∘ graphQuery :=
    funext fun x => Bool.eq_iff_iff.mpr ((decision_iff x).trans (by simp))
  rw [h]
  exact inf_mem_NP (partitionIntoCliquesMaxDegree_mem_NP 3) (comp_mem_NP
    (inf_mem_NP treewidthCubic_mem_NP chromaticNumberPlanarMaxDegreeFour_mem_NP) polyGraphQuery)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar
