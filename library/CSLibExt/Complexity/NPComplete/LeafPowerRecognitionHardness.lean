/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.LeafDistances
import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.Transducer
import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.TreePaths

/-!
# Hardness of leaf power recognition

Compose the reduction to dense SAT with a map from padded matrices to edge lists. An order
realizing the clause cycles yields a subdivided spine. Conversely, the medians of the anchor
triples in any leaf root give disjoint paths for the required quartet splits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition

open Cslib.Complexity Cslib.Complexity.DenseSAT BitstringEncoding Reduction
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

private theorem single_yes : WellFormed (1, []) ∧ LeafPowerRecognitionFeasible (1, []) := by
  refine ⟨⟨by simp, by simp⟩, 1, ⊥, id, 0, ?_, ?_, Function.injective_id, ?_, ?_⟩
  · exact SimpleGraph.isAcyclic_bot
  · intro x y
    cases Subsingleton.elim x y
    exact .rfl
  · intro v
    exact iff_of_true (fun _ _ _ _ => Subsingleton.elim _ _) ⟨v, rfl⟩
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

private theorem matrix_correct {n : ℕ} {φ : CNF} (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a, cnfSat φ a) ↔ WellFormed (matrixGraph n φ.length (paddedBits n φ)) ∧
      LeafPowerRecognitionFeasible (matrixGraph n φ.length (paddedBits n φ)) := by
  have hv := quartets_valid (m := φ.length) hn (paddedBits n φ)
  have hb := fun t (ht : t ∈ constraints n φ.length (paddedBits n φ)) =>
    constraints_valid hn (paddedBits n φ) ht
  rw [← ordered_iff hφ]
  constructor
  · intro ho
    refine ⟨graph_wellFormed (tests_valid hv), feasible_of_layout (by simp [species]) hv ?_⟩
    apply layout_of_ordered ho
    intro t ht
    obtain ⟨hi, ha, hb', -⟩ := hb t ht
    exact ⟨hi, ha, hb'⟩
  · rintro ⟨-, hf⟩
    refine ordered_of_feasible hv ?_ hf
    intro t ht
    obtain ⟨hi, ha, hb', -, -, hne⟩ := hb t ht
    exact ⟨hi, ha, hb', hne⟩

private theorem reduceDense_correct (w : List Bool) :
    denseSatDec w = leafPowerRecognitionDec (reduceDense w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, leafPowerRecognitionDec, reduceDense, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  cases he : (decodeCNF w).isEmpty with
  | true =>
    simp only [↓reduceIte, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun _ => single_yes, fun _ => ⟨[], by simp [List.isEmpty_iff.mp he, cnfSat]⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bitDecode_bitEncode, decide_eq_true_eq]
    exact matrix_correct (decodeCNF_nonempty_length he).2 (decodeCNF_clause_length_le w)

/-- **SAT reduces to LEAF POWER RECOGNITION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Dupré la Tour, Lafond and Ndiaye (2026), Corollary 1.2;
ISGCI, class `gc_649`. -/
public theorem satDec_polyManyOneRed_leafPowerRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec leafPowerRecognitionDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduceDense, poly_reduceDense, reduceDense_correct⟩

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition
