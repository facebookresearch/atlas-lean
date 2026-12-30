/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs
import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Emitter
import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.GridLogic
import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.GridProjection
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to independent set on graphs with no subdivision of K₃,₃

Pad dense CNF into a rectangular array and emit one cell per slot. The target
size forces one vertex in every clique of the partition. Such selections
propagate an assignment down the columns and satisfy each clause along its row.
The subdivision exclusion is independent of the truth assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity DenseSAT
open TriangleFreeIndependentSet DominatingSetPartialGrid.PadDense

private theorem grid_wellFormed {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    WellFormed (grid m n bits) := by
  refine ⟨⟨grid_nodup m n bits, ?_⟩, grid_excludes m hn bits,
    Nat.mul_pos (Nat.mul_pos hm hn) (by decide), Nat.mul_le_mul_left _ (by decide)⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hxy, hy⟩ := grid_bounds h
  exact ⟨hxy.trans hy, hy, hxy.ne, fun hrev => hxy.not_ge (grid_bounds hrev).1.le⟩

private theorem one_vertex :
    WellFormed (1, [], 1) ∧ TriangleFreeIndependentSetFeasible (1, [], 1) := by
  refine ⟨⟨by simp, ?_, by decide, by decide⟩, {0}, by simp, ?_⟩
  · rintro ⟨f, hf, _⟩
    have h := hf (show f (.inl 0) = f (.inr 0) from Subsingleton.elim _ _)
    cases h
  · intro x hx y hy hne
    simp at hx hy
    exact (hne (hx.trans hy.symm)).elim

private theorem dense_correct (w : List Bool) :
    denseSatDec w = independentSetK33FreeDec (emit (padDense w)) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, independentSetK33FreeDec, padDense]
  rw [decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : (decodeCNF w).isEmpty = true
  · rw [ite_eq_left h, emit_nil, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun _ => one_vertex, fun _ =>
      ⟨[], fun c hc => by rw [List.isEmpty_iff.mp h] at hc; simp at hc⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    rw [ite_eq_right h, emit_header, bitDecode_bitEncode, decide_eq_true_eq,
      and_iff_right (grid_wellFormed hm hn _), feasible_iff_wired hn,
      wired_iff (decodeCNF_clause_length_le w)]

/-- **SAT reduces to INDEPENDENT SET on `K_3,3`-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Table 1; de Figueiredo, de Melo, Sasaki and
Silva (2022); Garey and Johnson (1979), [GT20], comment; Kuratowski (1930). -/
public theorem satDec_polyManyOneRed_independentSetK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetK33FreeDec :=
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => emit (padDense w), isPolyTime_padDense.comp emit_poly, dense_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
