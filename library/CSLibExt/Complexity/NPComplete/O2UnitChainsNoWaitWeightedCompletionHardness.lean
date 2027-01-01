/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionHardness.Batch
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Encoder
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.HPFolding.Input

/-!
# SAT reduces to the two-machine no-wait open shop

The public coloring reduction supplies a graph on every bit string. Encode its
four-bin instance as weighted chains, then double the slot limit for the two
consecutive operations of each job.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

open BitstringEncoding UnitChainPacking Cslib.Complexity.Karp

private theorem graph_correct (x : List Bool) {n : ℕ} {es : List (ℕ × ℕ)}
    (e : reduceCol x = encodeE n es) :
    Cslib.CookLevin.satDec x =
      o2UnitChainsNoWaitWeightedCompletionDec (bitEncode (chainInstance 2 n es)) := by
  have h := HPFolding.Strips.input_spec x
  simp only [HPFolding.Strips.input, e, decodeE_encodeE, Option.getD_some] at h
  have hp : (HPFolding.Strips.ofGraph n es).p = cuts n es.length + 1 :=
    (Nat.sub_add_cancel h.1.pos).symm
  have hl := h.1.count
  have hs := h.1.total
  have hf := h.2
  rw [hp] at hl hs hf
  have hw : F3UnitChainsWeightedCompletion.WellFormed (chainInstance 2 n es) :=
    packed_chains _ _ _
  rw [Bool.eq_iff_iff]
  simp only [o2UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  rw [chainInstance, feasible_iff_slots]
  exact hf.trans (schedulable_iff hl hs).symm

/-- **SAT reduces to NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_o2UnitChainsNoWaitWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o2UnitChainsNoWaitWeightedCompletionDec := by
  refine ⟨encodeChains 2 ∘ reduceCol, isPolyTime_reduceCol.comp (poly_encodeChains 2), ?_⟩
  intro x
  obtain ⟨n, es, he, _⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Function.comp_apply, he, encodeChains_encodeE]
  exact graph_correct x he

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
