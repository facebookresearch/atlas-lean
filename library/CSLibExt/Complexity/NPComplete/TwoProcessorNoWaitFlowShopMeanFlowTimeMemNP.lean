/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP

* `twoProcessorNoWaitFlowShopMeanFlowTime_mem_NP`: TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME
  belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The certificates are those of NO-WAIT FLOW-SHOP MEAN FLOW TIME; the verifier also checks that
-- the first field of the instance, its number of processors, decodes to `2`.
private def twoTest (x : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 2))

private theorem isPolyTime_twoTest : IsPolyTime twoTest :=
  polyNatEq polyFirstFrame (polyConst _)

private theorem twoProcessorNoWaitFlowShopMeanFlowTimeDec_eq (x : List Bool) :
    twoProcessorNoWaitFlowShopMeanFlowTimeDec x =
      (NoWaitFlowShopMeanFlowTime.noWaitFlowShopMeanFlowTimeDec x && twoTest x) := by
  classical
  delta twoProcessorNoWaitFlowShopMeanFlowTimeDec
    NoWaitFlowShopMeanFlowTime.noWaitFlowShopMeanFlowTimeDec
  cases hd : bitDecode (α := NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨m, jobs, K⟩ := i
    have hm : decodeNat (firstFrame x) = m := by
      have h := (decode_pair_fields hd).1
      change some (decodeNat (firstFrame x)) = some m at h
      exact Option.some.inj h
    have h2 : twoTest x = true ↔ m = 2 := by
      rw [twoTest, hm, decode_encodeNat, decide_eq_true_iff]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, h2]
    constructor
    · intro h
      obtain ⟨⟨hw, hm2⟩, hf⟩ := of_decide_eq_true h
      exact ⟨decide_eq_true ⟨hw, hf⟩, hm2⟩
    · rintro ⟨h, hm2⟩
      obtain ⟨hw, hf⟩ := of_decide_eq_true h
      exact decide_eq_true
        ⟨(⟨hw, hm2⟩ : NoWaitFlowShopScheduling.WellFormed (m, jobs, K) ∧ m = 2), hf⟩

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitFlowShopMeanFlowTime_mem_NP :
    twoProcessorNoWaitFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := NoWaitFlowShopMeanFlowTime.noWaitFlowShopMeanFlowTime_mem_NP
  refine ⟨p, fun q => R q && twoTest q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_twoTest), fun x => ?_⟩
  rw [twoProcessorNoWaitFlowShopMeanFlowTimeDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, ht⟩
    exact ⟨w, hw, by simp [hRw, ht]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime
