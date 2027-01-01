/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingUnitCompatibilityDecMemNP
import DomainsTest.Biology.ComputationalBiology.StringToGraphMatching

/-!
# Certificates for string-to-graph matching with unit labels

The NP membership theorem supplies one polynomial-time verifier. The tests derive that
it has a bounded certificate for a query that revisits a vertex with the same symbol,
and that it has none for incompatible or malformed inputs.
-/

namespace DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingUnitCompatibilityDecMemNP

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open DomainsTest.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
  (unitCompatibilityDec_mem_NP)

private def HasCertificate (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (x : List Bool) : Prop :=
  ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w)

example :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      IsPolyTime V ∧ HasCertificate p V (bitEncode instLoop) ∧
        ¬ HasCertificate p V (bitEncode instLoopRev) ∧
        ¬ HasCertificate p V (bitEncode instNoArc) ∧
        ¬ HasCertificate p V (bitEncode instBadArc) ∧
        ¬ HasCertificate p V (bitEncode inst₁) ∧
        ¬ HasCertificate p V [] := by
  obtain ⟨p, V, hV, hspec⟩ := unitCompatibilityDec_mem_NP
  refine ⟨p, V, hV, (hspec _).1 ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · have hunit : HasUnitLabels instLoop := by
      unfold HasUnitLabels
      decide
    simp [unitCompatibilityDec, bitDecode_bitEncode, hunit, isCompatibleInstance_loop]
  · have hyes := (hspec _).2 h
    simp [unitCompatibilityDec, bitDecode_bitEncode, not_isCompatibleInstance_loopRev] at hyes
  · simpa [unitCompatibilityDec_noArc] using (hspec _).2 h
  · have hyes := (hspec _).2 h
    simp [unitCompatibilityDec, bitDecode_bitEncode, not_isCompatibleInstance_badArc] at hyes
  · simpa [unitCompatibilityDec_inst₁] using (hspec _).2 h
  · simpa [unitCompatibilityDec_nil] using (hspec _).2 h

end DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingUnitCompatibilityDecMemNP
