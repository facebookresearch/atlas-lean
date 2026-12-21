/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysUnitOpenShopTransportationDelaysMemNP
import CSLibExt.Computability.Complexity.Preimage

/-!
# Tests for OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` in NP

The membership theorem unpacked into its verifier form, closure of the problem under
polynomial-time preimages, and a concrete yes-instance and no-instance of the decision problem
that the theorem places in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopTransportationDelaysMemNP

open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays (delay)
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- The verifier form of the membership: a polynomial certificate bound and a polynomial-time
verifier that accepts exactly the yes-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ x, unitOpenShopTransportationDelaysDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  unitOpenShopTransportationDelays_mem_NP

/-- Any polynomial-time preprocessing of the input keeps the problem in NP. -/
example {f : List Bool → List Bool} (hf : IsPolyTime f) :
    unitOpenShopTransportationDelaysDec ∘ f ∈ NP :=
  comp_mem_NP unitOpenShopTransportationDelays_mem_NP hf

/-- Two jobs with delays `1` and `0` fit within makespan `3`: job `0` runs on `M₁` at time `0`
and on `M₂` at time `2`, job `1` runs on `M₂` at time `0` and on `M₁` at time `1`. -/
example : unitOpenShopTransportationDelaysDec (bitEncode (([1, 0], 3) : List ℕ × ℕ)) = true := by
  simp only [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨trivial, fun m j => if m = 0 then [0, 1].getD j 0 else [2, 0].getD j 0,
    ⟨⟨?_, ?_, fun i j h => ?_⟩, ?_⟩, ?_⟩
  · decide
  · decide
  · simp [MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Prec] at h
  · decide
  · decide

/-- A single job with delay `5` needs makespan at least `7`, so bound `3` is a no-instance. -/
example : unitOpenShopTransportationDelaysDec (bitEncode (([5], 3) : List ℕ × ℕ)) = false := by
  simp only [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, ⟨-, hd⟩, hK⟩
  have h0 : σ 0 ⟨0, by decide⟩ + 1 ≤ 3 := hK 0 ⟨0, by decide⟩
  have h1 : σ 1 ⟨0, by decide⟩ + 1 ≤ 3 := hK 1 ⟨0, by decide⟩
  have hd0 : σ 0 ⟨0, by decide⟩ + 1 + 5 ≤ σ 1 ⟨0, by decide⟩ ∨
      σ 1 ⟨0, by decide⟩ + 1 + 5 ≤ σ 0 ⟨0, by decide⟩ := hd ⟨0, by decide⟩
  omega

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopTransportationDelaysMemNP
