/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessDefs
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage

/-!
# UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS belongs to NP

The decision problem `unboundedParallelBatchingWeightedTardinessDec` belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance
    unboundedParallelBatchingReleaseWeightedTardinessDec
    unboundedParallelBatchingReleaseWeightedTardiness_mem_NP)

private abbrev Bits := List Bool

/-- The release date of the encoded job `e` is `0`. -/
private def releaseZero (_ e : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame e)) = decodeNat [])

/-- `x` decodes to an instance whose release dates are all `0`. -/
private def accept (x : Bits) : Bool :=
  (bitDecode (α := UnboundedParallelBatchingReleaseWeightedTardinessInstance) x).isSome &&
    allF releaseZero [] (firstFrame x)

/-- Keep `x` when it decodes to an instance whose release dates are all `0`; otherwise send it
to `[]`. -/
private def restrict (x : Bits) : Bits := if accept x then x else []

private theorem poly_restrict : IsPolyTime restrict := by
  have hid : IsPolyTime fun x : Bits => x := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hd := polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)))) polyDecodable_nat _ hid
  have hP : IsPolyTime fun s => releaseZero (firstFrame s) (afterFrame s) :=
    polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) (polyConst [])
  exact polyIte (combine Bool.and hd (polyAllF hP (polyConst []) polyFirstFrame)) hid
    (polyConst [])

private theorem accept_eq {x : Bits} {i : UnboundedParallelBatchingReleaseWeightedTardinessInstance}
    (hx : bitDecode x = some i) : accept x = i.1.all fun q => decide (q.2.1 = 0) := by
  obtain ⟨jobs, K⟩ := i
  simp only [accept, hx, Option.isSome_some, Bool.true_and]
  refine allF_decode (decode_pair_fields hx).1 fun e q he => ?_
  obtain ⟨p, r, d, w⟩ := q
  have hr := (decode_pair_fields (decode_pair_fields he).2).1
  simp only [releaseZero]
  rw [Option.some.inj hr]
  rfl

private theorem restrict_correct (x : Bits) :
    unboundedParallelBatchingWeightedTardinessDec x =
      unboundedParallelBatchingReleaseWeightedTardinessDec (restrict x) := by
  classical
  have hnil : unboundedParallelBatchingReleaseWeightedTardinessDec [] = false := rfl
  cases hx : bitDecode (α := UnboundedParallelBatchingReleaseWeightedTardinessInstance) x with
  | none =>
    unfold restrict
    split_ifs
    · simp [unboundedParallelBatchingWeightedTardinessDec,
        unboundedParallelBatchingReleaseWeightedTardinessDec, hx]
    · simp [unboundedParallelBatchingWeightedTardinessDec, hx, hnil]
  | some i =>
    have hall : accept x = true ↔ ∀ q ∈ i.1, q.2.1 = 0 := by
      rw [accept_eq hx, List.all_eq_true]
      simp
    unfold restrict
    by_cases h : accept x = true
    · simp only [h, ↓reduceIte, unboundedParallelBatchingWeightedTardinessDec,
        unboundedParallelBatchingReleaseWeightedTardinessDec, hx, WellFormed]
      exact decide_eq_decide.mpr
        ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, hall.mp h⟩, h'.2⟩⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hnil,
        unboundedParallelBatchingWeightedTardinessDec, hx]
      exact decide_eq_false fun h' => h (hall.mpr h'.1.2)

/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS (`1|p-batch|Σw_iT_i`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unboundedParallelBatchingWeightedTardiness_mem_NP :
    unboundedParallelBatchingWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  -- With every release date `0` the problem is the one with release dates; the filter sends
  -- every other bit string to `[]`, which that problem rejects. NP is closed under such maps.
  have h : unboundedParallelBatchingWeightedTardinessDec =
      unboundedParallelBatchingReleaseWeightedTardinessDec ∘ restrict :=
    funext restrict_correct
  rw [h]
  exact comp_mem_NP unboundedParallelBatchingReleaseWeightedTardiness_mem_NP poly_restrict

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness
