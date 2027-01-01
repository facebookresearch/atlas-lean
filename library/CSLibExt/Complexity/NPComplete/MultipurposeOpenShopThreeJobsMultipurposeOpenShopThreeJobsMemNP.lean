/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobsDefs
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# NP membership for the three-job multipurpose open shop

`multipurposeOpenShopThreeJobs_mem_NP` reduces the three-job problem to the unrestricted
multipurpose open-shop makespan problem. A polynomial-time frame count checks the number
of jobs. The reduction maps inputs that fail this check to the empty bitstring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobs

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance)
open MultipurposeOpenShopMakespan
  (multipurposeOpenShopMakespanDec multipurposeOpenShopMakespan_mem_NP)

private def hasThreeJobs (x : List Bool) : Bool :=
  frameCountEq (bitEncode (3 : ℕ)) (firstFrame (afterFrame (afterFrame x)))

private theorem hasThreeJobs_of_decode {x : List Bool}
    {i : MultipurposeFlowShopThreeJobsInstance} (h : bitDecode x = some i) :
    hasThreeJobs x = decide (i.2.2.1.length = 3) := by
  obtain ⟨m, stages, jobs, bound⟩ := i
  have hj := (decode_pair_fields (decode_pair_fields (decode_pair_fields h).2).2).1
  rw [hasThreeJobs, frameCountEq_decode hj]
  rfl

/-- **`OMPM|n = 3|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopThreeJobs_mem_NP :
    multipurposeOpenShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  apply mem_NP_of_polyManyOneRed multipurposeOpenShopMakespan_mem_NP
  have hcount : IsPolyTime hasThreeJobs :=
    polyFrameCountEq (polyConst _) ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  refine ⟨fun x => if hasThreeJobs x then x else [],
    polyIte hcount (polyDecode polyEncode) (polyConst []), fun x => ?_⟩
  change multipurposeOpenShopThreeJobsDec x =
    multipurposeOpenShopMakespanDec (if hasThreeJobs x then x else [])
  have hempty : multipurposeOpenShopMakespanDec [] = false := rfl
  cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x with
  | none =>
    simp only [multipurposeOpenShopThreeJobsDec, hx]
    split
    · simp [multipurposeOpenShopMakespanDec, hx]
    · exact hempty.symm
  | some i =>
    rw [hasThreeJobs_of_decode hx]
    by_cases hj : i.2.2.1.length = 3
    · have hw : WellFormed i ↔ MultipurposeOpenShopMakespan.WellFormed i := by
        constructor
        · rintro ⟨⟨hstages, _, htimes⟩, hnonempty⟩
          exact ⟨hstages, hnonempty, htimes⟩
        · rintro ⟨hstages, hnonempty, htimes⟩
          exact ⟨⟨hstages, hj, htimes⟩, hnonempty⟩
      have hs : MultipurposeOpenShopThreeJobsFeasible i ↔
          MultipurposeOpenShopMakespan.MultipurposeOpenShopMakespanFeasible i := Iff.rfl
      apply Bool.eq_iff_iff.mpr
      simp [multipurposeOpenShopThreeJobsDec, multipurposeOpenShopMakespanDec, hx, hj, hw, hs]
    · simp [multipurposeOpenShopThreeJobsDec, hx, hj, hempty, WellFormed,
        MultipurposeFlowShopThreeJobs.WellFormed]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobs
