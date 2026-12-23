/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.CookLevin

/-!
# MULTIPROCESSOR SCHEDULING with two processors belongs to NP

This module proves `multiprocessorSchedulingTwoProcessors_mem_NP`: the decision problem
`multiprocessorSchedulingTwoProcessorsDec` belongs to NP.

An instance of the two-processor problem is an instance of MULTIPROCESSOR SCHEDULING, with the
same feasibility, whose number of processors is `2`. So membership follows from
`MultiprocessorScheduling.multiprocessorScheduling_mem_NP` along a polynomial-time map on bit
strings (`mem_NP_of_polyManyOneRed`). The map keeps an input that begins with two complete
frames and whose second payload, the number of processors, decodes to `2`, and sends every
other input to the empty string, which does not decode. The test on the second payload is the
finite-state number classifier of `ManipulationInstanceCheck`, which reads `min (decodeNat p) 3`.

Source: derived here, for MULTIPROCESSOR SCHEDULING restricted to two processors, problem [SS8]
of M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979) (not read).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (leafStep leafRes leafClass_eq isPolyTime_foldl)

-- Whether the input begins with two complete frames and the payload of the second, the number of
-- processors, decodes to `2`.
private def twoProcessors (x : List Bool) : Bool :=
  ((undelimit x).isSome && (undelimit (field false true x)).isSome) &&
    decide (leafRes ((field true false (field false true x)).foldl leafStep 0) = 2)

-- The input when it has two processors, and otherwise the empty string, which does not decode.
private def gate (x : List Bool) : List Bool := if twoProcessors x then x else []

private theorem isPolyTime_gate : IsPolyTime gate := by
  have hc : IsPolyTime fun p : List Bool => decide (leafRes (p.foldl leafStep 0) = 2) :=
    isPolyTime_foldl leafStep 0 fun q => decide (leafRes q = 2)
  have htwo : IsPolyTime twoProcessors :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and polyUndelimitIsSome
        ((polyField false true).comp polyUndelimitIsSome))
      (((polyField false true).comp (polyField true false)).comp hc)
  exact Cslib.Complexity.Karp.VetoManipulation.polyIte htwo
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) (KeyTheorems.PHCollapse.polyConst [])

-- The classifier's test reads the number of processors as the decoder does.
private theorem classify_eq_two_iff (p : List Bool) :
    leafRes (p.foldl leafStep 0) = 2 ↔ decodeNat p = 2 := by
  rw [leafClass_eq]
  omega

private theorem twoProcessors_triple (A B C : List Bool) :
    twoProcessors (delimit A ++ (delimit B ++ C)) = true ↔ decodeNat B = 2 := by
  simp [twoProcessors, field_delimit, undelimit_delimit, classify_eq_two_iff]

private theorem multiprocessorSchedulingTwoProcessorsDec_eq (x : List Bool) :
    multiprocessorSchedulingTwoProcessorsDec x =
      MultiprocessorScheduling.multiprocessorSchedulingDec (gate x) := by
  classical
  cases htwo : twoProcessors x with
  | false =>
    -- the empty string does not decode, and neither is the input a two-processor instance
    have hrhs : MultiprocessorScheduling.multiprocessorSchedulingDec (gate x) = false := by
      rw [gate, htwo]
      rfl
    rw [hrhs]
    delta multiprocessorSchedulingTwoProcessorsDec
    cases hdec : bitDecode (α := MultiprocessorSchedulingTwoProcessorsInstance) x with
    | none => rfl
    | some i =>
      obtain ⟨A, B, C, rfl⟩ := MultiprocessorScheduling.eq_triple_of_bitDecode hdec
      rw [MultiprocessorScheduling.bitDecode_triple] at hdec
      obtain ⟨ls, -, rfl⟩ := Option.map_eq_some_iff.mp hdec
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨-, h2⟩, -⟩
      rw [(twoProcessors_triple A B C).2 h2] at htwo
      exact absurd htwo (by decide)
  | true =>
    have h1 : (undelimit x).isSome = true := by
      simp only [twoProcessors, Bool.and_eq_true] at htwo
      exact htwo.1.1
    have h2 : (undelimit (field false true x)).isSome = true := by
      simp only [twoProcessors, Bool.and_eq_true] at htwo
      exact htwo.1.2
    obtain ⟨⟨A, R⟩, hu⟩ := Option.isSome_iff_exists.mp h1
    have hx : x = delimit A ++ R := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    have hR : field false true x = R := by simp [hx, field_delimit]
    rw [hR] at h2
    obtain ⟨⟨B, C⟩, hu'⟩ := Option.isSome_iff_exists.mp h2
    have hR' : R = delimit B ++ C := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu'
    subst hx hR'
    have hB : decodeNat B = 2 := (twoProcessors_triple A B C).1 htwo
    rw [gate, htwo, ite_eq_left rfl]
    delta multiprocessorSchedulingTwoProcessorsDec
      MultiprocessorScheduling.multiprocessorSchedulingDec
    rw [MultiprocessorScheduling.bitDecode_triple]
    cases bitDecode (α := List ℕ) A with
    | none => rfl
    | some ls =>
      simp [WellFormed, MultiprocessorSchedulingTwoProcessorsFeasible, hB]

/-- **MULTIPROCESSOR SCHEDULING with two processors belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorSchedulingTwoProcessors_mem_NP :
    multiprocessorSchedulingTwoProcessorsDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed MultiprocessorScheduling.multiprocessorScheduling_mem_NP
    ⟨gate, isPolyTime_gate, multiprocessorSchedulingTwoProcessorsDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
