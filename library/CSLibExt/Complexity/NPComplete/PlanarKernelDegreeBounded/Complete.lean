/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Emit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# KERNEL for planar digraphs with degree bounds is NP-complete

The language accepts exactly the bitstrings decoding to a loopless
digraph with in-range endpoints, no repeated arcs, planar underlying
graph, in- and out-degrees at most two,
total degree at most three, and an independent absorbing set. Membership
uses the polynomial-size integer drawing certificate and the kernel bits.
Hardness follows by decoding a monotone 3-SAT instance and writing the
array graph. Decode failures and invalid instances produce a loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding ComplexityTheory
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec monotoneThreeSat_npComplete)

/-- Encode the array graph for a well-formed monotone 3-SAT input,
or a loop if decoding or well-formedness fails. -/
noncomputable def fromFormula (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (1, [(0,0)]) Emit.reduce)

private theorem poly_fromFormula : IsPolyTime fromFormula := by
  exact (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_bool)))) Emit.raw_reduce (1, [(0,0)])).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- On every bitstring the output is accepted exactly when the input
is a well-formed satisfiable monotone 3-SAT instance. -/
theorem fromFormula_correct (x : List Bool) :
    monotoneThreeSatDec x = planarKernelDegreeBoundedDec (fromFormula x) := by
  rw [Bool.eq_iff_iff]
  unfold monotoneThreeSatDec planarKernelDegreeBoundedDec fromFormula
  rw [bitDecode_bitEncode]
  cases h : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [WellFormed, Kernel.WellFormed]
  | some p =>
    simp only [decide_eq_true_eq]
    exact (Emit.reduce_iff p).symm

/-- **KERNEL for planar digraphs with degree bounds is NP-complete.** Source: Garey and Johnson
(1979), [GT57]; Fraenkel (1981). -/
public theorem planarKernelDegreeBounded_npComplete :
    planarKernelDegreeBoundedDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarKernelDegreeBoundedDec := by
  refine ⟨mem_np, fun L h => ?_⟩
  exact (monotoneThreeSat_npComplete.2 L h).trans
    ⟨fromFormula, poly_fromFormula, fromFormula_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
