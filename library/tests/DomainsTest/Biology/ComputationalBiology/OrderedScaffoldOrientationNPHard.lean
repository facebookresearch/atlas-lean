/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationNPHard

/-!
# Tests for NP-hardness of unrestricted OOS

The empty string used for malformed inputs is not the encoding of the empty assembly.
At bound zero the latter is accepted by unrestricted OOS, but not by circular OOS.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationNPHard

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted
open MetaMathlibExt.BitstringEncoding Cslib.Complexity

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (hL : L ∈ NP) :
    PolyManyOneRed L oosDec :=
  oosDec_npHard L hL

-- A graph on two vertices with its pair bit missing.
example : oosDec (CircularReduction.reduceCircOOS (Karp.encodeKG 0 2 [])) = false := by
  rw [show CircularReduction.reduceCircOOS (Karp.encodeKG 0 2 []) = [] by decide]
  simp [oosDec, oosDecWith, CircularReduction.bitDecode_nil]

example : oosDec (bitEncode (([], [], 0) : OOSInstance)) = true := by
  simp [oosDec, oosDecWith, decodeInstance, OOSAccepts, IsNonConflictingRealization,
    IsRealization, oosValue]

example : oosCircularDec (bitEncode (([], [], 0) : OOSInstance)) = false := by
  simp [oosCircularDec, oosDecWith, decodeInstance]

end DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationNPHard
