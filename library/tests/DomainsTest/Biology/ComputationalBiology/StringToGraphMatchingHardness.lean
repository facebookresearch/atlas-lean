/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.StringToGraphMatchingHardness

/-! Tests for the reduction from SAT to compatibility with labels of length one. -/

namespace DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingHardness

open Domains.Biology.ComputationalBiology.StringToGraphMatching Cslib.Complexity.Karp

/-- The two-vertex path with one arc is a yes-instance. -/
example : unitCompatibilityDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (pathToCompatibility 2 [(0, 1)])) = true :=
  (unitCompatibilityDec_bitEncode_pathToCompatibility 2 [(0, 1)]).2
    ⟨by decide, [0, 1], by decide, rfl, by decide,
      List.isChain_cons_cons.2 ⟨⟨by simp, by decide, by decide⟩, List.isChain_singleton _⟩⟩

/-- Two vertices with no arc form a no-instance. -/
example : unitCompatibilityDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (pathToCompatibility 2 [])) = false := by
  rw [Bool.eq_false_iff, ne_eq, unitCompatibilityDec_bitEncode_pathToCompatibility]
  rintro ⟨-, p, -, hlen, -, hc⟩
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [List.isChain_cons_cons] at hc
    exact absurd hc.1.1 (by simp)

/-- The reduction preserves the answer on every input. -/
example (x : List Bool) :
    Cslib.CookLevin.satDec x = unitCompatibilityDec (convPath (reduceHam x)) :=
  satDec_eq_unitCompatibilityDec_convPath x

/-- The wanted statement, under its full name. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unitCompatibilityDec :=
  open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted in
  polyManyOneRed_satDec_unitCompatibilityDec

end DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingHardness
