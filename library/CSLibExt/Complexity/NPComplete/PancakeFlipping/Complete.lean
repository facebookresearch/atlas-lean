/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.BuildTime
public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# NP-completeness of sorting by prefix reversals

The certificate consists of the lengths of the reversals. For hardness,
reduce monotone 3-SAT to sorting with the exact breakpoint budget. The
reduction checks the formula before constructing the permutation and
maps invalid encodings to a fixed negative instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private theorem reduce_time : MetaMathlibExt.ComplexityTheory.IsPolyTime Translate.reduce := by
  have h := Cslib.Complexity.PolynomialEncoding.PolyRaw.decodeElim
    (Cslib.Complexity.PolynomialEncoding.polyCanonical_prod
      Cslib.Complexity.PolynomialEncoding.polyCanonical_nat
      (Cslib.Complexity.PolynomialEncoding.polyCanonical_list
        (Cslib.Complexity.PolynomialEncoding.polyCanonical_list
          (Cslib.Complexity.PolynomialEncoding.polyCanonical_prod
            Cslib.Complexity.PolynomialEncoding.polyCanonical_nat
            Cslib.Complexity.PolynomialEncoding.polyCanonical_bool))))
    (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_prod
      Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat
      (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
        (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
          (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_prod
            Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat
            Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_bool))))
    Translate.build_time ([2, 1], 0)
  exact h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) is NP-complete.** Source: Bulteau, Fertin and
Rusu (2015), Theorem 2. -/
public theorem pancakeFlipping_npComplete :
    pancakeFlippingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pancakeFlippingDec := by
  refine ⟨membership, fun L hL => ?_⟩
  exact (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL).trans
    ⟨Translate.reduce, reduce_time, Translate.reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
