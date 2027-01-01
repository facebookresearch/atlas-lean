/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Basic
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.ProgramCorrect

/-!
# NP-hardness of the threshold problems

Let `m ≥ 3`. SAT reduces to well-formed instances of INDEPENDENT SET on cubic planar graphs, on
which the following maps preserve the answer: one to the threshold problem at cutoff `.finite m`
with circular genomes, whose instances are also instances of the unrestricted problem, and one to
this problem with linear genomes.
-/

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open Cslib.Complexity
open MetaMathlibExt ComplexityTheory
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar
  (satDec_polyManyOneRed_of_agree)
open Cslib.Complexity.PolynomialEncoding

/-- A program on source instances as a map on bit strings. -/
private def onBits (g : Gadget.Src → InstanceData × ℕ) (w : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Gadget.Src) w).elim (([], [], []), 0) g)

private theorem isPolyTime_onBits {g : Gadget.Src → InstanceData × ℕ} (hg : PolyRaw g) :
    IsPolyTime (onBits g) := by
  have hc : PolyCanonical Gadget.Src := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable Gadget.Src := FrameLoop.polyDecodable_prod
    FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
        FrameLoop.polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd hg (([], [], []), 0)).comp polyEncode

/-- **SAT reduces to each threshold problem** at every cutoff `k = 2 (m + 1)` with `m ≥ 3`. -/
private theorem satDec_polyManyOneRed_language {m : ℕ} (hm : 3 ≤ m) (layout : Layout) :
    PolyManyOneRed Cslib.CookLevin.satDec (language layout (.finite m)) := by
  have circ (hl : layout = .circular ∨ layout = .unrestricted) :
      PolyManyOneRed Cslib.CookLevin.satDec (language layout (.finite m)) := by
    refine (satDec_polyManyOneRed_of_agree
      (L := fun w => language layout (.finite m) (onBits (Gadget.zRed (m + 1)) w))
      fun i hi => ?_).trans ⟨_, isPolyTime_onBits (Gadget.poly_zRed (m + 1)), fun _ => rfl⟩
    rw [Gadget.red_correct hm hl hi]
    simp only [onBits, BitstringEncoding.bitDecode_bitEncode, Option.elim_some,
      Gadget.zRed_eq hm hi]
  cases layout with
  | circular => exact circ (.inl rfl)
  | unrestricted => exact circ (.inr rfl)
  | linear =>
    refine (satDec_polyManyOneRed_of_agree
      (L := fun w => language .linear (.finite m) (onBits (Gadget.zRedLin (m + 1)) w))
      fun i hi => ?_).trans ⟨_, isPolyTime_onBits (Gadget.poly_zRedLin (m + 1)), fun _ => rfl⟩
    rw [Gadget.redLin_correct hm hi]
    simp only [onBits, BitstringEncoding.bitDecode_bitEncode, Option.elim_some,
      Gadget.zRedLin_eq hm hi]

/-- **Each threshold problem is NP-hard** at every cutoff `k = 2 (m + 1)` with `m ≥ 3`. -/
public theorem npHard_language {m : ℕ} (hm : 3 ≤ m) (layout : Layout) :
    NPHard (language layout (.finite m)) :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_language hm layout)

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
