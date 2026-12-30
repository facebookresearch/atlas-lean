/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MINIMUM BROADCAST TIME

Use the four-round reduction and encode the base set and the bound as a pair.
An undecodable input to this second reduction maps to an instance with bound zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

open BitstringEncoding MinimumBroadcastTimeFixedK
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- **SAT reduces to MINIMUM BROADCAST TIME.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND49]; Slater, Cockayne and
Hedetniemi (1981). -/
public theorem satDec_polyManyOneRed_minimumBroadcastTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumBroadcastTimeDec := by
  apply (satDec_polyManyOneRed_minimumBroadcastTimeFixedK 4 le_rfl).trans
  have hb : PolyRaw (withBound 4) :=
    PolyRaw.fst.pair (PolyRaw.snd.comp (PolyRaw.fst.pair (PolyRaw.snd.pair (PolyRaw.const 4))))
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_list polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd hb (0, [], [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, minimumBroadcastTimeFixedKDec, minimumBroadcastTimeDec,
    bitDecode_bitEncode]
  cases bitDecode (α := MinimumBroadcastTimeFixedKInstance) x with
  | none => simp [WellFormed]
  | some i => rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
