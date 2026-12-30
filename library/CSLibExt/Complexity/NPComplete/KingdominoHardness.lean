/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.KingdominoDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Kingdomino.Compile
import CSLibExt.Complexity.NPComplete.Kingdomino.Sound
import CSLibExt.Complexity.NPComplete.Kingdomino.Complete

/-!
# SAT reduces to KINGDOMINO

The reduction here uses three-coloring. Three bridges connect two hubs for each vertex.
A trapped bridge cannot propagate a signal through a long chain of distinct colors. Its
missing terminal selects a vertex color. An edge test demands at least one present terminal
for each color, ruling out a common choice. Conversely a proper coloring determines rotations
of the selectors whose exposed terminals can collect all the edge prizes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open BitstringEncoding Reduction

/-- **SAT reduces to KINGDOMINO (K-TILING).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Nguyen, Perrot and Vallet (2020), Section 3 and Theorem 1.
-/
public theorem satDec_polyManyOneRed_kingdomino :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kingdominoDec := by
  classical
  refine ⟨Reduction.encode, encode_poly, fun x => Bool.eq_iff_iff.mpr ?_⟩
  obtain ⟨n, es, e, bounds, h⟩ := encode_spec x
  rw [h, e]
  simp only [kingdominoDec, bitDecode_bitEncode, decide_eq_true_eq, WellFormed, true_and]
  constructor
  · rintro ⟨f, hf⟩
    exact feasible_of_coloring f fun a ha => ⟨(bounds a ha).1, (bounds a ha).2.1, hf a ha⟩
  · exact coloring_of_feasible fun a ha => ⟨(bounds a ha).1, (bounds a ha).2.1⟩

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
