/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRECOLORING EXTENSION is NP-complete

Source:
M. Biro, M. Hujter, and Z. Tuza, "Precoloring extension. I. Interval graphs", Discrete
Mathematics 100 (1992), 267-279 (NP-completeness on interval graphs, hence on general graphs);
hardness also follows directly from Garey-Johnson CHROMATIC NUMBER (GT4) by taking the
precoloring to be empty.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionMemNP
public import CSLibExt.Computability.Complexity.Karp.Color

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension

/-!
# PRECOLORING EXTENSION is NP-complete

`PrecoloringExtensionMemNP` proves membership in `Cslib.Complexity.NP`. The remaining
obligation is a polynomial-time many-one reduction from 3-COLOR.
-/

/-- **3-COLOR reduces to PRECOLORING EXTENSION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. Biro, M. Hujter, and Z. Tuza, "Precoloring extension. I.
Interval graphs", Discrete Mathematics 100 (1992), 267-279 (NP- completeness on interval graphs,
hence on general graphs); hardness also follows directly from Garey-Johnson CHROMATIC NUMBER (GT4)
by taking the precoloring to be empty. -/
public theorem_wanted col3Dec_polyManyOneRed_precoloringExtension :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec precoloringExtensionDec

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension
