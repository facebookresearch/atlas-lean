/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ListColoringDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.NPComplete.ListColoringHardness
import CSLibExt.Complexity.NPComplete.ListColoringMemNP

/-! # LIST COLORING is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.ListColoring

open Cslib.Complexity

/-- **LIST COLORING is NP-complete.** The LIST COLORING decision problem belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Jan Kratochvíl and Zsolt Tuza, *Algorithmic complexity of list colorings*,
Discrete Applied Mathematics, 1994 (not read; unverified). -/
public theorem listColoring_npComplete : NPComplete listColoringDec :=
  NPComplete.mk listColoring_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.Karp.col3Dec_npComplete.2
      col3Dec_polyManyOneRed_listColoring)

end MetaMathlibExt.Complexity.NPComplete.ListColoring
