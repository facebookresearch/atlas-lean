/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HiroimonoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.HiroimonoHardness
import CSLibExt.Complexity.NPComplete.HiroimonoMemNP

/-!
# HIROIMONO (GOISHI HIROI) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

/-- **HIROIMONO (GOISHI HIROI) is NP-complete.** The decision problem HIROIMONO (GOISHI HIROI) on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Source: D. Andersson, "HIROIMONO is NP-complete", BRICS Report Series RS-07-1, University of Aarhus
(2007), doi:10.7146/brics.v14i1.21924, Definition 1 and Theorem 1 (conference version: Fun with
Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007), 30-39,
doi:10.1007/978-3-540-72914-3_5). -/
public theorem hiroimono_npComplete : Cslib.Complexity.NPComplete hiroimonoDec :=
  Cslib.Complexity.NPComplete.mk hiroimono_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_hiroimono)

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
