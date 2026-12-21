/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TETRAVEX is NP-complete

Source:
Y. Takenaga and T. Walsh, "Tetravex is NP-complete", Information Processing Letters 99 (2006),
171-174, doi:10.1016/j.ipl.2006.04.010 (arXiv:0903.1147).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.TetravexDefs
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

/-!
# TETRAVEX is NP-complete

This module states the membership half of NP-completeness (`tetravex_mem_NP`). The reduction
from SAT is proved in `CSLibExt.Complexity.NPComplete.Tetravex`.
-/

/-- **TETRAVEX belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted tetravex_mem_NP :
    tetravexDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.Tetravex
