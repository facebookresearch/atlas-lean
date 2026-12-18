/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ShortSynchronizingWord

/-!
# SHORT SYNCHRONIZING WORD: membership in NP

The decision problem and the polynomial-time many-one reduction from SAT are in
`CSLibExt.Complexity.NPComplete.ShortSynchronizingWord`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

/-- **SHORT SYNCHRONIZING WORD belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted shortSynchronizingWord_mem_NP :
    shortSynchronizingWordDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
