/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-!
# Deterministic polynomial time and bounded error
-/

namespace Cslib.Complexity.Classes

/-- **Inclusion of P in BPP.** If a deterministic algorithm decides a binary language in
polynomial time, then a polynomial-time algorithm with uniformly random bits can decide it
with error probability at most $1/3$ on each input.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(web draft of 8 January 2007, §7.1, Definition 7.4 and the paragraph following
Remark 7.3)][arora2007complexity] (not read; unverified). -/
public theorem_wanted p_subset_bpp : MetaMathlibExt.ComplexityTheory.P ⊆ BPP

end Cslib.Complexity.Classes
