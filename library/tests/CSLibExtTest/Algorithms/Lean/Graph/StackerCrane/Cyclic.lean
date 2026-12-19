/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cyclic

/-! The final-to-first join cannot be inferred from internal adjacency. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsCyclic
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private abbrev M : Catalog := [(0,1,1),(1,2,1)]
example : ¬∃ s, Walk M s s ([0,1] : List (Fin 2)) := by
  rintro ⟨s,h⟩; have cyclic := (closed_iff_mod M _).mp ⟨s,h⟩ 1 (by decide)
  change 2 = 0 at cyclic; omega

end Cslib.Algorithms.Lean.StackerCrane.TestsCyclic
