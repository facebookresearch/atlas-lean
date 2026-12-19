/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Completion

/-! Every distinct full order supports its own forced augmentation. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsCompletion

example {n : ℕ} {E : Edges n} (h : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) :
    Perfect (Link E (forced E (List.finRange n))) (List.finRange n) :=
  forced_perfect h (List.nodup_finRange n)

end Cslib.Algorithms.Lean.MinimumFill.TestsCompletion
