/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Rel.PivotClosure

/-! A shortcut can require two genuine internal vertices. -/

namespace Relation.PivotClosure.Tests

example {E : ℕ → ℕ → Prop} (a : E 0 1) (b : E 1 2) (c : E 2 3) : Via E {1,2} 0 3 :=
  .join (by simp : 2 ∈ ({1,2} : Finset ℕ)) (.join (by simp) (.edge a) (.edge b)) (.edge c)

end Relation.PivotClosure.Tests
