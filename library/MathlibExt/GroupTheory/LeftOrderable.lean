/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Left-orderable groups

A group is left-orderable when it admits a linear order invariant under left multiplication.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted

/-- **Left-orderable groups.** A group $G$ is left-orderable if it admits a linear order $\le$ such
that $a \le b$ implies $ca \le cb$ for all $a, b, c \in G$. -/
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ r : LinearOrder G, letI := r; ∀ a b c : G, a ≤ b → c * a ≤ c * b

end MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted
