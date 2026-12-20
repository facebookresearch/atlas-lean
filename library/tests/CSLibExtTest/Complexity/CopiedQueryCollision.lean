/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CopiedQueryCollision
import Mathlib.Tactic.NormNum

open LocalTestWanted Finset
open scoped BigOperators

example {P Γ R : Type} [DecidableEq P] [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R (Fin 1)) (f : P × Fin 3 → Γ) :
    (𝔼 r, 𝔼 c : Fin 1 → Fin 3, if Function.Injective
      (fun i => (T.query (r,i),c i)) then (0:ℝ) else 1) ≤ 0 := by
  have le := (copied_query_collision T f).1
  have empty (r : R) : univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2 ∧
      T.query (r,p.1) = T.query (r,p.2)) = ∅ := by
    ext p; simp [Subsingleton.elim p.1 p.2]
  simpa only [empty,card_empty,Nat.cast_zero,Finset.expect_const_zero,zero_div] using le
