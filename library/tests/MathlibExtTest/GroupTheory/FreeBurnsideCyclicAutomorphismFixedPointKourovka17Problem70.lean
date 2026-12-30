/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeBurnsideCyclicAutomorphismFixedPointKourovka17Problem70
import MathlibExt.GroupTheory.BoundedBurnsideProblem

open MathlibExt.GroupTheory.FreeBurnsideCyclicAutomorphismFixedPointKourovka17Problem70Wanted
open MathlibExt.GroupTheory.BoundedBurnside
open MathlibExt.GroupTheory.BoundedBurnsideProblem

-- The initial stage is available at rank three as well as rank two.
example {n : ℕ} {L Δ τ : ℝ} (hc : Const n L Δ τ) (ht : τ ≤ 1) :
    Stage n L Δ τ (wordDist (r := 3)) := stage_zero_rank hc ht

-- The refutation concerns words fixed modulo the full power subgroup.
example : ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Infinite (FreeBurnsideGroup q p) ∧
    ∀ w : FreeGroup (Fin q),
      ((FreeGroup.map (finRotate q) w : FreeGroup (Fin q)) : FreeBurnsideGroup q p) = w →
        (w : FreeBurnsideGroup q p) = 1 := by
  by_contra h
  apply cyclicAutomorphismFixesNontrivial_refuted
  intro q p hq hp hi
  by_contra hn
  exact h ⟨q, p, hq, hp, hi, fun w hw => Classical.byContradiction fun hne => hn ⟨w, hne, hw⟩⟩
