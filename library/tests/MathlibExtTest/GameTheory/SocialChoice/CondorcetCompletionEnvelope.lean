/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CondorcetCompletionEnvelope
import Mathlib.Tactic

open MathlibExt.GameTheory.CondorcetCompletionEnvelope

example : votes (fun b : Bool => b=true) = 1 := by
  classical
  unfold votes; have setEq : ∀ t : Finset Bool, (∀ x, x ∈ t ↔ x=true) → t.card=1 := by
    intro t h; have e : t={true} := Finset.ext (fun x => by simpa using h x)
    rw [e]; simp
  apply setEq; intro x; simp
