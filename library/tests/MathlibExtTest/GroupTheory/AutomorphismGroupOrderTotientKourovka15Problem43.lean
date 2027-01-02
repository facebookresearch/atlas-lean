/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismGroupOrderTotientKourovka15Problem43

/-! # The cyclicity implication fails for a finite group -/

open MathlibExt.GroupTheory.AutomorphismGroupOrderTotientKourovka15Problem43Wanted

example : ∃ (G : Type) (_ : Group G),
    Finite G ∧ Nat.card (MulAut G) = (Nat.card G).totient ∧ ¬ IsCyclic G := by
  have h := autOrderEqTotientImpliesCyclic_refuted
  unfold autOrderEqTotientImpliesCyclic at h
  push Not at h
  exact h
