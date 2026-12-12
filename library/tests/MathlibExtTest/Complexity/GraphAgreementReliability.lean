/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GraphAgreementReliability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {V : Type*} [Finite V] (o a b c : V) (E : V → V → Prop)
    (reach : ∀ i,Relation.ReflTransGen E o i) (ab : E a b) (bc : E b c) (ca : E c a)
    (r q : V → ℝ) (hr : ∀ i,r i∈Set.Ioo (0:ℝ) 1) (hq : ∀ i,q i∈Set.Ioo (0:ℝ) 1)
    (same : ∀ i j,E i j → q i*q j=r i*r j) : q=r := by
  have no : ¬∃ col : V → Bool,∀ i j,E i j → col i≠col j := by
    rintro ⟨col,h⟩; have x := h _ _ ab; have y := h _ _ bc; have z := h _ _ ca
    cases xa : col a <;> cases xb : col b <;> cases xc : col c <;> simp_all
  exact (graph_agreement_reliability o E reach r hr).1.mpr no q ⟨hq,same⟩
