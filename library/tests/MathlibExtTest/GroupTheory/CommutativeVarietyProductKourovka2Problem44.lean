/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CommutativeVarietyProductKourovka2Problem44

open MathlibExt.GroupTheory.CommutativeVarietyProductKourovka2Problem44Wanted

-- The product of the trivial variety with itself contains only trivial groups.
example (G : Type) [Group G] (h : InProduct {FreeGroup.of 0} {FreeGroup.of 0} G) (x : G) :
    x = 1 := by
  obtain ⟨N, hn, hN, hQ⟩ := h
  have hx : x ∈ N := (QuotientGroup.eq_one_iff x).mp (by
    simpa using hQ _ (Set.mem_singleton _) (fun _ => (x : G ⧸ N)))
  have hx' : (⟨x, hx⟩ : N) = 1 := by
    simpa using hN _ (Set.mem_singleton _) (fun _ => (⟨x, hx⟩ : N))
  exact congrArg Subtype.val hx'

-- Two distinct subvarieties have equal relative products on a noncommutative member.
example : ∃ (A B : Set (FreeGroup ℕ)) (G : Type) (_ : Group G), ¬ SameVariety A B ∧
    (∃ x y : G, x * y ≠ y * x) ∧ (InProduct A B G ↔ InProduct B A G) := by
  obtain ⟨_, ⟨G, inst, hG, hxy⟩, many, swap⟩ := nonabelianVarietyWithCommutativeProductExists_holds
  obtain ⟨L, hL, hne⟩ := many 2
  exact ⟨L 0, L 1, G, inst, hne 0 1 (by decide), hxy, swap _ _ (hL 0) (hL 1) G hG⟩
