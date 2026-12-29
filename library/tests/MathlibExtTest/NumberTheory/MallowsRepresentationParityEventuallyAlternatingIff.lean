/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationParityEventuallyAlternatingIff

/-!
# Tests for eventual parity alternation

The forward implication gives consecutive right and left blocks arbitrarily far out.
A tail of middle letters gives alternating numerators by the reverse implication.
-/

namespace MathlibExtTest.NumberTheory.MallowsRepresentationParityEventuallyAlternatingIff

open MetaMathlibExt

example {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hi : Irrational x)
    (h : ∃ J, ∀ j ≥ J, (sternBrocotFrac x (j + 1)).1 % 2 ≠ (sternBrocotFrac x j).1 % 2)
    (B : ℕ) :
    ∃ t ≥ B, let m := Nat.nth (fun i => mallowsRep x i = .M)
      (∀ i, m t < i → i < m (t + 1) → mallowsRep x i = .R) ∧
      (∀ i, m (t + 1) < i → i < m (t + 2) → mallowsRep x i = .L) := by
  obtain ⟨_, k, _, hk⟩ := (parity_eventually_alternating_iff x hx hi).mp h
  let t := 2 * (k + B) + 1
  refine ⟨t, by dsimp [t]; omega, ?_, ?_⟩
  · intro i hl hr
    have ht : Odd t := ⟨k + B, rfl⟩
    simpa [ht] using hk t (by dsimp [t]; omega) i hl hr
  · intro i hl hr
    have ht : ¬ Odd (t + 1) := by rw [Nat.odd_iff]; dsimp [t]; omega
    simpa [ht] using hk (t + 1) (by dsimp [t]; omega) i hl hr

example {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hi : Irrational x)
    {N : ℕ} (hm : ∀ i ≥ N, mallowsRep x i = .M) :
    ∃ J, ∀ j ≥ J, (sternBrocotFrac x (j + 1)).1 % 2 ≠ (sternBrocotFrac x j).1 % 2 := by
  apply (parity_eventually_alternating_iff x hx hi).mpr
  let p := fun i => mallowsRep x i = .M
  have hinf : {i | p i}.Infinite := Set.infinite_iff_exists_gt.mpr fun b =>
    ⟨N + b + 1, hm _ (by omega), by omega⟩
  refine ⟨hinf, N + 1, by omega, fun t ht i hl hr => ?_⟩
  have hpos : t ≤ Nat.nth p t := (Nat.nth_strictMono hinf).id_le t
  have hmem := hm i (by change Nat.nth p t < i at hl; omega)
  have he := Nat.nth_count (p := p) hmem
  have hmono := Nat.nth_strictMono hinf
  change Nat.nth p t < i at hl
  change i < Nat.nth p (t + 1) at hr
  rw [← he] at hl hr
  have := hmono.lt_iff_lt.mp hl
  have := hmono.lt_iff_lt.mp hr
  omega

end MathlibExtTest.NumberTheory.MallowsRepresentationParityEventuallyAlternatingIff
