/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.PositiveWeights

/-! Tests of the direction of the root order and its restriction to dominant weights. -/

open PositiveWeights

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [Finite ι] [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
  (pos : Finset ι) (sep : M →ₗ[ℝ] ℝ) (hpos : ∀ i, i ∈ pos ↔ 0 < sep (P.root i))
  (reg : ∀ i, sep (P.root i) ≠ 0)

-- Even with an ambient order, the chosen root order makes adding a positive root a strict step.
example [_ambient : Preorder M] (x y : weights P) (i : ι) (hi : i ∈ pos)
    (h : y.val - x.val = P.root i) :
    ∃ _ord : PartialOrder (weights P), x < y ∧ ¬ below P pos y x := by
  classical
  obtain ⟨ord, le, lt, _⟩ := rules P pos sep hpos reg
  have step : below P pos x y := by
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i hi]
    · simpa using h
    · intro j _ hji
      simp [hji]
  have ne : x ≠ y := by
    rintro rfl
    exact P.ne_zero i (by simpa using h.symm)
  have strict := (lt x y).mpr ⟨step, ne⟩
  exact ⟨ord, strict, fun back => strict.not_ge ((le y x).mpr back)⟩

-- Compose two strict steps in the restricted order and recover the ambient comparison.
example (x y z : dominant P pos) (hxy : below P pos x.val y.val) (hne : x.val ≠ y.val)
    (hyz : below P pos y.val z.val) (hne' : y.val ≠ z.val) :
    below P pos x.val z.val ∧ x.val ≠ z.val := by
  obtain ⟨_, _, _, d, lt⟩ := rules P pos sep hpos reg
  exact (lt x z).mp (lt_trans ((lt x y).mpr ⟨hxy, hne⟩) ((lt y z).mpr ⟨hyz, hne'⟩))
