/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.CosetTree

/-! # Two consecutive turns in different factors -/

open MathlibExt.GroupTheory.AmalgamSQ.CosetTree Monoid PushoutI

variable {G : Fin 2 → Type} [∀ i, Group (G i)] {C : Type} [Group C]
    {φ : ∀ i, C →* G i}

example (hφ : ∀ i, Function.Injective (φ i)) (a : G 0) (b : G 1)
    (ha : of (φ := φ) 0 a • origin φ ≠ origin φ)
    (hb : of (φ := φ) 1 b • origin φ ≠ origin φ) :
    (tree φ hφ).dist (origin φ) ((of (φ := φ) 0 a * of 1 b) • origin φ) = 2 := by
  rw [mul_smul]
  exact (connected φ).dist_eq (acyclic hφ)
    (.cons (of_step 0 a ha) (by decide) (.one (translate (of 0 a) (of_step 1 b hb))))

example (c : C) : base φ c • origin φ = origin φ :=
  (fixes_origin φ _).mpr ⟨c, rfl⟩
