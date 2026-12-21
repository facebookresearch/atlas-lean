/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631

/-!
# Consequences of planar five-choosability
-/

open MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hp : G.IsPlanar) : G.Colorable 5 :=
  (planarFiveChoosable_holds V G hp).colorable

-- The bound is uniform over palettes, including larger lists at individual vertices.
example {V : Type} [Fintype V] (G : SimpleGraph V) (hp : G.IsPlanar)
    (L : V → Finset ℕ) (size : ∀ v, 5 ≤ (L v).card) :
    ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ a b, G.Adj a b → f a ≠ f b := by
  obtain ⟨f, hf⟩ := planarFiveChoosable_holds V G hp ℕ L size
  exact ⟨f, hf, fun _ _ e => f.valid e⟩

-- The uniform bound cannot be lowered.
example (q : ℕ) :
    (∀ n (G : SimpleGraph (Fin n)), G.IsPlanar → G.IsListColorable q) ↔ 5 ≤ q := by
  constructor
  · intro h
    obtain ⟨n, G, hp, _, lower⟩ := planarListChromaticFiveAttained_holds
    exact le_of_not_gt fun lt => lower q lt (h n G hp)
  · exact fun le n G hp => (planarFiveChoosable_holds (Fin n) G hp).mono le
