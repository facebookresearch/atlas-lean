/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# Application of rapid-decay uniqueness

Specialize the radial bound to a domain in three-dimensional Euclidean space.
-/

open MathlibExt.Analysis.AMR22Problem3027Wanted

example (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : IsOpen D) (hc : IsConnected D)
    (hb : ¬ Bornology.IsBounded D) :
    ∃ ε : ℝ → ℝ, ContinuousOn ε (Set.Ici 0) ∧ (∀ r ∈ Set.Ici 0, 0 < ε r) ∧
      ∀ u, IsHarmonicOn D u → (∀ x ∈ D, |u x| < ε ‖x‖) → ∀ x ∈ D, u x = 0 :=
  conjecture_holds 3 (by decide) D hD hc hb
