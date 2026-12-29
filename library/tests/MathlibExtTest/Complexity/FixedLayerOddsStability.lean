/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedLayerOddsStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (n k : ℕ) (kn : k≤n) (a b : Fin (n+2) → ℝ) (ha : ∀ i,0<a i) (hb : ∀ i,0<b i)
    (i j : Fin (n+2)) (neq : a i*b j≠a j*b i) :
    let L := (univ : Finset (Fin (n+2))).powersetCard (k+1)
    let W := fun (v : Fin (n+2) → ℝ) (S : Finset (Fin (n+2))) => ∏ i∈S,v i
    let m := fun v i => ∑ S∈L,if i∈S then W v S/(∑ T∈L,W v T) else 0
    m a≠m b := by
  intro L W m same
  obtain ⟨r,_,eq⟩ := (fixed_layer_odds_stability n k kn a b ha hb).2.2.mp same
  exact neq (by rw [eq i,eq j]; ac_rfl)
