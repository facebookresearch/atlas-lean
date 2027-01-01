/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.IntegralProjective.Pairing

open IntegralProjective

example {R P : Type} [Ring R] [IsNoetherianRing R] [AddCommGroup P] [Module R P]
    (s : P →ₗ[R] P →₀ R) (v : P) (a : R) (h : ∀ T, a ∈ tail s T)
    (hstable : ∀ T, tail s T = tail s ∅) :
    ∃ b : P →ₗ[R] ℕ →₀ ℕ →₀ R, b v = 0 ∧
      Finsupp.single 2 (Finsupp.single 3 a) ∈ LinearMap.range b := by
  obtain ⟨b, hb, hit⟩ := exists_pairing s (F := ∅) (fun T _ => hstable T) v
  exact ⟨b, hb, hit 2 3 a (h ∅)⟩
