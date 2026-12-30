/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Harmonic
open SimpleGraph SimpleGraph.PlanarGrid

example {V : Type*} [Fintype V] {G : SimpleGraph (WithFrame V)}
    {p : WithFrame V → Point} (hp : Framed p) (hs : Saturated p G) :
    ∃ w, Supported G w ∧ Balanced w p ∧ Rigid w := by
  obtain ⟨w, hw, hb⟩ := hp.weights hs
  exact ⟨w, hw, hb, hb.rigid hw hp hs⟩

example (w : Empty → WithFrame Empty → ℝ) (f : WithFrame Empty → ℝ) : Harmonic w f :=
  fun v => isEmptyElim v

example {V : Type*} [Fintype V] {w : V → WithFrame V → ℝ} (hr : Rigid w)
    {f : WithFrame V → ℝ} (hf : Harmonic w f) (v : V)
    (h₀ : f (.inr 0) = 0) (h₁ : f (.inr 1) = 0) (hv : f (.inl v) = 0) :
    f (.inr 2) = 0 := by
  have e := hr (a := .inr 0) (b := .inr 1) (c := .inl v)
    (by simp) (by simp) (by simp) f hf h₀ h₁ hv
  rw [e]; rfl
