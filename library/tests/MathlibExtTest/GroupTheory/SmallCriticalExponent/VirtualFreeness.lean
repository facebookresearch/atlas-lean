/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.VirtualFreeness

open MathlibExt.GroupTheory.SmallCriticalExponentVirtuallyFreeAMR10Problem0506Wanted

example : smallCriticalExponentVirtuallyFree := smallCriticalExponentVirtuallyFree_holds

-- In dimension zero the group of isometries is trivial.
example (A : GL (Fin (0 + 1)) ℝ) (h : IsHyperbolicIsometry A) : A = 1 := by
  apply Units.ext
  ext i j
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i j
  have e := congrArg (fun M : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ => M 0 0) h.1
  simp [Matrix.mul_apply, lorentzForm] at e ⊢
  nlinarith [h.2]

-- For finite groups the series converges at s = 0.
example {n : ℕ} (Γ : Subgroup (GL (Fin (n + 1)) ℝ)) [Finite Γ]
    (h : ∀ A ∈ Γ, IsHyperbolicIsometry A) (hd : DiscreteTopology Γ) (hf : Γ.FG) :
    ∃ H : Subgroup Γ, H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨_, he, ht⟩ := smallCriticalExponentVirtuallyFree_holds n
  exact ht Γ h hd hf ⟨0, he, Summable.of_finite⟩
