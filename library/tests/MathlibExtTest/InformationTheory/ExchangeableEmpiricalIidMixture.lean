/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExchangeableEmpiricalIidMixture
import Mathlib.Tactic.NormNum

open scoped BigOperators ENNReal
open InformationTheory
open MathlibExt.Probability.MarkovMixing (tvDist)

open scoped Classical in
private noncomputable def prefixMass {A : Type*} [Fintype A] {n k : ℕ} (hk : k ≤ n)
    (F : (Fin n → A) → ℝ) (y : Fin k → A) :=
  ∑ x, F x * (if ∀ i, x (Fin.castLE hk i) = y i then 1 else 0)

open scoped Classical in
example (F : (Fin 2 → Bool) → ℝ)
    (h₀ : ∀ x, 0 ≤ F x) (h₁ : ∑ x, F x = 1)
    (hs : ∀ x (σ : Equiv.Perm (Fin 2)), F (x ∘ σ) = F x)
    (hd : (∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Bool => Function.Injective y),
      prefixMass (n := 2) (k := 2) le_rfl F y) = 1)
    (m : ℕ) (π : PMF (Fin m)) (coins : Fin m → PMF Bool) :
    (1/2 : ℝ) ≤ tvDist (prefixMass (n := 2) (k := 2) le_rfl F)
      (fun y => ∑ j, (π j).toReal * ∏ i, (coins j (y i)).toReal) := by
  have h := (exchangeable_empirical_iid_mixture (n := 2) (k := 2)
    (by decide) le_rfl F h₀ h₁ hs).2.2 (by decide) (by simpa [prefixMass] using hd) m π coins
  unfold prefixMass
  norm_num [Nat.descFactorial] at h ⊢
  exact h
