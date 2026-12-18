/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumourAngiogenesis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the five-compartment tumour angiogenesis model: the cancer-free equilibrium, its
characteristic polynomial and local exponential stability for one parameter set, and an explicit
coexistence equilibrium for another, checked both through `Params.coexistence_equilibria` and by
evaluating the vector field directly.

Both parameter sets take `α₁ = α₂ = k₃ = 2` and every other parameter `1`, except the carrying
capacity `k₂` of epithelial cells: `k₂ = 1` for the cancer-free tests and `k₂ = 320 / 9` for the
coexistence test, which makes `T = 1 / 2` a root of `f(T) = g₁(T) + g₂(T)`. -/

@[expose] public section

open Domains.Biology.CancerGenomics.TumourAngiogenesis Polynomial
open MathlibExt.Analysis.ODE

namespace DomainsTest.Biology.CancerGenomics.TumourAngiogenesis

/-- Parameters with `α₁ = α₂ = k₃ = 2`, epithelial carrying capacity `k₂ = k` and every other
parameter `1`. -/
noncomputable def params (k : ℝ) (hk : 0 < k) : Params where
  α₁ := 2
  α₂ := 2
  α₃ := 1
  μ₁ := 1
  μ₂ := 1
  μ₃ := 1
  μ₄ := 1
  μ₅ := 1
  β₁ := 1
  β₂ := 1
  γ := 1
  δ := 1
  ε := 1
  k₁ := 1
  k₂ := k
  k₃ := 2
  k₄ := 1
  α₁_pos := two_pos
  α₂_pos := two_pos
  α₃_pos := one_pos
  μ₁_pos := one_pos
  μ₂_pos := one_pos
  μ₃_pos := one_pos
  μ₄_pos := one_pos
  μ₅_pos := one_pos
  β₁_pos := one_pos
  β₂_pos := one_pos
  γ_pos := one_pos
  δ_pos := one_pos
  ε_pos := one_pos
  k₁_pos := one_pos
  k₂_pos := hk
  k₃_pos := two_pos
  k₄_pos := one_pos

/-- The cancer-free test parameters, with `k₂ = 1`. -/
noncomputable def cancerFreeParams : Params := params 1 one_pos

/-- The coexistence test parameters, with `k₂ = 320 / 9`. -/
noncomputable def coexistenceParams : Params := params (320 / 9) (by norm_num)

/-- The cancer-free equilibrium is `(1 / 2, 1 / 2, 0, 0, 0)`. -/
theorem cancerFree_eq : cancerFreeParams.cancerFree = ![1 / 2, 1 / 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [Params.cancerFree, cancerFreeParams, params]

/-- The eigenvalues at the cancer-free equilibrium are `-1` (three times), `-2` and `-3 / 2`. -/
theorem charpoly_cancerFreeJacobian :
    cancerFreeParams.cancerFreeJacobian.charpoly =
      (X + C 1) * (X + C 2) * (X + C (3 / 2)) * (X + C 1) * (X + C 1) := by
  have h := (cancerFreeParams.cancerFree_stability (by norm_num [cancerFreeParams, params])
    (by norm_num [cancerFreeParams, params])).2.2.2.2.1
  rw [h]
  norm_num [Params.cancerFree, cancerFreeParams, params]

/-- The cancer-free equilibrium is locally exponentially stable. -/
theorem cancerFree_isLocallyExponentiallyStable :
    IsLocallyExponentiallyStable cancerFreeParams.field cancerFreeParams.cancerFree :=
  (cancerFreeParams.cancerFree_stability (by norm_num [cancerFreeParams, params])
    (by norm_num [cancerFreeParams, params])).2.2.2.2.2.2.2.2.2

/-- The polynomial `f - g₁ - g₂` has degree four. -/
theorem natDegree_quartic :
    (coexistenceParams.f - coexistenceParams.g₁ - coexistenceParams.g₂).natDegree = 4 :=
  coexistenceParams.coexistence_equilibria.1

/-- The coexistence equilibrium `(1 / 4, 80 / 9, 1 / 2, 20 / 9, 5 / 3)`, from the
characterization: `T = 1 / 2` lies below `(α₁ - μ₁) / β₁ = (α₂ - μ₂) / γ = 1` and `k₃ = 2`, and
`f(1 / 2) = g₁(1 / 2) + g₂(1 / 2) = 5 / 2`. -/
theorem coexistence_example :
    coexistenceParams.field ![1 / 4, 80 / 9, 1 / 2, 20 / 9, 5 / 3] = 0 ∧
      ∀ i, 0 < (![1 / 4, 80 / 9, 1 / 2, 20 / 9, 5 / 3] : Fin 5 → ℝ) i := by
  refine (coexistenceParams.coexistence_equilibria.2 _).2 ⟨1 / 2, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [coexistenceParams, params]
  · norm_num [coexistenceParams, params]
  · norm_num [coexistenceParams, params]
  · norm_num [Params.f, Params.g₁, Params.g₂, Params.h, coexistenceParams, params]
  · funext i
    fin_cases i <;> norm_num [Params.coexistence, Params.h, coexistenceParams, params]

/-- The same coexistence equilibrium, by evaluating the vector field. -/
theorem field_coexistence_example :
    coexistenceParams.field ![1 / 4, 80 / 9, 1 / 2, 20 / 9, 5 / 3] = 0 := by
  funext i
  fin_cases i <;> norm_num [Params.field, coexistenceParams, params]

end DomainsTest.Biology.CancerGenomics.TumourAngiogenesis
