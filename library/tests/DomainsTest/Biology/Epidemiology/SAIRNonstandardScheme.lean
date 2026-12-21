/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SAIRNonstandardScheme
import Mathlib.Tactic.NormNum

/-!
# Tests for the nonstandard scheme of the SAIR model with saturated incidence

For the parameters of the numerical example ($\mu = 1/2$, $\beta_0 = 20$, $\alpha = 1/100$,
$\sigma = 1$, $\delta = \epsilon = r = d = 1/100$), the basic reproduction number of the
next-generation matrices is $20/(1.52 \cdot 0.52) = 6250/247 > 1$, so the disease-free equilibrium
of the scheme is unstable for every step size; the disease-free state is a fixed point of the scheme
for all parameters and step sizes; one step of the scheme from a positive state is positive; and
with $\tau = \ln 2$ the scheme does not keep the total population at most $1$.
-/

open NNReal MathlibExt.Biology.Epidemiology Domains.Biology.Epidemiology.SAIRNonstandardScheme

namespace DomainsTest.Biology.Epidemiology.SAIRNonstandardScheme

-- For the example parameters, `R₀ > 1`, so the disease-free equilibrium is unstable.
example (τ : Set.Ioi (0 : ℝ)) :
    let p : Params := ⟨1 / 2, 20, 1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    ∃ η > 0, ∀ ρ > 0, ∃ x₀ : Fin 4 → ℝ≥0, (∀ i, 0 < x₀ i) ∧ dist x₀ ![1, 0, 0, 0] < ρ ∧
      ∃ n, η ≤ dist ((step p τ)^[n] x₀) ![1, 0, 0, 0] := by
  intro p
  exact (dfe_unstable p τ (by norm_num [p])).2

-- One step of the scheme from a positive state is positive.
example (p : Params) (τ : Set.Ioi (0 : ℝ)) (x : Fin 4 → ℝ≥0) (hx : ∀ i, 0 < x i) (i : Fin 4) :
    0 < step p τ x i := by
  have h := ((positivity_and_equilibria p τ).1 x hx).2 (fun n ↦ (step p τ)^[n] x) rfl
    (fun n ↦ Function.iterate_succ_apply' _ _ _) 1 i
  simpa using h

-- For the example parameters, the basic reproduction number is `6250 / 247`.
example :
    NextGenerationMatrix.R0 !![0, 20; 0, 0]
        !![1 + 1 / 100 + 1 / 100 + 1 / 2, 0; -1, 1 / 100 + 1 / 100 + 1 / 2] = 6250 / 247 := by
  let p : Params := ⟨1 / 2, 20, 1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h := (R0_eq p).2
  simp only [p] at h
  rw [h]
  norm_num

-- The disease-free state is a fixed point of the scheme for every step size.
example (p : Params) (τ : Set.Ioi (0 : ℝ)) : step p τ ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
  refine ((positivity_and_equilibria p τ).2 _).mpr ?_
  rw [vectorField_eq]
  simp

-- With `τ = ln 2`, one step of the scheme raises the total population above `1`.
example :
    let p : Params := ⟨1 / 2, 20, 1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let τ : Set.Ioi (0 : ℝ) := ⟨Real.log 2, Real.log_pos one_lt_two⟩
    ¬∑ i, (step p τ ![1 / 2, 0, 1 / 2, 0] i : ℝ) ≤ 1 := by
  intro p τ
  have h := one_step_total.2.1
  intro hle
  linarith

end DomainsTest.Biology.Epidemiology.SAIRNonstandardScheme
