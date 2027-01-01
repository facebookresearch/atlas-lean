/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AdaptiveCureSIS
import Mathlib.Tactic.NormNum

/-!
# Tests for network SIS with local cure feedback
-/

open Domains.Biology.Epidemiology.AdaptiveCureSIS

-- Two independent half-risk neighbours produce risk 3/4, not 1.
example : field (fun v u : Fin 3 => if v = 0 ∧ u ≠ 0 then 1 else 0)
    (1 / 2) 0 (fun u => if u = 0 then 0 else 1) 0 = 3 / 4 := by
  norm_num [field, Fin.prod_univ_succ]

-- A contact from 1 to 0 does not transmit in the reverse direction.
example : field (fun v u : Fin 2 => if v = 0 ∧ u = 1 then 1 else 0)
    1 0 (fun u => if u = 0 then 1 else 0) 1 = 0 := by
  norm_num [field, Fin.prod_univ_succ]

-- Feedback starts at zero and accumulates only local infection.
example {ι : Type*} (ρ t : ℝ) (x : ι → ℝ) (v : ι) :
    adaptiveCure ρ (fun _ => x) t v = ρ * t * x v := by
  rw [adaptiveCure, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc]

-- The disease-free solution works on every network, even when the network changes.
example {ι : Type*} [Fintype ι] (A : ℝ → Matrix ι ι ℝ) (γ : ℝ → ℝ) (ρ : ℝ) :
    IsSolution A γ (adaptiveCure ρ 0) 0 := by
  intro t ht v
  simp [field]

-- With no curing, complete infection persists.
example {ι : Type*} [Fintype ι] (A : ℝ → Matrix ι ι ℝ) (γ : ℝ → ℝ) :
    IsSolution A γ 0 1 := by
  intro t ht v
  simp [field]
