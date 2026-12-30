/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoPatchCommuterSIR
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Tests for the two-patch commuter equations and threshold

The first two checks expand the matrix field into the component equations on the ATLAS
page *Reproduction number of the two-patch commuter SIR model* (`af_b273a2c9cb5d47407d384b69`,
model).
-/

namespace DomainsTest.Biology.Epidemiology.TwoPatchCommuterSIR

open Domains.Biology.Epidemiology.TwoPatchCommuterSIR Parameters
open Matrix

-- At home: infection by all three groups present, departures and returns.
example (p : Parameters) (S I : Cohort → ℝ) (i : Bool) :
    (p.field (S, I)).1 (i, some i) =
      -p.β i * S (i, some i) * (I (i, none) + I (i, some i) + I (i, some (!i))) / p.present i
        - p.leave i * S (i, some i) + p.returnRate i * S (!i, some i) := by
  cases i <;>
    simp [field, infection, movement, mulVec, dotProduct, Fintype.sum_prod_type] <;> ring

-- Away: infection at the destination rate, but movement at the home patch's rates.
example (p : Parameters) (S I : Cohort → ℝ) (i : Bool) :
    let j := !i
    (p.field (S, I)).2 (j, some i) =
      p.β j * S (j, some i) * (I (j, none) + I (j, some j) + I (j, some i)) / p.present j
        - p.γ * I (j, some i) + p.leave i * I (i, some i) - p.returnRate i * I (j, some i) := by
  cases i <;> simp [field, infection, transition, movement, sub_mulVec, smul_mulVec,
    mulVec, dotProduct, Fintype.sum_prod_type] <;> ring

-- Balance makes the fully susceptible state stationary.
example (p : Parameters) : p.field (p.population, 0) = 0 := by
  have h : p.movement *ᵥ p.population = 0 := by
    funext ⟨i, j⟩
    cases i <;> cases j with
    | none => simp [movement, mulVec, dotProduct, Fintype.sum_prod_type]
    | some k =>
      cases k <;> simp [movement, population, mulVec, dotProduct, Fintype.sum_prod_type] <;> ring
  simp [field, h]

private noncomputable def asymmetric : Parameters where
  home i := if i then 12 else 10
  commuters i := if i then 8 else 6
  leave i := if i then 3 else 1
  returnRate i := if i then 1 else 2
  β i := if i then 3 else 2
  γ := 1

-- Unequal mixing and transmission distinguish the two off-diagonal entries.
example : asymmetric.present false = 14 ∧ asymmetric.present true = 8 ∧
    asymmetric.q false false = 59 / 35 ∧ asymmetric.q true false = 11 / 35 ∧
    asymmetric.q false true = 33 / 40 ∧ asymmetric.q true true = 87 / 40 := by
  norm_num [q, isolated, present, population, asymmetric, Fintype.sum_bool]

-- With no commuters the larger isolated number is selected.
example : { asymmetric with commuters := 0 }.threshold = 3 := by
  norm_num [threshold, q, isolated, present, population, asymmetric, Fintype.sum_bool]

-- No permanent residents: both patches have two commuters and the same transmission rate.
example : (Parameters.mk (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 3) 1).threshold = 3 := by
  norm_num [threshold, q, isolated, present, population, Fintype.sum_bool]

end DomainsTest.Biology.Epidemiology.TwoPatchCommuterSIR
