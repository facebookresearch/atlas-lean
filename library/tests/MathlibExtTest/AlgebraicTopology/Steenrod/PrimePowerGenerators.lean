/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.Steenrod.PrimePowerGenerators
import Mathlib.Data.Matrix.Basis

/-! # Order of squares, odd-prime signs, and indispensable generators -/

noncomputable section
open SteenrodPower Finset
namespace PrimePowerGeneratorsTest
private abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 2)
private def q (n : ℕ) : M := if n = 0 then 1 else if n = 1 then Matrix.single 1 0 1
  else if n = 2 then Matrix.single 2 1 1 else 0
private lemma zero_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ¬(a = 2 ∧ b = 1)) :
    q a * q b = 0 := by
  simp only [q, ite_eq_right ha.ne', ite_eq_right hb.ne']
  by_cases a1 : a = 1 <;> by_cases a2 : a = 2 <;> by_cases b1 : b = 1 <;> by_cases b2 : b = 2 <;>
    simp_all [Matrix.single_mul_single_of_ne]
private lemma relations : HasAdemRelations 2 q := by
  refine ⟨by simp [q], ?_⟩; intro a b ha hab
  have hb : 0 < b := by omega
  rw [zero_prod ha hb (by omega)]; symm; apply sum_eq_zero; intro j hj
  have hj' := mem_range.mp hj
  by_cases hz : j = 0
  · subst j; by_cases h : a + b = 2
    · have h₁ : a = 1 := by omega
      have h₂ : b = 1 := by omega
      subst a; subst b; norm_num [coeff]
    · have big : 2 < a + b := by omega
      simp [q, show a + b ≠ 1 by omega, h, ha.ne']
  · rw [zero_prod (by omega) (by omega) (by omega), smul_zero]

-- The wrong order is genuinely different. The rightmost Q¹ takes the first basis
-- vector to the second; Q² takes it on to the third, whereas Q² kills the first.
example : op 2 1 * op 2 2 = op 2 3 ∧ op 2 2 * op 2 1 ≠ op 2 3 := by
  constructor
  · have h := (op_relations 2).2 1 2 (by decide) (by decide)
    simpa [coeff, Nat.choose, (op_relations 2).1] using h
  · intro h; have eq := congrArg (evaluate 2 q relations) h
    rw [map_mul, evaluate_op, evaluate_op, evaluate_op] at eq
    have e := congrArg (fun A : M ↦ A 2 0) eq
    norm_num [q, Matrix.single_mul_single_same] at e

-- At an odd prime the signed leading coefficient need not be one, and the
-- secondary term need not be absent. The order in Q⁵Q¹ is retained.
example : op 3 3 * op 3 3 = (2 : ZMod 3) • op 3 6 + op 3 5 * op 3 1 := by
  have h := (op_relations 3).2 3 3 (by decide) (by decide)
  have c₀ : coeff 3 3 3 0 = 2 := by decide
  have c₁ : coeff 3 3 3 1 = 1 := by decide
  simpa [Finset.sum_range_succ, c₀, c₁, (op_relations 3).1] using h

private local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The leading coefficient is two, but its inverse is three in characteristic five.
-- Exercise elimination itself rather than just expanding an input relation.
example : op 5 10 = (3 : ZMod 5) • (op 5 5 * op 5 5 - op 5 9 * op 5 1) := by
  have not_pow (k : ℕ) : 10 ≠ 5 ^ k := by
    rcases k with _ | _ | k
    · decide
    · decide
    · have h : 25 ≤ 5 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ k + 2)
      omega
  have h := elimination 5 (op 5) (op_relations 5) (by decide : 0 < 10) not_pow
  have c₀ : (coeff 5 5 5 0)⁻¹ = 3 := by
    rw [show coeff 5 5 5 0 = 2 by decide]
    apply inv_eq_of_mul_eq_one_right; decide
  have c₁ : coeff 5 5 5 1 = 1 := by decide
  simpa [show Nat.log 5 10 = 1 by decide, c₀, c₁] using h

example : detect 3 2 (op 3 9) ≠ detect 3 2 (op 3 3 * op 3 6) := by
  intro h; rw [map_mul, detect_op, detect_op, detect_op] at h
  have e := congrArg TrivSqZeroExt.snd h; norm_num at e

-- Even all the other indices together cannot replace an omitted prime power.
example : Algebra.adjoin (ZMod 2) (op 2 '' ({8}ᶜ : Set ℕ)) ≠ ⊤ := by
  intro h; have e := (adjoin_eq_top_iff 2 _).mp h 3; norm_num at e

end PrimePowerGeneratorsTest
