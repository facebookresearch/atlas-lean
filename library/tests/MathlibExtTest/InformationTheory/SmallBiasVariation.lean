/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SmallBiasVariation

open BooleanCube Finset InformationTheory
open MathlibExt.Probability.MarkovChainContraction (tvDist)

-- A two-bit law with probabilities 3/8, 2/8, 2/8, 1/8 at 00, 01, 10, 11.
private def gen (j : Fin 8) (i : Fin 2) : Bool :=
  if i = 0 then decide (j = 1 ∨ j = 3 ∨ j = 5) else decide (j = 2 ∨ j = 3 ∨ j = 6)

private noncomputable def law : PMF (BoolCube 2) := (PMF.uniformFintype (Fin 8)).map gen

private lemma real_mass {α : Type*} [DecidableEq α] (f : Fin 8 → α) (a : α) :
    (((PMF.uniformFintype (Fin 8)).map f) a).toReal =
      ((univ.filter (fun j ↦ a = f j)).card : ℝ) / 8 := by
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  calc _ = (∑ j : Fin 8, (if a = f j then (8 : ENNReal)⁻¹ else 0)).toReal := by
          apply congrArg ENNReal.toReal
          apply sum_congr rfl
          intro j _
          by_cases h : a = f j <;> simp [h]
       _ = _ := by
          rw [← sum_filter (fun j ↦ a = f j) (fun _ ↦ (8 : ENNReal)⁻¹), sum_const, nsmul_eq_mul]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, div_eq_mul_inv]

private lemma bias (S : Finset (Fin 2)) (hs : S.Nonempty) :
    |((law.map (parityBit S)) true).toReal - 1/2| ≤ 1/8 := by
  have counts : ∀ A : Finset (Fin 2), A.Nonempty →
      ((univ : Finset (Fin 8)).filter fun j ↦ true = parityBit A (gen j)).card = 3 ∨
      ((univ : Finset (Fin 8)).filter fun j ↦ true = parityBit A (gen j)).card = 4 := by decide
  rw [law, PMF.map_comp, real_mass]
  rcases counts S hs with h | h <;> simp only [Function.comp_apply, h] <;> norm_num

-- Odd parity means "true", unlike the Fourier library's sign convention: 11 has odd
-- singleton parity but even parity on the two-coordinate set.
example : parityBit {0} (gen 3) = true ∧ parityBit univ (gen 3) = false := by decide

example : (law (fun _ ↦ false)).toReal = 3/8 := by
  rw [law, real_mass, show (univ.filter (fun j : Fin 8 ↦ (fun _ ↦ false) = gen j)).card = 3 by decide]
  norm_num

example : tvDist law (PMF.uniformFintype (BoolCube 2)) ≤ 1/2 := by
  have h := tvDist_uniform_le_of_parityBias law (by norm_num : 0 ≤ (1/8 : ℝ)) bias
  norm_num at h ⊢
  exact h

-- Projection onto either single coordinate is bounded using only the singleton hypotheses.
example (e : Fin 1 ↪ Fin 2) :
    tvDist (law.map (fun x ↦ x ∘ e)) (PMF.uniformFintype (BoolCube 1)) ≤ 1/4 := by
  have h := tvDist_map_coordinates_uniform_le law e (by norm_num : 0 ≤ (1/8 : ℝ)) (fun S hS _ ↦ bias S hS)
  norm_num at h ⊢
  exact h
