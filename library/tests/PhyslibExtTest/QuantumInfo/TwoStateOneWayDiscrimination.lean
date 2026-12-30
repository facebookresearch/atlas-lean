/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TwoStateOneWayDiscrimination

open Matrix PhyslibExt.QuantumInfo.OneWayDiscrimination
open scoped Matrix

namespace PhyslibExtTest.QuantumInfo.TwoStateOneWayDiscrimination

/-- The complex phase distinguishing two Bell-type states in a qutrit–qubit system. -/
private def phase (t : Bool) : ℂ := if t then Complex.I else -Complex.I

/-- Unnormalized amplitudes of $|00\rangle\pm i|11\rangle$. Alice's third level is unused. -/
private def raw (t : Bool) (p : Fin 3 × Fin 2) : ℂ :=
  if p = (0, 0) then 1 else if p = (1, 1) then phase t else 0

private lemma energy (t : Bool) : ∑ p, ‖raw t p‖ ^ 2 = 2 := by
  cases t <;> norm_num [raw, phase, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The normalized pair. -/
private noncomputable def state (t : Bool) : Ket (Fin 3 × Fin 2) where
  vec p := raw t p / (Real.sqrt 2 : ℂ)
  normalized' := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, ← Finset.sum_div, energy, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma orthogonal : ∑ p, star (state true p) * state false p = 0 := by
  have e (p) : star (state true p) * state false p = star (raw true p) * raw false p / 2 := by
    change (starRingEnd ℂ) (_ / _) * (_ / _) = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
    congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp_rw [e]; rw [← Finset.sum_div]
  norm_num [raw, phase, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Complex.I_sq]

-- A projective protocol with just one message distinguishes these entangled states with certainty.
example : ∃ (U : unitaryGroup (Fin 3) ℂ) (R : Fin 3 → POVM Bool (Fin 2)),
    (∑ i, jointProbability U (state true) i ((R i).mats true).mat) = 1 ∧
    (∑ i, jointProbability U (state false) i ((R i).mats false).mat) = 1 := by
  obtain ⟨U, R, _, _, h⟩ := exists_perfect_protocol _ _ orthogonal
  exact ⟨U, R, h⟩

private lemma std (t : Bool) (i : Fin 3) (j : Fin 2) :
    branch 1 (state t) i j = raw t (i, j) / (Real.sqrt 2 : ℂ) := by
  change (((1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * of (fun a b ↦ state t (a, b))) i j) = _
  rw [conjTranspose_one, Matrix.one_mul]; rfl

-- The choice of Alice's basis matters: in the computational basis Bob sees the same ray on
-- either state, so every Bob projector has the same joint probability for the two preparations.
example (i : Fin 3) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    jointProbability 1 (state true) i Q = jointProbability 1 (state false) i Q := by
  have same (a : Fin 3) (ha : a ≠ 1) : branch 1 (state true) a = branch 1 (state false) a := by
    funext b; simp [std, raw, ha]
  have neg : branch 1 (state true) 1 = -branch 1 (state false) 1 := by
    funext b; fin_cases b <;> norm_num [std, Pi.neg_apply, raw, phase, neg_div]
  by_cases h : i = 1
  · subst i; simp [jointProbability, neg, Matrix.mulVec_neg]
  · simp only [jointProbability, same i h]

-- On Alice's unused third level the joint probability is zero for either preparation and any Q.
example (t : Bool) (Q : Matrix (Fin 2) (Fin 2) ℂ) : jointProbability 1 (state t) 2 Q = 0 := by
  have zero : branch 1 (state t) 2 = 0 := by
    funext b; norm_num [std, raw]
  simp [jointProbability, zero]

end PhyslibExtTest.QuantumInfo.TwoStateOneWayDiscrimination
