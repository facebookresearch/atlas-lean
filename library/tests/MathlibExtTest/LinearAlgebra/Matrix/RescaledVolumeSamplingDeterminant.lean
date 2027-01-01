/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.LinearAlgebra.Matrix.RescaledVolumeSamplingDeterminant
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three independent draws from two rows

For the design with rows `(1, 1)` and `(0, 2)` sampled with probabilities `1/3` and `2/3`,
we enumerate all eight ordered triples. The mean determinant is `24` with inverse-probability
rescaling and `16/3` without it. A second design has identical columns and vanishing determinant
for every draw sequence, regardless of its length.
-/

open Matrix
open scoped BigOperators

namespace RescaledSampling.Examples

-- A three-cycle distinguishes applying the permutation from applying its inverse.
example {n : ℕ} (f : Fin 3 ↪o Fin n) :
    enumerateRows (Set.powersetCard.ofFinEmbEquiv f, finRotate 3) 0 = f 1 := by
  simp [enumerateRows]

private noncomputable abbrev gram {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (q : Fin n → ℝ) (π : Fin k → Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))

private noncomputable abbrev sqMinor {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin d → Fin n) : ℝ := (X.submatrix u id).det ^ 2

private abbrev design : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]

private noncomputable abbrev prob : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private lemma prob_law : (∀ i, 0 < prob i) ∧ ∑ i, prob i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [prob]
  · norm_num [Fin.sum_univ_two, prob]

example : sqMinor design id = 4 := by
  norm_num [sqMinor, det_fin_two, design]

private lemma design_det : (design.transpose * design).det = 4 := by
  norm_num [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, design]

-- The three indices are ordered: each summand is the contribution of one draw sequence.
private lemma sum_triples (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ π, f π = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun π => (π 0, π 1, π 2)
      left_inv := fun _ => rfl
      right_inv := fun π => by funext i; fin_cases i <;> rfl }
  calc
    ∑ π, f π = ∑ p : Fin 2 × Fin 2 × Fin 2, f ![p.1, p.2.1, p.2.2] := (e.sum_comp f).symm
    _ = _ := by simp_rw [Fintype.sum_prod_type]

-- Every mixed triple contributes two cross terms; the two constant triples contribute none.
private lemma det_triple (w : Fin 2 → ℝ) (a b c : Fin 2) :
    (gram design w ![a, b, c]).det = if a = b ∧ b = c then 0 else 8 * (w 0)⁻¹ * (w 1)⁻¹ := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [gram, design, det_fin_two, Fin.sum_univ_three, vecMulVec_apply] <;> ring

example : (gram design prob ![0, 0, 1]).det = 36 ∧ (gram design prob ![0, 1, 1]).det = 36 := by
  norm_num [det_triple, prob]

-- The probability of drawing both rows at least once.
example :
    (∑ π : Fin 3 → Fin 2, if π 0 = π 1 ∧ π 1 = π 2 then 0 else ∏ t, prob (π t)) = 2 / 3 := by
  rw [sum_triples]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_three, prob]

example : (∑ π : Fin 3 → Fin 2, (∏ t, prob (π t)) * (gram design prob π).det) = 24 := by
  rw [sum_triples]
  norm_num [det_triple, Fin.sum_univ_two, Fin.prod_univ_three, prob]

-- Keep the same sampling law but give each observed outer product unit weight.
example :
    (∑ π : Fin 3 → Fin 2, (∏ t, prob (π t)) * (gram design (fun _ => 1) π).det) = 16 / 3 := by
  rw [sum_triples]
  norm_num [det_triple, Fin.sum_univ_two, Fin.prod_univ_three, prob]

-- Distinct nonzero rows, both on the same line.
private abbrev singular : Matrix (Fin 2) (Fin 2) ℝ := fun i _ => ![1, 2] i

example : (singular.transpose * singular).det = 0 := by
  simp [det_fin_two, singular]

private lemma singular_det {k : ℕ} (q : Fin 2 → ℝ) (π : Fin k → Fin 2) :
    (gram singular q π).det = 0 := by
  simp [gram, singular, det_fin_two, Matrix.sum_apply, vecMulVec_apply]

example (k : ℕ) : (∑ π : Fin k → Fin 2, (∏ t, prob (π t)) * (gram singular prob π).det) = 0 := by
  simp [singular_det]

-- The general identity yields the same number as the independent enumeration.
example : (∑ π : Fin 3 → Fin 2, (∏ t, prob (π t)) * (gram design prob π).det) = 24 := by
  have h := design.sum_rescaled_gram_det (k := 3) prob prob_law.1 prob_law.2 (by decide)
  rw [design_det] at h
  convert h using 1
  norm_num [Nat.factorial]

end RescaledSampling.Examples
