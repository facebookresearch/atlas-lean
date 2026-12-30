/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RangeCompatibleEvaluation
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# Tests for range-compatible additive maps

Evaluation over the Hamilton quaternions distinguishes a coefficient on the right from one on
the left. Complex conjugation in one row and a nonadditive rational selector in two rows
separate the two hypotheses of the fixed-vector theorem.
-/

open scoped Matrix Quaternion

noncomputable section

namespace QuaternionEval

private abbrev Vec := Fin 2 → ℍ
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℍ

example : DivisionRing ℍ := inferInstance

private def i : ℍ := ⟨0, 1, 0, 0⟩
private def j : ℍ := ⟨0, 0, 1, 0⟩
private def k : ℍ := ⟨0, 0, 0, 1⟩
private def x : Vec := ![i, j]

private def rightEval : Mat →+ Vec where
  toFun M := M *ᵥ x
  map_zero' := Matrix.zero_mulVec x
  map_add' M N := Matrix.add_mulVec M N x

example (M : Mat) : rightEval M ∈ Set.range M.mulVec := ⟨x, rfl⟩

private lemma right_single (r c : Fin 2) (a : ℍ) :
    rightEval (Matrix.single r c a) r = a * x c := by
  simp [rightEval, Matrix.single_mulVec]

-- Each column unit reads one coefficient, using either output row.
example (r c : Fin 2) : rightEval (Matrix.single r c 1) r = x c := by
  rw [right_single, one_mul]

example (y : Vec) (h : ∀ M : Mat, rightEval M = M *ᵥ y) : y = x := by
  funext c
  have hc := congrFun (h (Matrix.single 0 c 1)) 0
  simpa [right_single, Matrix.single_mulVec] using hc.symm

private lemma left_single (y : Vec) (r c : Fin 2) (a : ℍ) :
    y ⬝ᵥ (Matrix.single r c a : Mat) r = y c * a := by
  simp [dotProduct, Matrix.single_apply, mul_ite]

private def probe : Mat := Matrix.single 0 0 j

-- On row zero the two products are j * i = -k and i * j = k, respectively.
private lemma probe_values : rightEval probe 0 = -k ∧ x ⬝ᵥ probe 0 = k := by
  rw [probe, right_single, left_single, show x 0 = i from rfl]
  constructor <;> apply Quaternion.ext <;> norm_num [i, j, k]

private lemma probe_ne : rightEval probe 0 ≠ x ⬝ᵥ probe 0 := by
  rw [probe_values.1, probe_values.2]
  intro h
  have hk := congrArg (fun q : ℍ ↦ q.imK) h
  norm_num [k] at hk

-- Even changing the left coefficients cannot repair the formula.
example : ¬ ∃ y : Vec, ∀ (M : Mat) (r : Fin 2), rightEval M r = y ⬝ᵥ M r := by
  rintro ⟨y, hy⟩
  have hyx : y = x := by
    funext c
    simpa only [right_single, left_single, one_mul, mul_one] using
      (hy (Matrix.single 0 c 1) 0).symm
  subst y
  exact probe_ne (hy probe 0)

-- The right coefficients of any compatible additive map can be recovered from row zero.
example (G : Mat →+ Vec) (hr : ∀ M, G M ∈ Set.range M.mulVec) (M : Mat) :
    G M = M *ᵥ (fun c ↦ G (Matrix.single 0 c 1) 0) := by
  obtain ⟨y, hy⟩ := Matrix.exists_mulVec_of_addHom_mem_range (by decide : 2 ≤ 2) G hr
  have h (c : Fin 2) : G (Matrix.single 0 c 1) 0 = y c := by
    simpa [Matrix.single_mulVec] using congrFun (hy (Matrix.single 0 c 1)) 0
  simp_rw [h]
  exact hy M

end QuaternionEval

end

open Matrix

/- With one row, complex conjugation is additive and range-compatible but is not
multiplication by any fixed vector. -/
example :
    ∃ F : Matrix (Fin 1) (Fin 1) ℂ →+ (Fin 1 → ℂ),
      (∀ M, F M ∈ Set.range M.mulVec) ∧ ¬ ∃ x, ∀ M, F M = M *ᵥ x := by
  let F : Matrix (Fin 1) (Fin 1) ℂ →+ (Fin 1 → ℂ) :=
    { toFun := fun M i ↦ star (M i 0)
      map_zero' := funext fun _ ↦ star_zero ℂ
      map_add' := fun A B ↦ funext fun i ↦ star_add (A i 0) (B i 0) }
  refine ⟨F, ?_, ?_⟩
  · intro M
    refine ⟨fun _ ↦ star (M 0 0) / M 0 0, funext fun i ↦ ?_⟩
    obtain rfl := Subsingleton.elim i 0
    by_cases h : M 0 0 = 0
    · simp [F, mulVec, dotProduct, h]
    · simp [F, mulVec, dotProduct]
      field_simp
  · rintro ⟨x, hx⟩
    have hz (z : ℂ) : star z = z * x 0 := by
      simpa [F, mulVec, dotProduct] using congrFun (hx (fun _ _ ↦ z)) 0
    have h₁ : x 0 = 1 := by simpa using (hz 1).symm
    have hi := congrArg Complex.im (hz Complex.I)
    norm_num [h₁] at hi

/- Even for two rows, range compatibility alone does not give a fixed vector.
The selector keeps a column exactly when its first entry is nonzero; its failure of
additivity is witnessed by the two coordinate columns. -/
example :
    ∃ F : Matrix (Fin 2) (Fin 1) ℚ → (Fin 2 → ℚ),
      (∀ M, F M ∈ Set.range M.mulVec) ∧
      F (single 0 0 1 + single 1 0 1) ≠ F (single 0 0 1) + F (single 1 0 1) ∧
      ¬ ∃ x, ∀ M, F M = M *ᵥ x := by
  let F (M : Matrix (Fin 2) (Fin 1) ℚ) : Fin 2 → ℚ :=
    if M 0 0 = 0 then 0 else M.col 0
  let a : Matrix (Fin 2) (Fin 1) ℚ := single 0 0 1
  let b : Matrix (Fin 2) (Fin 1) ℚ := single 1 0 1
  have hab : F (a + b) ≠ F a + F b := by
    intro h
    have h₁ := congrFun h 1
    norm_num [F, a, b, Matrix.single, Matrix.col] at h₁
  refine ⟨F, ?_, hab, ?_⟩
  · intro M
    by_cases h : M 0 0 = 0
    · exact ⟨0, by simp [F, h]⟩
    · exact ⟨fun _ ↦ 1, by ext i; simp [F, h, Matrix.col, mulVec, dotProduct]⟩
  · rintro ⟨x, hx⟩
    exact hab (by rw [hx (a + b), hx a, hx b, add_mulVec])

-- With no columns a compatible map is zero.
example {D : Type*} [DivisionRing D] (F : Matrix (Fin 2) (Fin 0) D →+ (Fin 2 → D))
    (hF : ∀ M, F M ∈ Set.range M.mulVec) (M : Matrix (Fin 2) (Fin 0) D) : F M = 0 := by
  obtain ⟨v, hv⟩ := Matrix.exists_mulVec_of_addHom_mem_range (by decide : 2 ≤ 2) F hF
  ext i
  simp [hv M, Matrix.mulVec, dotProduct]
