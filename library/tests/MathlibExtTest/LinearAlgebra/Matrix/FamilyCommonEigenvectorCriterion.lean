/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FamilyCommonEigenvectorCriterion
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Pairwise and simultaneous eigenvectors

The three pairs of `triple` share the lines spanned by `(0, 1)`, `(1, 0)`, and `(1, 1)`,
respectively. No nonzero vector works for all three. In contrast, `triangularTriple` has a
common eigenvector even though its first two matrices do not commute.
-/

open Matrix

namespace FamilyEigenvectorExamples

open Matrix.FamilyEigenvector

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/- Each matrix preserves two of the three lines, but no line occurs in all three. -/
private def triple : Fin 3 → Mat 2 :=
  ![!![0, 0; 0, 1], !![1, 0; 1, 0], !![0, 1; 0, 1]]

/- The second coordinate vector has eigenvalues `1` and `0` for the first two matrices. -/
private theorem triple_zero_one :
    (![0, 1] : Fin 2 → ℂ) ≠ 0 ∧
      triple 0 *ᵥ ![0, 1] = (1 : ℂ) • ![0, 1] ∧
      triple 1 *ᵥ ![0, 1] = (0 : ℂ) • ![0, 1] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 1), ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [triple, mulVec, dotProduct, Fin.sum_univ_two]

/- The first coordinate vector has eigenvalue `0` for both the first and last matrices. -/
private theorem triple_zero_two :
    (![1, 0] : Fin 2 → ℂ) ≠ 0 ∧
      triple 0 *ᵥ ![1, 0] = (0 : ℂ) • ![1, 0] ∧
      triple 2 *ᵥ ![1, 0] = (0 : ℂ) • ![1, 0] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [triple, mulVec, dotProduct, Fin.sum_univ_two]

/- The all-ones vector has eigenvalue `1` for both the last two matrices. -/
private theorem triple_one_two :
    (![1, 1] : Fin 2 → ℂ) ≠ 0 ∧
      triple 1 *ᵥ ![1, 1] = (1 : ℂ) • ![1, 1] ∧
      triple 2 *ᵥ ![1, 1] = (1 : ℂ) • ![1, 1] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [triple, mulVec, dotProduct, Fin.sum_univ_two]

/- Any two distinct members have a common nonzero eigenvector. -/
private theorem triple_pairwise (i j : Fin 3) (hne : i ≠ j) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, triple i *ᵥ v = μ • v) ∧
      ∃ ν : ℂ, triple j *ᵥ v = ν • v := by
  wlog hlt : i < j generalizing i j
  · obtain ⟨v, hv, hj, hi⟩ := this j i hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    exact ⟨v, hv, hi, hj⟩
  fin_cases i <;> fin_cases j <;> try exact (not_lt_of_ge (by decide) hlt).elim
  · exact ⟨_, triple_zero_one.1, ⟨1, triple_zero_one.2.1⟩, 0, triple_zero_one.2.2⟩
  · exact ⟨_, triple_zero_two.1, ⟨0, triple_zero_two.2.1⟩, 0, triple_zero_two.2.2⟩
  · exact ⟨_, triple_one_two.1, ⟨1, triple_one_two.2.1⟩, 1, triple_one_two.2.2⟩

/- Pairwise common eigenvectors need not give a simultaneous nonzero eigenvector. -/
private theorem triple_no_common :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, triple i *ᵥ v = μ • v := by
  rintro ⟨v, hv, h⟩
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc⟩ := h 2
  by_cases hx : v 0 = 0
  · have hy : v 1 = 0 := by
      simpa [triple, mulVec, dotProduct, Fin.sum_univ_two, hx] using congrFun hc 0
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · have ha₀ : a * v 0 = 0 := by
      simpa [triple, mulVec, dotProduct, Fin.sum_univ_two] using (congrFun ha 0).symm
    have ha' := (mul_eq_zero.mp ha₀).resolve_right hx
    have hy : v 1 = 0 := by
      simpa [triple, mulVec, dotProduct, Fin.sum_univ_two, ha'] using congrFun ha 1
    apply hx
    simpa [triple, mulVec, dotProduct, Fin.sum_univ_two, hy] using congrFun hb 1

/- A positive example: two upper triangular matrices from `triple`, and the identity. -/
private def triangularTriple : Fin 3 → Mat 2 := ![triple 0, triple 2, 1]

/- All three upper triangular matrices preserve the first coordinate line. -/
private theorem triangularTriple_common :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, triangularTriple i *ᵥ v = μ • v := by
  refine ⟨![1, 0], triple_zero_two.1, fun i ↦ ⟨(![0, 0, 1] : Fin 3 → ℂ) i, ?_⟩⟩
  fin_cases i <;> simp [triangularTriple, triple, funext_iff, Fin.forall_fin_two]

/- A simultaneous eigenvector does not force the matrices to commute. -/
private theorem triangularTriple_not_commute :
    ¬ Commute (triangularTriple 0) (triangularTriple 1) := by
  intro h
  have h₀₁ := congrArg (fun M : Mat 2 ↦ M 0 1) h.eq
  simp [triangularTriple, triple, Matrix.mul_apply, Fin.sum_univ_two] at h₀₁

-- Apply both directions of the public test to families whose eigenlines were checked above.
example : (gram triple).det ≠ 0 := fun h ↦
  triple_no_common ((exists_common_eigenvector_iff_det_gram triple).mpr h)

example : (gram triangularTriple).det = 0 :=
  (exists_common_eigenvector_iff_det_gram triangularTriple).mp triangularTriple_common

-- An empty ambient space has determinant one and no nonzero eigenvector.
example (s : ℕ) (A : Fin s → Mat 0) : (gram A).det = 1 := Matrix.det_isEmpty

-- An empty family in positive dimension has a common eigenvector.
example (A : Fin 0 → Mat 2) : (gram A).det = 0 :=
  (exists_common_eigenvector_iff_det_gram A).mp ⟨![1, 0], triple_zero_two.1, fun i ↦ i.elim0⟩

-- Commutators of the original generators alone do not test every bounded exponent.
private def a : Mat 3 := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
private def b : Mat 3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
private def x : Fin 3 → ℂ := ![1, 0, 0]

example : (a * b - b * a) *ᵥ x = 0 ∧ (a * b ^ 2 - b ^ 2 * a) *ᵥ x ≠ 0 := by
  constructor
  · funext i
    fin_cases i <;>
      norm_num [a, b, x, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
  · intro h
    have he := congrFun h 2
    norm_num [a, b, x, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three, pow_two] at he

end FamilyEigenvectorExamples

-- Evaluate the actual three-word Gram sum, including genuine conjugation.
namespace ComplexGramTest

open Matrix.FamilyEigenvector

private abbrev Index := {k : Fin 2 → Fin 2 // ∃ i, (k i).val ≠ 0}

private def e₁ : Index := ⟨![1, 0], ⟨0, by decide⟩⟩
private def e₂ : Index := ⟨![0, 1], ⟨1, by decide⟩⟩
private def e₁₂ : Index := ⟨![1, 1], ⟨0, by decide⟩⟩

private lemma index_cases : ∀ k : Index, k = e₁ ∨ k = e₂ ∨ k = e₁₂ := by decide

private lemma sum_three {R : Type*} [AddCommMonoid R] (f : Index → R) :
    ∑ k, f k = f e₁ + (f e₂ + f e₁₂) := by
  have hu : (Finset.univ : Finset Index) = {e₁, e₂, e₁₂} := by
    ext k
    simpa using index_cases k
  rw [hu, Finset.sum_insert (by decide : e₁ ∉ ({e₂, e₁₂} : Finset Index)),
    Finset.sum_insert (by decide : e₂ ∉ ({e₁₂} : Finset Index)), Finset.sum_singleton]

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def A : Mat := !![0, 1; 0, 0]
private def B : Mat := !![0, 0; Complex.I, 0]

-- The three words are A, B, A * B. The six off-diagonal terms contribute 4I.
example : gram ![A, B] = !![4, 0; 0, 4] := by
  classical
  simp only [gram, sum_three, word, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, e₁, e₂, e₁₂]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def]

end ComplexGramTest
