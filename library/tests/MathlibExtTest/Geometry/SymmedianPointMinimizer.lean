/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SymmedianPointMinimizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the strict symmedian minimum

For the nondegenerate complex triangle with vertices `0`, `1`, and `Complex.I`, these tests
check uniqueness of the global minimum, all three symmedians, and strict comparison with a
point whose real coordinate exceeds `1`, outside the triangle.

`MathlibExtTest.Geometry.SymmedianPointMinimizer.right_triangle` verifies affine independence;
`MathlibExtTest.Geometry.SymmedianPointMinimizer.objective` and
`MathlibExtTest.Geometry.SymmedianPointMinimizer.onSymmedian` abbreviate the tested properties
of `MathlibExt.Geometry.SymmedianPointMinimizerWanted.symmedianPointMinimizer_wanted`.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495.
-/

namespace MathlibExtTest.Geometry.SymmedianPointMinimizer

private lemma right_triangle : AffineIndependent ℝ ![(0 : ℂ), 1, Complex.I] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  have h := Complex.orthonormalBasisOneI.toBasis.linearIndependent
  let e : {j : Fin 3 // j ≠ 0} → Fin 2 := fun j ↦ j.val.pred j.property
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    have hi := Fin.succ_pred i.val i.property
    have hj := Fin.succ_pred j.val j.property
    rw [← hi, ← hj]
    exact congrArg Fin.succ hij
  have hf : (fun j : {j : Fin 3 // j ≠ 0} ↦
      (![0, 1, Complex.I] : Fin 3 → ℂ) j.val -ᵥ (0 : ℂ)) =
      fun j ↦ Complex.orthonormalBasisOneI (e j) := by
    funext j
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact False.elim (hj rfl)
    · simp [e, Complex.coe_orthonormalBasisOneI]
    · simp [e, Complex.coe_orthonormalBasisOneI]
  change LinearIndependent ℝ (fun j : {j : Fin 3 // j ≠ 0} ↦
    (![0, 1, Complex.I] : Fin 3 → ℂ) j.val -ᵥ (0 : ℂ))
  rw [hf]
  exact h.comp e he

private noncomputable def objective (X : ℂ) : ℝ :=
  Metric.infDist X (affineSpan ℝ ({1, Complex.I} : Set ℂ) : Set ℂ) ^ 2 +
  Metric.infDist X (affineSpan ℝ ({Complex.I, 0} : Set ℂ) : Set ℂ) ^ 2 +
  Metric.infDist X (affineSpan ℝ ({0, 1} : Set ℂ) : Set ℂ) ^ 2

private def onSymmedian (K X Y Z : ℂ) : Prop :=
  ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
    (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
    ((Y -ᵥ X) + (Z -ᵥ X))

example : ∃ K : ℂ, (∀ X, objective K ≤ objective X) ∧
    (∀ M, (∀ X, objective M ≤ objective X) → M = K) ∧
    (∃ Z : ℂ, 1 < Z.re ∧ objective K < objective Z) ∧
    onSymmedian K 0 1 Complex.I ∧ onSymmedian K 1 Complex.I 0 ∧
    onSymmedian K Complex.I 0 1 := by
  have hdim : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis
  obtain ⟨K, hmin, hA, hB, hC⟩ :=
    MathlibExt.Geometry.SymmedianPointMinimizerWanted.symmedianPointMinimizer_wanted
      hdim (0 : ℂ) 1 Complex.I right_triangle
  change ∀ X, X ≠ K → objective K < objective X at hmin
  refine ⟨K, ?_, ?_, ?_, hA, hB, hC⟩
  · intro X
    by_cases hX : X = K
    · rw [hX]
    · exact (hmin X hX).le
  · intro M hM
    by_contra hne
    exact (not_lt_of_ge (hM K)) (hmin M hne)
  · let Z : ℂ := ⟨K.re ^ 2 + 2, K.im⟩
    have hZ : Z ≠ K := by
      intro heq
      have hre := congrArg Complex.re heq
      change K.re ^ 2 + 2 = K.re at hre
      nlinarith [sq_nonneg (K.re - 1 / 2)]
    refine ⟨Z, ?_, hmin Z hZ⟩
    change 1 < K.re ^ 2 + 2
    nlinarith [sq_nonneg K.re]

end MathlibExtTest.Geometry.SymmedianPointMinimizer
