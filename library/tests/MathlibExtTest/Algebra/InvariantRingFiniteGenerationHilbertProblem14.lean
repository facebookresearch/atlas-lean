/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.InvariantRingFiniteGenerationHilbertProblem14

/-!
# Tests for finite generation of rings of invariants

Extract from the refutation a linear algebraic group whose ring of invariants is not finitely
generated, and check the definitions on the trivial group and on scalar matrices.
-/

open MvPolynomial MathlibExt.Algebra.InvariantRingFiniteGenerationHilbertProblem14Wanted

example : ∃ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), IsAlgebraic G ∧ ¬ InvariantsFG G := by
  simpa only [invariantRingsFinitelyGenerated, not_forall, exists_prop] using
    invariantRingsFinitelyGenerated_refuted

-- The substitution given by `g` is `f(x) ↦ f(g x)`.
example {n : ℕ} (g : GL (Fin n) ℂ) (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval x (linearSubst g f) = eval ((g : Matrix (Fin n) (Fin n) ℂ).mulVec x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linearSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [linearSubst, Matrix.mulVec, dotProduct]

example (n : ℕ) : IsAlgebraic (⊤ : Subgroup (GL (Fin n) ℂ)) := ⟨∅, by simp⟩

-- The trivial group is defined by the equations `gᵢⱼ = δᵢⱼ`, and the variables generate its
-- invariants.
example (n : ℕ) : IsAlgebraic (⊥ : Subgroup (GL (Fin n) ℂ)) := by
  refine ⟨Set.range fun ij : Fin n × Fin n =>
    X ij - C ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2), fun g => ⟨?_, fun h => ?_⟩⟩
  · rintro hg _ ⟨ij, rfl⟩
    rw [Subgroup.mem_bot.1 hg]
    simp
  · refine Subgroup.mem_bot.2 (Units.ext (Matrix.ext fun i j => ?_))
    have hij := h _ ⟨(i, j), rfl⟩
    rwa [map_sub, eval_X, eval_C, sub_eq_zero] at hij

example (n : ℕ) : InvariantsFG (⊥ : Subgroup (GL (Fin n) ℂ)) := by
  classical
  refine ⟨Finset.univ.image X, fun f _ g hg => ?_, fun f _ => ?_⟩
  · rw [Subgroup.mem_bot.1 hg]
    have h : linearSubst (1 : GL (Fin n) ℂ) = AlgHom.id ℂ _ := by
      ext i : 1
      simp [linearSubst, Matrix.one_apply]
    rw [h, AlgHom.id_apply]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, adjoin_range_X]
    exact Algebra.mem_top

-- The variable of `ℂ[x₀]` is not invariant under doubling.
example : ¬ IsInvariant (⊤ : Subgroup (GL (Fin 1) ℂ)) (X 0) := fun h => by
  have h2 := h (Matrix.GeneralLinearGroup.mkOfDetNeZero !![2] (by simp)) (Subgroup.mem_top _)
  have h3 := congrArg (eval fun _ => (1 : ℂ)) h2
  simp [linearSubst, Matrix.GeneralLinearGroup.mkOfDetNeZero] at h3
