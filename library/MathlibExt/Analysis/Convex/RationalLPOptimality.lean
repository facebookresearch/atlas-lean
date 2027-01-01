/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPCertificate
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Existence of exact rational optimality certificates

For rational input data, the real inequality-form LP has an accepted zero-gap certificate
whenever its primal is feasible and bounded above. Real strong duality supplies a real point
of a joint rational polyhedron; rational feasibility supplies rational primal and dual vectors
in that same polyhedron. The last two inequalities encode equality of the objectives.

Together with the checker's soundness theorem `optimal_of_checks_zero`, this result certifies
optimality against every real competitor, not just rational ones. It gives no polynomial-time
procedure for finding a certificate.

## References

* For real LP duality, see S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §5.2.
* For rationality of basic solutions, see M. X. Goemans, *Linear Programming* (1994), §11.2,
  Theorem 15. Only rationality, not the denominator bound, is used here.
-/

public section

namespace MathlibExt.Analysis.Convex.RationalLPCertificate

open scoped Matrix

variable {m n : ℕ}

private def jointMatrix {K : Type*} [Zero K] [Neg K] (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (c : Fin n → K) : Matrix ((Fin m ⊕ Fin n) ⊕ Bool) (Fin n ⊕ Fin m) K :=
  Matrix.of (Sum.elim (Matrix.fromBlocks A 0 0 (-Aᵀ))
    (fun sign => if sign then Sum.elim c (-b) else Sum.elim (-c) b))

private def jointBound {K : Type*} [Zero K] [Neg K] (b : Fin m → K) (c : Fin n → K) :
    ((Fin m ⊕ Fin n) ⊕ Bool) → K := Sum.elim (Sum.elim b (-c)) 0

private theorem joint_iff {K : Type*} [Ring K] [PartialOrder K] [IsOrderedAddMonoid K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (c : Fin n → K)
    (x : Fin n → K) (y : Fin m → K) :
    jointMatrix A b c *ᵥ Sum.elim x y ≤ jointBound b c ↔
      A *ᵥ x ≤ b ∧ c ≤ Aᵀ *ᵥ y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have upper (i : Fin m) : (jointMatrix A b c *ᵥ Sum.elim x y) (.inl (.inl i)) =
      (A *ᵥ x) i := by
    simp [jointMatrix, Matrix.mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type]
  have lower (j : Fin n) : (jointMatrix A b c *ᵥ Sum.elim x y) (.inl (.inr j)) =
      -(Aᵀ *ᵥ y) j := by
    simp [jointMatrix, Matrix.mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type]
  have gap₁ : (jointMatrix A b c *ᵥ Sum.elim x y) (.inr true) = c ⬝ᵥ x - b ⬝ᵥ y := by
    simp [jointMatrix, Matrix.mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type, sub_eq_add_neg]
  have gap₂ : (jointMatrix A b c *ᵥ Sum.elim x y) (.inr false) = b ⬝ᵥ y - c ⬝ᵥ x := by
    simp [jointMatrix, Matrix.mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type,
      sub_eq_add_neg, add_comm]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, le_antisymm ?_ ?_⟩
    · simpa only [upper, jointBound, Sum.elim_inl] using h (.inl (.inl i))
    · simpa [lower, jointBound] using h (.inl (.inr j))
    · simpa [gap₁, jointBound] using h (.inr true)
    · simpa [gap₂, jointBound] using h (.inr false)
  · rintro ⟨hp, hd, he⟩ (i | sign)
    · cases i with
      | inl i => simpa [upper, jointBound] using hp i
      | inr j => simpa [lower, jointBound] using hd j
    · cases sign <;> simp [gap₁, gap₂, jointBound, he]

private theorem cast_jointMatrix (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ) :
    (jointMatrix A b c).map ((↑) : ℚ → ℝ) =
      jointMatrix (A.map (↑)) (fun i => (b i : ℝ)) (fun j => (c j : ℝ)) := by
  ext (i | sign) (j | k)
  · cases i <;> simp [jointMatrix, Sum.elim, Matrix.map_apply]
  · cases i <;> simp [jointMatrix, Sum.elim, Matrix.map_apply]
  · cases sign <;> simp [jointMatrix, Sum.elim, Matrix.map_apply]
  · cases sign <;> simp [jointMatrix, Sum.elim, Matrix.map_apply]

/-- For rational matrix, supply and objective data, real primal feasibility and an upper
bound on all real feasible values imply existence of exact rational primal and dual
certificates accepted by `checksLPGap` at budget zero. -/
theorem exists_checksLPGap_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hfeas : ∃ x : Fin n → ℝ, 0 ≤ x ∧ (A.map (↑)) *ᵥ x ≤ fun i => (b i : ℝ))
    (hbdd : ∃ B : ℝ, ∀ x : Fin n → ℝ, 0 ≤ x →
      (A.map (↑)) *ᵥ x ≤ (fun i => (b i : ℝ)) → (fun j => (c j : ℝ)) ⬝ᵥ x ≤ B) :
    ∃ x : Fin n → ℚ, ∃ y : Fin m → ℚ, checksLPGap m n A b c x y 0 = true := by
  obtain ⟨x, y, hx, hp, hy, hd, heq⟩ := LPDuality.strong_linear_programming_duality
    (A.map (↑)) (fun i => (b i : ℝ)) (fun j => (c j : ℝ)) hfeas hbdd
  have hz : 0 ≤ Sum.elim x y := by
    rintro (i | j)
    · exact hx i
    · exact hy j
  have hb : (fun k => (jointBound (K := ℚ) b c k : ℝ)) =
      jointBound (fun i => (b i : ℝ)) (fun j => (c j : ℝ)) := by
    funext k
    rcases k with (i | j) | s <;> simp [jointBound]
  have hj : ((jointMatrix A b c).map (↑)) *ᵥ Sum.elim x y ≤
      fun i => (jointBound (K := ℚ) b c i : ℝ) := by
    rw [cast_jointMatrix, hb]
    exact (joint_iff _ _ _ x y).mpr ⟨hp, hd, heq⟩
  obtain ⟨z, hz', hj'⟩ := LPBasic.exists_rat_nonneg_mulVec_le (jointMatrix A b c)
    (jointBound (K := ℚ) b c) hz hj
  have heta : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (i | j) <;> rfl
  have hp' := (joint_iff A b c (z ∘ Sum.inl) (z ∘ Sum.inr)).mp (heta ▸ hj')
  exact ⟨z ∘ Sum.inl, z ∘ Sum.inr, (checksLPGap_eq_true_iff ..).mpr
    ⟨fun i => hz' (.inl i), hp'.1, fun j => hz' (.inr j), hp'.2.1,
      sub_nonneg.mpr hp'.2.2.le, sub_nonpos.mpr hp'.2.2.ge⟩⟩

end MathlibExt.Analysis.Convex.RationalLPCertificate
