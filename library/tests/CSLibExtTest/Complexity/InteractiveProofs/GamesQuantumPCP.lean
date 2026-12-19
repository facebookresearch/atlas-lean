/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.InteractiveProofs.GamesQuantumPCP
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! # Tests for the prover-efficient games model -/

namespace Cslib.Complexity.Classes.EntangledGame

open scoped BigOperators Matrix

-- A one-bit readout reports just the low bit, even when the high bit is set.
example : ((answerPOVM (w := 2) 1 1).mats 1).mat 3 3 = 1 ∧
    ((answerPOVM (w := 2) 1 1).mats 1).mat 2 2 = 0 := by
  simp only [answerPOVM, HermitianMat.conj_apply_mat, star_one, OneMemClass.coe_one,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, HermitianMat.diagonal_mat,
    Matrix.diagonal_apply_eq]
  norm_num

-- The honest strategy space includes two provers doing nothing to two copies of a qubit.
private noncomputable def idle : HonestProvers 2 1 where
  witness := 1
  copies := 1 + 1
  width := Polynomial.X + 1
  size := 0
  copies_pos := by simp
  fits := by intro n; simp; omega
  output_fits := by simp
  setup _ := []
  play _ _ := []
  setup_poly := isPolyTime_const _
  play_poly _ := isPolyTime_const _
  setup_size := by simp
  play_size := by simp
  setup_valid := by simp
  play_valid := by simp

example (x : List Bool) (ψ : Fin (2 ^ idle.witness.eval x.length) → ℂ) (h : sqNorm ψ = 1) :
    sqNorm (idle.sharedState x ψ) = 1 := idle.sqNorm_sharedState x ψ h

private noncomputable def constantVerifier (k a : ℕ) (accept : Bool) : Verifier k where
  coins := 1
  questionFactor := 0
  answerBits := a
  ask _ _ := []
  grade _ := accept
  ask_poly _ := isPolyTime_const _
  grade_poly := isPolyTime_const _
  short := by simp

-- Even an unrestricted strategy has zero acceptance against an always-rejecting verifier.
example {k w a : ℕ} (x : List Bool) (φ : Fin (2 ^ (k * w)) → ℂ)
    (M : Fin k → List Bool → POVM (Fin (2 ^ a)) (Fin (2 ^ w))) :
    (constantVerifier k a false).score x φ M = 0 := by
  simp [Verifier.score, constantVerifier]

-- Summing over all answers and averaging over the tape preserves the full unit mass,
-- including when the provers start entangled or the answer length is zero.
example {k w a : ℕ} (x : List Bool) (φ : Fin (2 ^ (k * w)) → ℂ) (hφ : sqNorm φ = 1)
    (M : Fin k → List Bool → POVM (Fin (2 ^ a)) (Fin (2 ^ w))) :
    (constantVerifier k a true).score x φ M = 1 := by
  let E (b : Fin k → Fin (2 ^ a)) := QMA.blockOp fun i => ((M i []).mats (b i)).mat
  have hs : ∑ b, E b = 1 := by
    ext s t
    rw [Matrix.sum_apply]
    let f := fun i b => ((M i []).mats b).mat (QMA.blockDigit k w i s) (QMA.blockDigit k w i t)
    have hf (i : Fin k) : ∑ b, f i b =
        (1 : Matrix (Fin (2 ^ w)) _ ℂ) (QMA.blockDigit k w i s) (QMA.blockDigit k w i t) := by
      unfold f
      rw [← Matrix.sum_apply, ← HermitianMat.mat_finset_sum, POVM.normalized, HermitianMat.mat_one]
    change (∑ b : Fin k → Fin (2 ^ a), ∏ i, f i (b i)) = _
    rw [← Fintype.prod_sum f]
    simp only [hf, Matrix.one_apply, Fintype.prod_boole, ← QMA.blockEquiv_symm_apply]
    simp [← funext_iff]
  change (𝔼 _ : Fin ((1 : Polynomial ℕ).eval x.length) → Bool,
    ∑ b, (star φ ⬝ᵥ (E b *ᵥ φ)).re) = 1
  rw [Fintype.expect_const, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hs,
    Matrix.one_mulVec, ← QMA.sqNorm_eq_re_star_dotProduct, hφ]

-- Soundness covers the actual honest strategy on *any* unit witness. In particular the
-- quantifier over witnesses in completeness characterizes membership in the total language.
example (h : GamesQuantumPCPConjecture) (L : Set (List Bool)) (hL : QMA.QMAPromise L Lᶜ) :
    ∃ (k : ℕ) (V : Verifier k) (P : HonestProvers k V.answerBits),
      ∀ x, x ∈ L ↔ ∃ ψ : Fin (2 ^ P.witness.eval x.length) → ℂ, sqNorm ψ = 1 ∧
        2 / 3 ≤ V.score x (P.sharedState x ψ) (P.measurement x) := by
  obtain ⟨k, -, V, P, yes, no⟩ := h L hL
  refine ⟨k, V, P, fun x => ⟨yes x, ?_⟩⟩
  rintro ⟨ψ, hψ, hp⟩
  by_contra hx
  have hs := no x hx _ _ (P.sqNorm_sharedState x ψ hψ) (P.measurement x)
  exact (by norm_num : ¬(2 / 3 : ℝ) ≤ 1 / 3) (hp.trans hs)

end Cslib.Complexity.Classes.EntangledGame
