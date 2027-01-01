/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ConservedPoolReducedJacobian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for the conserved-pool reduced Jacobian

One stoichiometric direction and a single conserved sum give a counterexample to
sufficiency of the rank condition. At rank zero the stacked matrix has full column rank.
-/

namespace DomainsTest.Biology.Dynamics.ConservedPoolReducedJacobian

open Matrix MathlibExt.Biology.Dynamics.SystemsBiology WantedExt.Biology.ReducedCoordinatesWanted

#print axioms conservedPoolReducedJacobian
#print axioms conservedPoolReducedJacobian_spec

private theorem poolExamplePresentation :
    IsConservedPoolPresentation (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) !![1; -1] !![1, 1] := by
  refine ⟨?_, (Matrix.range_mulVecLin _).symm, ?_, ?_⟩
  · apply linearIndependent_unique_iff.mpr
    intro h
    exact one_ne_zero (α := ℝ) (congrFun h 0)
  · apply linearIndependent_unique_iff.mpr
    intro h
    exact one_ne_zero (α := ℝ) (congrFun h 0)
  · rw [Set.range_unique]
    ext x
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i
      simp [Matrix.row, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hx
      have he : x 0 = x 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero]
          using congrFun hx 0
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.row, he]

-- The rate law is the conserved sum itself, evaluated at enzyme level one.
example :
    let N : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let f : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x => x 0 + x 1
    let E := LinearMap.toMatrix' (fderiv ℝ (flux f 1) 0).toLinearMap
    let J := conservedPoolReducedJacobian 1 N f 1 0
    E = !![1, 1] ∧ N.rank = 1 ∧ (N * E).rank = 1 ∧ J = 0 ∧ ¬ IsUnit J ∧
      ¬ Set.BijOn (N * E).mulVec (LinearMap.range N.mulVecLin) (LinearMap.range N.mulVecLin) ∧
      (fromRows (N * E) !![1, 1]).rank ≠ 2 := by
  intro N f E J
  have hN : N.rank = 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp poolExamplePresentation.1).symm
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)).add
    (hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Fin 2 → ℝ))
  obtain ⟨he, hj, _, _, hb, hs, _⟩ := conservedPoolReducedJacobian_spec N N !![1, 1] 1
    hN (by decide) poolExamplePresentation (Matrix.mul_one N).symm f 1 0
    (fun _ => hd.differentiableAt)
  have hE : E = !![1, 1] := by
    ext i m
    refine (he i m).trans ?_
    rw [show fderiv ℝ (f i) 0 = _ from hd.fderiv]
    fin_cases i
    fin_cases m <;> simp
  have hJ : J = 0 := by
    change J = 1 * E * N at hj
    rw [hj, hE, Matrix.one_mul]
    ext i j
    fin_cases i
    fin_cases j
    simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hn : ¬ IsUnit J := by simp [hJ]
  refine ⟨hE, hN, ?_, hJ, hn, mt hb.mpr hn, mt hs.mpr hn⟩
  refine le_antisymm ((Matrix.rank_mul_le_left N E).trans hN.le) ?_
  have hr := Matrix.rank_mul_ge N E
  have hL : E.rank = 1 := hE.symm ▸ poolExamplePresentation.2.2.1.rank_matrix
  rw [hL, hN, Fintype.card_fin] at hr
  omega

example (f : Fin 1 → (Fin 2 → ℝ) → ℝ) (e : Fin 1 → ℝ) (s : Fin 2 → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) :
    let N : Matrix (Fin 2) (Fin 1) ℝ := 0
    let E := LinearMap.toMatrix' (fderiv ℝ (flux f e) s).toLinearMap
    (fromRows (N * E) (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 2 := by
  intro N E
  have hpres : IsConservedPoolPresentation N (0 : Matrix (Fin 2) (Fin 0) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨linearIndependent_empty_type, ?_, Matrix.linearIndependent_rows_of_isUnit isUnit_one, ?_⟩
    · simp [N]
    · rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
      simp [N]
  obtain ⟨_, _, _, _, _, hstack, _⟩ := conservedPoolReducedJacobian_spec N 0 1 0
    (by simp [N]) (by decide) hpres (by simp [N]) f e s hf
  apply hstack.mp
  rw [Subsingleton.elim (conservedPoolReducedJacobian _ _ _ _ _) 1]
  exact isUnit_one

end DomainsTest.Biology.Dynamics.ConservedPoolReducedJacobian
