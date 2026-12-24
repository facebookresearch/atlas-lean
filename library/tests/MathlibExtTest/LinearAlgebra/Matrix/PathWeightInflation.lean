/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PathWeightInflation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Strict path-weight inflation on a triangle

For the edge from `0` to `1`, conditioning on the third vertex changes its
weight from `-1/11` to `-1/15`. The covariance minor ratio is `15/11`.
-/

open Matrix SimpleGraph Finset

namespace PathInflationTests

private abbrev R {V : Type*} (M : Matrix V V ℝ) (T : Finset V) : Matrix T T ℝ :=
  M.submatrix Subtype.val Subtype.val

private noncomputable abbrev minor {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (T : Finset V) : ℝ :=
  (R M T).det

namespace Triangle

/- The precision matrix on the three vertices. -/
private def K : Matrix (Fin 3) (Fin 3) ℝ := !![4, 1, 1; 1, 4, 2; 1, 2, 4]

/- The one-edge path, rather than the other path via `2`. -/
private def path : (completeGraph (Fin 3)).Path 0 1 :=
  let h : (completeGraph (Fin 3)).Adj 0 1 := by decide
  ⟨h.toWalk, h.isPath_toWalk⟩

/- The two vertices retained when conditioning on vertex `2`. -/
private def A : Finset (Fin 3) := {0, 1}

private theorem support_path : path.val.support.toFinset = A := by decide

private theorem compl_A : Aᶜ = {2} := by decide

private theorem edgeCoefficient :
    (-1 : ℝ) ^ path.val.length * (path.val.darts.map fun e ↦ K e.fst e.snd).prod = -1 := by
  change (-1 : ℝ) ^ 1 * (1 * 1) = -1
  norm_num

private theorem precision_posDef : K.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    simp [dotProduct, mulVec, Fin.sum_univ_three, K]
    have hs₁ := sq_nonneg (x 0 + x 1)
    have hs₂ := sq_nonneg (x 0 + x 2)
    have hs₃ := sq_nonneg (x 1 + x 2)
    have hsum : 0 < ∑ j, (x j) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
    rw [Fin.sum_univ_three] at hsum
    nlinarith [sq_nonneg (x 0)]

private theorem det_K : K.det = 44 := by norm_num [K, Matrix.det_fin_three]

private theorem minor_pair (M : Matrix (Fin 3) (Fin 3) ℝ) :
    minor M A = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  let f : Fin 2 → A := fun i ↦ ⟨i.castSucc, by fin_cases i <;> decide⟩
  let e := Equiv.ofBijective f (by decide : Function.Bijective f)
  rw [minor, ← Matrix.det_submatrix_equiv_self e (R M A), Matrix.det_fin_two]
  rfl

private theorem minor_single (M : Matrix (Fin 3) (Fin 3) ℝ) :
    minor M Aᶜ = M 2 2 := by
  rw [compl_A]
  let f : Fin 1 → ({2} : Finset (Fin 3)) := fun _ ↦ ⟨2, by decide⟩
  let e := Equiv.ofBijective f (by decide : Function.Bijective f)
  rw [minor, ← Matrix.det_submatrix_equiv_self e (R M {2}), Matrix.det_unique]
  rfl

private theorem det_retained : minor K A = 15 := by norm_num [minor_pair, K]

private theorem det_complement : minor K Aᶜ = 4 := minor_single K

/- An independently checked inverse. Multiplication by `K` gives the identity. -/
private theorem inv_K : K⁻¹ =
    !![12 / 44, -2 / 44, -2 / 44; -2 / 44, 15 / 44, -7 / 44; -2 / 44, -7 / 44, 15 / 44] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, K, Matrix.one_apply]

private theorem cov_minor_retained : minor K⁻¹ A = 1 / 11 := by
  rw [minor_pair, inv_K]
  norm_num

private theorem cov_minor_complement : minor K⁻¹ Aᶜ = 15 / 44 := by
  rw [minor_single, inv_K]
  norm_num

private theorem minor_full (M : Matrix (Fin 3) (Fin 3) ℝ) : minor M univ = M.det := by
  let e : (↑(univ : Finset (Fin 3))) ≃ Fin 3 :=
    ⟨Subtype.val, fun i ↦ ⟨i, mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Matrix.det_submatrix_equiv_self e M

private theorem cov_minor_union : minor K⁻¹ (A ∪ Aᶜ) = 1 / 44 := by
  rw [show A ∪ Aᶜ = univ by decide, minor_full, Matrix.det_nonsing_inv, det_K]
  norm_num [Ring.inverse_eq_inv]

/- The full and conditioned path weights, and the strict inflation in their magnitudes. -/
private theorem strict_inflation :
    let P := path.val.support.toFinset
    let c := (-1 : ℝ) ^ path.val.length * (path.val.darts.map fun e ↦ K e.fst e.snd).prod
    let full := c * minor K Pᶜ / K.det
    let part := c * minor K (A \ P) / minor K A
    let F := minor K⁻¹ P * minor K⁻¹ Aᶜ / minor K⁻¹ (P ∪ Aᶜ)
    full = -1 / 11 ∧ part = -1 / 15 ∧ F = 15 / 11 ∧ 1 < F ∧
      full = part * F ∧ |part| < |full| := by
  dsimp only
  rw [support_path, edgeCoefficient, show A \ A = ∅ by decide, det_K, det_retained,
    det_complement, cov_minor_retained, cov_minor_complement, cov_minor_union]
  have h : minor K ∅ = 1 := Matrix.det_isEmpty
  rw [h]
  norm_num

/- On the same path, retaining all three vertices leaves the weight unchanged. -/
private theorem equality_without_conditioning :
    let P := path.val.support.toFinset
    let U : Finset (Fin 3) := univ
    let c := (-1 : ℝ) ^ path.val.length * (path.val.darts.map fun e ↦ K e.fst e.snd).prod
    let full := c * minor K Pᶜ / K.det
    let part := c * minor K (U \ P) / minor K U
    let F := minor K⁻¹ P * minor K⁻¹ Uᶜ / minor K⁻¹ (P ∪ Uᶜ)
    full = -1 / 11 ∧ part = full ∧ F = 1 := by
  dsimp only
  rw [support_path, edgeCoefficient, show univ \ A = Aᶜ by decide,
    show (univ : Finset (Fin 3))ᶜ = ∅ by decide, union_empty, minor_full, det_K,
    det_complement, cov_minor_retained, show minor K⁻¹ ∅ = 1 from Matrix.det_isEmpty]
  norm_num

-- The general multiplicative identity specializes to the same three independently computed numbers.
example : (-1 / 11 : ℝ) = (-1 / 15) * (15 / 11) := by
  have hp : path.val.support.toFinset ⊆ A := support_path.le
  have h := (precision_posDef.pathWeight_inflation path A hp).1
  change _ * minor K _ / K.det = _ * minor K _ / minor K A *
    (minor K⁻¹ _ * minor K⁻¹ Aᶜ / minor K⁻¹ _) at h
  rw [support_path, edgeCoefficient, show A \ A = ∅ by decide, det_complement, det_K,
    det_retained, cov_minor_retained, cov_minor_complement, cov_minor_union,
    show minor K ∅ = 1 from Matrix.det_isEmpty] at h
  convert h using 1 <;> norm_num

end Triangle
end PathInflationTests
