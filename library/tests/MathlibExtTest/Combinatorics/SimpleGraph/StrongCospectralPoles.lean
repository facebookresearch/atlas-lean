/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.StrongCospectralPoles
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

namespace StrongCospectralPolesTest
open Matrix Polynomial SimpleGraph Finset
open scoped Polynomial Matrix

private abbrev P := pathGraph 3

private abbrev K : SimpleGraph (Fin 3) := ⊤

private abbrev endpoints : Finset (Fin 3) := {0, 2}

private noncomputable abbrev polyMap : ℝ[X] →+* RatFunc ℝ := algebraMap _ _

private noncomputable abbrev deleted (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (s : Finset (Fin 3)) := ((G.induce {i : Fin 3 | i ∉ s}).adjMatrix ℝ).charpoly

private noncomputable abbrev ratio (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :=
  polyMap (deleted G endpoints) / polyMap (G.adjMatrix ℝ).charpoly

private lemma single (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (i : Fin 3) :
    deleted G {i} = ((G.adjMatrix ℝ).submatrix i.succAbove i.succAbove).charpoly := by
  let e := (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight (fun j ↦ not_congr (show j =
    i ↔ j ∈ ({i}:Finset _) from mem_singleton.symm)))
  exact (Matrix.charpoly_reindex e.symm ((G.induce {v | v ∉ ({i}:Finset _)}).adjMatrix ℝ)).symm

private lemma both (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : deleted G endpoints = X := by
  let W := {v : Fin 3 // v ∉ endpoints}
  have only (i : W) : i.val = 1 := by
    obtain ⟨v, h⟩ := i; exact (show ∀ i : Fin 3, i ∉ endpoints → i = 1 by decide) v h
  have e : W ≃ Fin 1 := {toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨1, by decide⟩,
                           left_inv := fun i ↦ Subtype.ext (only i).symm,
                             right_inv := fun i ↦ Subsingleton.elim ..}
  let M := (G.induce {x : Fin 3 | x ∉ endpoints}).adjMatrix ℝ
  have z : reindex e e M = 0 := by
    ext i j; have h : i = j := Subsingleton.elim ..; subst j
    simp [M, reindex_apply, submatrix_apply]
  change M.charpoly = X; rw [← charpoly_reindex e M, z]; simp

private def pathM : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private def triM : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

private lemma pathAdj : P.adjMatrix ℝ = pathM := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, pathM, adjMatrix_apply, pathGraph_adj]

private lemma triAdj : K.adjMatrix ℝ = triM := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, triM, adjMatrix_apply]

private lemma pathPoly : (P.adjMatrix ℝ).charpoly = X * (X ^ 2 - 2) := by
  rw [pathAdj, charpoly, det_fin_three]
  norm_num [charmatrix_apply_eq, charmatrix_apply_ne, pathM]; ring

private lemma triPoly : (K.adjMatrix ℝ).charpoly = (X - 2) * (X + 1) ^ 2 := by
  rw [triAdj, charpoly, det_fin_three]; norm_num [charmatrix_apply_eq, charmatrix_apply_ne, triM]
  ring

private lemma singles (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (mat : G.adjMatrix ℝ = pathM ∨ G.adjMatrix ℝ = triM) :
    deleted G {0} = X ^ 2 - 1 ∧ deleted G {2} = X ^ 2 - 1 := by
  constructor <;> rw [single] <;> rcases mat with e | e <;> rw [e, charpoly, det_fin_two] <;>
    norm_num [pathM, triM, Fin.succAbove, submatrix_apply] <;> ring

private lemma reduced {a b : ℝ[X]} (cop : IsCoprime b a) (mon : b.Monic) :
    (polyMap a / polyMap b).denom = b := by
  let q := polyMap a / polyMap b
  apply eq_of_monic_of_associated q.monic_denom mon
  apply associated_of_dvd_dvd (RatFunc.denom_div_dvd a b)
  apply cop.dvd_of_dvd_mul_left
  rw [← (RatFunc.num_mul_eq_mul_denom_iff (x:=q) mon.ne_zero).mpr rfl]; exact dvd_mul_left ..

private lemma pathDen : (ratio P).denom = X ^ 2 - 2 := by
  change (polyMap (deleted P endpoints) / polyMap _).denom = _
  rw [both, pathPoly, map_mul]
  have hx : polyMap X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have cancel : polyMap X / (polyMap X * polyMap (X ^ 2 - 2)) =
      polyMap 1 / polyMap (X ^ 2 - 2) := by
    rw [map_one]; field_simp
  rw [cancel]
  apply reduced (isCoprime_one_right)
  exact monic_X_pow_sub_C (2 : ℝ) (by decide)

private lemma triDen : (ratio K).denom = (X - 2) * (X + 1) ^ 2 := by
  change (polyMap (deleted K endpoints) / polyMap _).denom = _; rw [both, triPoly]
  apply reduced
  · refine ⟨C (-(1 / 2 : ℝ)), C (1 / 2 : ℝ) * (X ^ 2 - 3), ?_⟩
    apply Polynomial.funext; intro x; simp; ring
  · exact (monic_X_sub_C (2 : ℝ)).mul ((monic_X_add_C (1 : ℝ)).pow _)

-- The two path endpoints have the same single deletions; the common X genuinely cancels.
example : P.StronglyCospectral 0 2 := by
  apply (stronglyCospectral_iff_deletions P 0 2 (by decide)).mpr
  obtain ⟨h0, h2⟩ := singles P (Or.inl pathAdj); refine ⟨h0.trans h2.symm, ?_⟩
  change Squarefree (ratio P).denom; rw [pathDen]
  exact (separable_X_pow_sub_C (2 : ℝ) (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)).squarefree

-- The triangle has the same single-deletion polynomials, but a double pole at -1.
example : deleted K {0} = deleted K {2} ∧ ¬ K.StronglyCospectral 0 2 := by
  obtain ⟨h0, h2⟩ := singles K (Or.inr triAdj); refine ⟨h0.trans h2.symm, ?_⟩
  intro h; have sf := ((stronglyCospectral_iff_deletions K 0 2 (by decide)).mp h).2
  change Squarefree (ratio K).denom at sf; rw [triDen] at sf
  have hu : IsUnit (X + 1 : ℝ[X]) := sf _ (by rw [← sq]; apply dvd_mul_left)
  have irr := irreducible_X_sub_C (-1 : ℝ); exact irr.not_isUnit (by simpa using hu)

end StrongCospectralPolesTest
