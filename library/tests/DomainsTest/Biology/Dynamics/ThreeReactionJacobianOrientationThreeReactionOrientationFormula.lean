/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ThreeReactionJacobianOrientationThreeReactionOrientationFormula

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the three-reaction orientation formula

The two networks have the same source triangle. Exchanging two reaction vectors changes the
determinant at the all-ones equilibrium from one to minus one. A third example embeds the
stoichiometric plane in three species and uses all three pairs of rows.
-/

namespace DomainsTest.Biology.Dynamics
namespace ThreeReactionJacobianOrientationThreeReactionOrientationFormula

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ThreeReactionJacobianOrientationWanted
open scoped Matrix

private def network (reversed : Bool) : ReactionNetwork (Fin 2) (Fin 3) where
  src := ![![1, 1], ![2, 1], ![1, 2]]
  prod := if reversed then ![![2, 1], ![1, 0], ![1, 3]] else ![![2, 1], ![2, 2], ![0, 1]]

private def normal (b : Bool) : Fin 3 → ℝ := fun _ => if b then -1 else 1

private theorem full_rank (b : Bool) :
    Module.finrank ℝ (network b).stoichiometricSubspace = 2 := by
  let S := (network b).stoichiometricSubspace
  have cols (j : Fin 3) : (fun i => stoichMatrix (network b) i j) ∈ S :=
    Submodule.subset_span ⟨j, rfl⟩
  have first : (![1, 0] : Fin 2 → ℝ) ∈ S := by
    convert cols 0 using 1
    funext i
    cases b <;> fin_cases i <;> norm_num [network, stoichMatrix]
  have second : (![0, 1] : Fin 2 → ℝ) ∈ S := by
    convert cols (if b then 2 else 1) using 1
    funext i
    cases b <;> fin_cases i <;> norm_num [network, stoichMatrix]
  have top : S = ⊤ := by
    apply top_unique
    intro v _
    have he : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      funext i
      fin_cases i <;> simp
    rw [he]
    exact S.add_mem (S.smul_mem _ first) (S.smul_mem _ second)
  change Module.finrank ℝ S = 2
  rw [top]
  simp

private theorem normal_eq (b : Bool) :
    normal b = crossProduct (fun j => stoichMatrix (network b) 0 j)
      (fun j => stoichMatrix (network b) 1 j) := by
  funext j
  cases b <;> fin_cases j <;> norm_num [normal, crossProduct, stoichMatrix, network]

private theorem normal_sign (b : Bool) :
    (∀ j, 0 < normal b j) ∨ ∀ j, normal b j < 0 := by cases b <;> norm_num [normal]

private theorem kernel (b : Bool) :
    LinearMap.ker (stoichMatrix (network b)).mulVecLin = Submodule.span ℝ {normal b} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    refine ⟨if b then -v 0 else v 0, ?_⟩
    funext j
    cases b <;> fin_cases j <;>
      norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        stoichMatrix, network, normal] at h0 h1 ⊢ <;> linarith
  · rintro ⟨c, rfl⟩
    funext i
    cases b <;> fin_cases i <;>
      norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        stoichMatrix, network, normal]

example (b : Bool) :
    LinearMap.det (fderiv ℝ ((network b).massActionField 1) 1).toLinearMap =
      if b then -1 else 1 := by
  have hd := (threeReaction_orientationFormula.2 (network b) (normal b) 1
    (full_rank b) (normal_eq b) (normal_sign b) (kernel b) (by simp)).1
    1 (if b then -1 else 1) (by simp) (by cases b <;> norm_num)
    (by cases b <;> simp [normal])
  have hdiff : DifferentiableAt ℝ ((network b).massActionField 1) 1 := by
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun x : Fin 2 → ℝ => ∑ j, (1 : ℝ) *
      (∏ k, x k ^ (network b).src j k) * stoichMatrix (network b) i j) 1
    fun_prop
  rw [hd hdiff]
  cases b <;> norm_num [normal, network, oneDotCross, crossProduct, Fin.sum_univ_three]

example : ¬ HasNonnegPeriodicOrbit ((network true).massActionField 1) := by
  apply ((threeReaction_orientationFormula.2 (network true) (normal true) 1
    (full_rank true) (normal_eq true) (normal_sign true) (kernel true) (by simp)).2.2.2 ?_).2
  norm_num [OppositeOrientation, triangleDet, Matrix.det_fin_two, network, stoichMatrix]

private def threeSpecies : ReactionNetwork (Fin 3) (Fin 3) where
  src := ![![1, 1, 2], ![2, 1, 3], ![1, 2, 4]]
  prod := ![![2, 1, 3], ![2, 2, 4], ![0, 1, 2]]

private def embedding : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

private theorem subspace_eq : threeSpecies.stoichiometricSubspace = embedding.mulVecLin.range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨![stoichMatrix threeSpecies 0 j, stoichMatrix threeSpecies 1 j], ?_⟩
    funext i
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, embedding, stoichMatrix, threeSpecies]
  · rintro _ ⟨w, rfl⟩
    have h (j : Fin 3) : (fun i => stoichMatrix threeSpecies i j) ∈
        threeSpecies.stoichiometricSubspace := Submodule.subset_span ⟨j, rfl⟩
    convert threeSpecies.stoichiometricSubspace.add_mem
      (threeSpecies.stoichiometricSubspace.smul_mem (w 0) (h 0))
      (threeSpecies.stoichiometricSubspace.smul_mem (w 1) (h 1)) using 1
    funext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, embedding, stoichMatrix, threeSpecies]

example : reducedJacobianDet threeSpecies 1 1 = 4 := by
  have hinj : Function.Injective embedding.mulVecLin := by
    intro v w h
    funext i
    fin_cases i
    · simpa [embedding, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [embedding, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  have hrank : Module.finrank ℝ threeSpecies.stoichiometricSubspace = 2 := by
    rw [subspace_eq, LinearMap.finrank_range_of_inj hinj]
    simp
  let F := threeSpecies.massActionField (1 : Fin 3 → ℝ)
  have hd : DifferentiableAt ℝ F 1 := by
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun x : Fin 3 → ℝ => ∑ j, (1 : ℝ) *
      (∏ k, x k ^ threeSpecies.src j k) * stoichMatrix threeSpecies i j) 1
    fun_prop
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
  let L := pr 2 - pr 0 - pr 1
  have he : L ∘ F = fun _ => 0 := by
    funext x
    change F x 2 - F x 0 - F x 1 = 0
    norm_num [F, ReactionNetwork.massActionField, Fin.sum_univ_three, threeSpecies]
    ring
  have hJ (v : Fin 3 → ℝ) : fderiv ℝ F 1 v ∈ threeSpecies.stoichiometricSubspace := by
    rw [subspace_eq]
    let w := fderiv ℝ F 1 v
    have hL := (L.hasFDerivAt.comp 1 hd.hasFDerivAt).fderiv
    rw [he] at hL
    have hw : w 2 - w 0 - w 1 = 0 := by
      simpa [L, pr, w] using (congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f v) hL).symm
    refine ⟨![w 0, w 1], ?_⟩
    change embedding.mulVecLin ![w 0, w 1] = w
    funext i
    fin_cases i <;> simp [embedding, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  have hker : LinearMap.ker (stoichMatrix threeSpecies).mulVecLin =
      Submodule.span ℝ {(1 : Fin 3 → ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      refine ⟨v 2, ?_⟩
      funext j
      fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stoichMatrix,
        threeSpecies] at h0 h1 ⊢ <;> linarith
    · rintro ⟨a, rfl⟩
      funext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stoichMatrix,
        threeSpecies]
  rw [threeReaction_orientationFormula.1 3 threeSpecies embedding 0 1 1 1 1 1 hrank
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [embedding, stoichMatrix, threeSpecies])
    (by norm_num [embedding]) (by funext i; fin_cases i <;>
      norm_num [crossProduct, stoichMatrix, threeSpecies]) (Or.inl (by simp)) hker
    (by simp) (by simp) one_ne_zero (by simp) hd (fun v _ => hJ v)]
  norm_num [Fin.sum_univ_three, minor2, embedding, oneDotCross, crossProduct, threeSpecies]

end ThreeReactionJacobianOrientationThreeReactionOrientationFormula
end DomainsTest.Biology.Dynamics
