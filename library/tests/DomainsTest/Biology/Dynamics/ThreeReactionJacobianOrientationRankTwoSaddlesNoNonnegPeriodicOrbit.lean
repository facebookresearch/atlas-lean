/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ThreeReactionJacobianOrientationRankTwoSaddlesNoNonnegPeriodicOrbit
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# A two-species test of the rank-two saddle criterion

The reactions are `∅ → X`, `X → ∅`, `Y → ∅` and `2Y → 3Y`, all with rate one.
The positive equilibrium is `(1, 1)`, where the reduced determinant is `-1`.
-/

namespace ThreeReactionJacobianOrientationRankTwoSaddlesNoNonnegPeriodicOrbitTest

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ThreeReactionJacobianOrientationWanted

private def network : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![0, 0], ![1, 0], ![0, 1], ![0, 2]]
  prod := ![![1, 0], ![0, 0], ![0, 0], ![0, 3]]

private theorem field (x : Fin 2 → ℝ) :
    network.massActionField (fun _ => 1) x = ![1 - x 0, x 1 ^ 2 - x 1] := by
  funext i
  fin_cases i <;>
    norm_num [ReactionNetwork.massActionField, network, Fin.sum_univ_succ, Fin.prod_univ_two] <;>
    ring

private theorem subspace_top : network.stoichiometricSubspace = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hb (i : Fin 2) : Pi.basisFun ℝ (Fin 2) i ∈ network.stoichiometricSubspace := by
    fin_cases i
    · apply Submodule.subset_span
      refine ⟨0, ?_⟩
      funext k
      fin_cases k <;> norm_num [network, Pi.basisFun_apply, Pi.single_apply]
    · apply Submodule.subset_span
      refine ⟨3, ?_⟩
      funext k
      fin_cases k <;> norm_num [network, Pi.basisFun_apply, Pi.single_apply]
  rw [← (Pi.basisFun ℝ (Fin 2)).sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

private def coordinate (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem derivative_at_one :
    HasFDerivAt (network.massActionField (fun _ => 1))
      (ContinuousLinearMap.pi ![-coordinate 0, coordinate 1])
      (fun _ => 1) := by
  apply hasFDerivAt_pi'.2
  intro i
  have he (k : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) k (fun _ : Fin 2 => (1 : ℝ))
  have hf : network.massActionField (fun _ => 1) =
      fun x => ![1 - x 0, x 1 ^ 2 - x 1] := funext field
  rw [hf]
  fin_cases i
  · simpa [coordinate, ContinuousLinearMap.proj_pi] using (he 0).const_sub (1 : ℝ)
  · simpa [coordinate, ContinuousLinearMap.proj_pi, two_nsmul, two_smul, add_smul] using
      ((he 1).pow 2).fun_sub (he 1)

private theorem det_at_one : reducedJacobianDet network (fun _ => 1) (fun _ => 1) = -1 := by
  classical
  let S := network.stoichiometricSubspace
  let J := (fderiv ℝ (network.massActionField (fun _ => 1)) (fun _ => 1)).toLinearMap
  have hJ (v : Fin 2 → ℝ) (_ : v ∈ S) : J v ∈ S := by
    change J v ∈ network.stoichiometricSubspace
    simp [subspace_top]
  let D := LinearMap.codRestrict S (J.comp S.subtype) (fun v => hJ _ v.2)
  have hred : reducedJacobianDet network (fun _ => 1) (fun _ => 1) = D.det := by
    unfold reducedJacobianDet
    change (if h : ∀ v ∈ S, J v ∈ S then
      (LinearMap.codRestrict S (J.comp S.subtype) (fun v => h _ v.2)).det else 0) = _
    rw [dite_eq_left hJ]
  rw [hred]
  let e := LinearEquiv.ofTop S subspace_top
  have he : e.toLinearMap.comp (D.comp e.symm.toLinearMap) = J := by
    ext x i
    rfl
  have hdet : D.det = J.det := by
    rw [← he]
    exact (LinearMap.det_conj D e).symm
  rw [hdet, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  dsimp [J]
  rw [derivative_at_one.fderiv]
  norm_num [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply, coordinate]

example : network.massActionField (fun _ => 1) (fun _ => 1) = 0 ∧
    reducedJacobianDet network (fun _ => 1) (fun _ => 1) = -1 := by
  exact ⟨by rw [field]; ext i; fin_cases i <;> norm_num, det_at_one⟩

private theorem no_periodic : ¬ HasNonnegPeriodicOrbit (network.massActionField (fun _ => 1)) := by
  apply rankTwo_saddles_noNonnegPeriodicOrbit 2 4 network (fun _ => 1)
  · rw [subspace_top, finrank_top]
    simp
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      norm_num [stoichMatrix, network]
    · refine ⟨3, ?_⟩
      norm_num [stoichMatrix, network]
  · intro j
    norm_num
  · intro x hpos hx _
    rw [field] at hx
    have h₀ := congrFun hx 0
    have h₁ := congrFun hx 1
    change 1 - x 0 = 0 at h₀
    change x 1 ^ 2 - x 1 = 0 at h₁
    have hroot : x 1 * (x 1 - 1) = 0 := by linarith
    have hone : x = fun _ => 1 := by
      ext i
      fin_cases i
      · change x 0 = 1
        linarith
      · change x 1 = 1
        have h := (mul_eq_zero.mp hroot).resolve_left (hpos 1).ne'
        linarith
    rw [hone, det_at_one]
    norm_num

example : ¬ HasNonnegPeriodicOrbit (network.massActionField (fun _ => 1)) := no_periodic

-- A trajectory on the face Y = 0 is also within the scope of the conclusion.
example {γ : ℝ → Fin 2 → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : IsIntegralCurve γ (fun _ x => network.massActionField (fun _ => 1) x))
    (hperiod : ∀ t, γ (t + T) = γ t) (hfirst : ∀ t, 0 ≤ γ t 0)
    (hface : ∀ t, γ t 1 = 0) : ∀ t, γ t = γ 0 := by
  intro t
  by_contra hne
  apply no_periodic
  refine ⟨T, γ, hT, hγ, hperiod, ⟨t, hne⟩, fun u i => ?_⟩
  fin_cases i
  · exact hfirst u
  · exact (hface u).ge

end ThreeReactionJacobianOrientationRankTwoSaddlesNoNonnegPeriodicOrbitTest
