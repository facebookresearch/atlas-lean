/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityStructuralIdentifiabilityIffInvariantFiber
import Mathlib.Analysis.Real.Cardinality

/-!
# Tests for the transfer-function identifiability criteria

`structuralIdentifiability_iff_invariantFiber` is applied to two concrete one-state models.

* The one-compartment elimination model `ẋ = -k x`, `y = x`, `x(0) = 1` with `k > 0`
  has transfer `1 / (s + k)`, so the monic denominator recovers `k`. Every invariant fiber is a
  singleton, and the first two conjuncts give structural global and local identifiability.
* A model whose matrices do not depend on the parameter has the whole parameter space as every
  invariant fiber, and the third conjunct gives structural unidentifiability.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.LtiTransferIdentifiabilityStructuralIdentifiabilityIffInvariantFiber

open MeasureTheory
open scoped Matrix
open WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-- The one-compartment elimination model `ẋ = -k x`, `y = x`, `x(0) = 1`, parameterized by
the elimination rate `k = θ 0 > 0`, with no inputs. -/
noncomputable def elimination : LTIStructure 1 0 1 1 where
  Theta := {θ | 0 < θ 0}
  Theta_open := isOpen_lt continuous_const (continuous_apply 0)
  A θ := Matrix.of fun _ _ => -θ 0
  B _ := 0
  C _ := 1
  x0 _ := fun _ => 1

/-- A model whose matrices do not depend on the parameter, with `ẋ = x`, `y = x`, `x(0) = 1`. -/
noncomputable def constantModel : LTIStructure 1 0 1 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A _ := 1
  B _ := 0
  C _ := 1
  x0 _ := fun _ => 1

theorem elimination_transferV (θ : Fin 1 → ℝ) :
    transferV elimination θ 0 = (RatFunc.X + RatFunc.C (θ 0))⁻¹ := by
  set M : Matrix (Fin 1) (Fin 1) (RatFunc ℝ) := (RatFunc.X : RatFunc ℝ) • 1 -
    (elimination.A θ).map RatFunc.C with hM
  have hM00 : M 0 0 = RatFunc.X + RatFunc.C (θ 0) := by
    simp [hM, elimination, sub_eq_add_neg]
  have hne : M 0 0 ≠ 0 := by
    rw [hM00, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
    refine fun h => (Polynomial.X_add_C_ne_zero (θ 0)) ?_
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mp h
  have hdet : IsUnit M.det := by
    rw [Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr hne
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  have hinv : M⁻¹ 0 0 = (M 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hres : resolvent elimination θ = M⁻¹ := rfl
  rw [← hM00, ← hinv, transferV, hres]
  simp [elimination, Matrix.mulVec, dotProduct]

theorem elimination_denom (θ : Fin 1 → ℝ) :
    (transferV elimination θ 0).denom = Polynomial.X + Polynomial.C (θ 0) := by
  have hx : (RatFunc.X + RatFunc.C (θ 0) : RatFunc ℝ)
      = algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X + Polynomial.C (θ 0)) := by
    rw [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hne : (RatFunc.X + RatFunc.C (θ 0) : RatFunc ℝ) ≠ 0 := by
    rw [hx]
    refine fun h => (Polynomial.X_add_C_ne_zero (θ 0)) ?_
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mp h
  rw [elimination_transferV]
  have h := RatFunc.associated_denom_inv hne
  rw [hx, RatFunc.num_algebraMap] at h
  rw [hx]
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _)
    (Polynomial.monic_X_add_C (θ 0)) h

theorem elimination_invariantFiber (θ : Fin 1 → ℝ) (hθ : θ ∈ elimination.Theta) :
    invariantFiber elimination θ = {θ} := by
  ext θ'
  constructor
  · rintro ⟨-, h⟩
    have h2 := congrArg (fun L : List ℝ => L[2]?) h
    simp only [transferInvariants, canonicalCoefficients, List.ofFn_succ, List.ofFn_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, Fin.isValue] at h2
    simp only [elimination_denom] at h2
    simp at h2
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact h2
  · rintro rfl
    exact ⟨hθ, rfl⟩

theorem elimination_nonequilibrium :
    0 = 0 → ∀ᵐ θ ∂(volume.restrict elimination.Theta),
      (elimination.A θ).mulVec (elimination.x0 θ) ≠ 0 := by
  intro _
  filter_upwards [ae_restrict_mem elimination.Theta_open.measurableSet] with θ hθ
  intro h
  have h0 := congrFun h 0
  simp [elimination, Matrix.mulVec, dotProduct] at h0
  exact (ne_of_gt hθ) h0

theorem elimination_theta_nonempty : elimination.Theta.Nonempty :=
  ⟨fun _ => 1, show (0 : ℝ) < 1 from one_pos⟩

/-- First conjunct: singleton invariant fibers give structural global identifiability. -/
theorem elimination_globallyIdentifiable : StructGloballyIdentifiable elimination 1 := by
  refine ((structuralIdentifiability_iff_invariantFiber 1 0 1 1 one_pos one_pos one_pos
    elimination elimination_theta_nonempty 1 one_pos elimination_nonequilibrium).1).mpr ?_
  filter_upwards [ae_restrict_mem elimination.Theta_open.measurableSet] with θ hθ
  exact elimination_invariantFiber θ hθ

/-- Second conjunct: countable invariant fibers give structural local identifiability. -/
theorem elimination_locallyIdentifiable : StructLocallyIdentifiable elimination 1 := by
  refine ((structuralIdentifiability_iff_invariantFiber 1 0 1 1 one_pos one_pos one_pos
    elimination elimination_theta_nonempty 1 one_pos elimination_nonequilibrium).2.1).mpr ?_
  filter_upwards [ae_restrict_mem elimination.Theta_open.measurableSet] with θ hθ
  rw [elimination_invariantFiber θ hθ]
  exact Set.countable_singleton θ

/-- Converse use of the first conjunct: global identifiability yields singleton fibers. -/
theorem elimination_fiber_ae_singleton :
    ∀ᵐ θ ∂(volume.restrict elimination.Theta), invariantFiber elimination θ = {θ} :=
  ((structuralIdentifiability_iff_invariantFiber 1 0 1 1 one_pos one_pos one_pos
    elimination elimination_theta_nonempty 1 one_pos elimination_nonequilibrium).1).mp
    elimination_globallyIdentifiable

theorem constantModel_invariantFiber (θ : Fin 1 → ℝ) :
    invariantFiber constantModel θ = Set.univ := by
  ext θ'
  exact ⟨fun _ => trivial, fun _ => ⟨trivial, rfl⟩⟩

theorem not_countable_univ_fin_one : ¬ (Set.univ : Set (Fin 1 → ℝ)).Countable := by
  intro h
  apply Cardinal.not_countable_real
  have himg := h.image (fun f : Fin 1 → ℝ => f 0)
  rwa [Set.image_univ_of_surjective (fun x : ℝ => ⟨fun _ => x, rfl⟩)] at himg

/-- Third conjunct: uncountable invariant fibers give structural unidentifiability. -/
theorem constantModel_unidentifiable : StructUnidentifiable constantModel 1 := by
  refine ((structuralIdentifiability_iff_invariantFiber 1 0 1 1 one_pos one_pos one_pos
    constantModel ⟨0, trivial⟩ 1 one_pos ?_).2.2).mpr ?_
  · intro _
    refine ae_of_all _ fun θ h => ?_
    have h0 := congrFun h 0
    simp [constantModel] at h0
  · refine ae_of_all _ fun θ => ?_
    rw [constantModel_invariantFiber θ]
    exact not_countable_univ_fin_one

end DomainsTest.Biology.Biophysics.LtiTransferIdentifiabilityStructuralIdentifiabilityIffInvariantFiber
