/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.ActionNaturality
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of commuting Hochschild coefficient actions

Two commuting algebra representations on the original coefficient module combine by
the native tensor-product universal property. If each representation commutes with
both Hochschild algebra actions, their tensor representation does too. The existing
coefficient construction then gives its action on Hochschild homology in every degree.
The tensor factors may be noncommutative. No tensor/homology comparison is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w s t

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type s} [Ring S] [Algebra k S]
  {T : Type t} [Ring T] [Algebra k T]
  (ρ : S →ₐ[k] Module.End k M) (τ : T →ₐ[k] Module.End k M)
  (hcomm : ∀ (s : S) (t : T), Commute (ρ s) (τ t))

/-- The original commuting representations combine by the native tensor algebra lift. -/
def tensorCoefficientRepresentation : S ⊗[k] T →ₐ[k] Module.End k M :=
  Algebra.TensorProduct.lift ρ τ hcomm

/-- A pure tensor acts in its original order, with the second factor applied first. -/
@[simp]
theorem tensorCoefficientRepresentation_tmul_apply (s : S) (t : T) (m : M) :
    tensorCoefficientRepresentation ρ τ hcomm (s ⊗ₜ[k] t) m = ρ s (τ t m) := by
  rw [tensorCoefficientRepresentation, Algebra.TensorProduct.lift_tmul]
  rfl

/-- Restriction along the first native inclusion retains the first representation. -/
@[simp]
theorem tensorCoefficientRepresentation_left (s : S) :
    tensorCoefficientRepresentation ρ τ hcomm (s ⊗ₜ[k] (1 : T)) = ρ s := by
  rw [tensorCoefficientRepresentation, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- Restriction along the second native inclusion retains the second representation. -/
@[simp]
theorem tensorCoefficientRepresentation_right (t : T) :
    tensorCoefficientRepresentation ρ τ hcomm ((1 : S) ⊗ₜ[k] t) = τ t := by
  rw [tensorCoefficientRepresentation, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

variable
  (hlρ : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hrρ : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)
  (hlτ : ∀ (t : T) (a : A) (m : M), τ t (a • m) = a • τ t m)
  (hrτ : ∀ (t : T) (a : A) (m : M), τ t (MulOpposite.op a • m) = MulOpposite.op a • τ t m)

include hlρ hlτ in
/-- Commutation with the original left algebra action is earned on all tensor coefficients. -/
theorem tensorCoefficientRepresentation_left_comm (z : S ⊗[k] T) (a : A) (m : M) :
    tensorCoefficientRepresentation ρ τ hcomm z (a • m) =
      a • tensorCoefficientRepresentation ρ τ hcomm z m := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      rw [tensorCoefficientRepresentation_tmul_apply, tensorCoefficientRepresentation_tmul_apply,
        hlτ, hlρ]
  | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, hz, hz', smul_add]

include hrρ hrτ in
/-- Commutation with the original right algebra action is earned on all tensor coefficients. -/
theorem tensorCoefficientRepresentation_right_comm (z : S ⊗[k] T) (a : A) (m : M) :
    tensorCoefficientRepresentation ρ τ hcomm z (MulOpposite.op a • m) =
      MulOpposite.op a • tensorCoefficientRepresentation ρ τ hcomm z m := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      rw [tensorCoefficientRepresentation_tmul_apply, tensorCoefficientRepresentation_tmul_apply,
        hrτ, hrρ]
  | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, hz, hz', smul_add]

/-- The native tensor coefficient action on the existing Hochschild homology carrier. -/
abbrev tensorCoefficientHomologyModule (n : ℕ) :
    Module (S ⊗[k] T) (homology k A M n).carrier :=
  coefficientHomologyModule (tensorCoefficientRepresentation ρ τ hcomm).toRingHom
    (tensorCoefficientRepresentation_left_comm ρ τ hcomm hlρ hlτ)
    (tensorCoefficientRepresentation_right_comm ρ τ hcomm hrρ hrτ) n

/-- The tensor action on every chain degree retains its original pure coefficient formula. -/
theorem tensorCoefficient_chain_tprod (s : S) (t : T) (n : ℕ) (m : M) (a : Fin n → A) :
    (((coefficientEndRingHom (tensorCoefficientRepresentation ρ τ hcomm).toRingHom
      (tensorCoefficientRepresentation_left_comm ρ τ hcomm hlρ hlτ)
      (tensorCoefficientRepresentation_right_comm ρ τ hcomm hrρ hrτ)
      (s ⊗ₜ[k] t)).asHom).f n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
        ρ s (τ t m) ⊗ₜ[k] PiTensorProduct.tprod k a := by
  refine Eq.trans
    (coefficientEndRingHom_f_tprod (tensorCoefficientRepresentation ρ τ hcomm).toRingHom
      (tensorCoefficientRepresentation_left_comm ρ τ hcomm hlρ hlτ)
      (tensorCoefficientRepresentation_right_comm ρ τ hcomm hrρ hrτ)
      (s ⊗ₜ[k] t) n m a) ?_
  exact congrArg (fun y : M => y ⊗ₜ[k] PiTensorProduct.tprod k a)
    (tensorCoefficientRepresentation_tmul_apply ρ τ hcomm s t m)

/-- The first homology action is exactly restriction of the tensor action. -/
theorem tensorCoefficientHomology_left (n : ℕ) (s : S) (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
    letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
    (s ⊗ₜ[k] (1 : T)) • x = s • x := by
  letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
  letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
  rw [coefficientHomologyModule_smul_eq_raw, coefficientHomologyModule_smul_eq_raw]
  apply LinearMap.congr_fun
  apply rawHomologyLinearMap_congr_coefficients
  exact tensorCoefficientRepresentation_left ρ τ hcomm s

/-- The second homology action is exactly restriction of the tensor action. -/
theorem tensorCoefficientHomology_right (n : ℕ) (t : T) (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
    letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
    ((1 : S) ⊗ₜ[k] t) • x = t • x := by
  letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
  letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
  rw [coefficientHomologyModule_smul_eq_raw, coefficientHomologyModule_smul_eq_raw]
  apply LinearMap.congr_fun
  apply rawHomologyLinearMap_congr_coefficients
  exact tensorCoefficientRepresentation_right ρ τ hcomm t

/-- A pure tensor acts on every homology degree by the original two factor actions. -/
theorem tensorCoefficientHomology_tmul (n : ℕ) (s : S) (t : T) (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
    letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
    letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
    (s ⊗ₜ[k] t) • x = s • (t • x) := by
  letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
  letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
  letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
  have hprod : s ⊗ₜ[k] t = (s ⊗ₜ[k] (1 : T)) * ((1 : S) ⊗ₜ[k] t) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hprod, mul_smul,
    tensorCoefficientHomology_left ρ τ hcomm hlρ hrρ hlτ hrτ n s,
    tensorCoefficientHomology_right ρ τ hcomm hlρ hrρ hlτ hrτ n t]

include hcomm in
/-- The two original homology actions commute because the native tensor factors commute. -/
theorem tensorCoefficientHomology_commute (n : ℕ) (s : S) (t : T)
    (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
    letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
    letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
    s • (t • x) = t • (s • x) := by
  letI := tensorCoefficientHomologyModule ρ τ hcomm hlρ hrρ hlτ hrτ n
  letI := coefficientHomologyModule ρ.toRingHom hlρ hrρ n
  letI := coefficientHomologyModule τ.toRingHom hlτ hrτ n
  have hprod : (s ⊗ₜ[k] (1 : T)) * ((1 : S) ⊗ₜ[k] t) =
      ((1 : S) ⊗ₜ[k] t) * (s ⊗ₜ[k] (1 : T)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h := congrArg (fun z : S ⊗[k] T => z • x) hprod
  simpa only [mul_smul,
    tensorCoefficientHomology_left ρ τ hcomm hlρ hrρ hlτ hrτ n s,
    tensorCoefficientHomology_right ρ τ hcomm hlρ hrρ hlτ hrτ n t] using h

end ModuleCat.Algebra.Hochschild
