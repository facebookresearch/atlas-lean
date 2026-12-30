/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

public import MathlibExt.Algebra.Lie.BaseChange.UniversalProperty
public import MathlibExt.LinearAlgebra.TensorProduct.BaseChange.Tower

/-!
# Scalar-tower coherence for Lie algebras

For a compatible tower R → S → T of commutative rings and an R-Lie algebra L, the
linear tensor cancellation T ⊗[S] (S ⊗[R] L) ≃ₗ[T] T ⊗[R] L also preserves the
Lie bracket. The comparison is natural for Lie maps, preserves the scalar-extension
units and is coherent for a third extension.

The scalar-extension Hom equivalence respects the comparison. Extending a Lie map
to T directly gives the same map as extending first to S and then to T.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace LieEquiv

universe u v w x l l'

variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] (T : Type w) [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  (L : Type l) [LieRing L] [LieAlgebra R L]

private theorem cancelBaseChange_inverse_map_lie (x y : T ⊗[R] L) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm ⁅x, y⁆ =
      ⁅(TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm x,
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
      induction y using TensorProduct.inductionOn with
      | tmul t' y =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, one_mul]
      | add y z hy hz =>
          simp only [lie_add, map_add, hy, hz]
          let F : T ⊗[R] L ≃ₗ[T] T ⊗[S] (S ⊗[R] L) :=
            (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm
          exact (LieRingModule.lie_add (L := T ⊗[S] (S ⊗[R] L))
            (M := T ⊗[S] (S ⊗[R] L)) (F (t ⊗ₜ[R] x)) (F y) (F z)).symm
  | add x z hx hz =>
      simp only [add_lie, map_add, hx, hz]
      let F : T ⊗[R] L ≃ₗ[T] T ⊗[S] (S ⊗[R] L) :=
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm
      exact (LieRingModule.add_lie (L := T ⊗[S] (S ⊗[R] L))
        (M := T ⊗[S] (S ⊗[R] L)) (F x) (F z) (F y)).symm

/-- Lie equivalence comparing direct and iterated scalar extension.

For a compatible commutative ring tower R → S → T and an R-Lie algebra L, tensor cancellation
gives a T-Lie equivalence T ⊗[S] (S ⊗[R] L) ≃ₗ⁅T⁆ T ⊗[R] L. It sends t ⊗ (s ⊗ x) to
(s • t) ⊗ x. Its inverse inserts 1 in the intermediate factor, which preserves the
bracket by the native scalar-extended bracket formula. -/
def cancelBaseChange : T ⊗[S] (S ⊗[R] L) ≃ₗ⁅T⁆ T ⊗[R] L :=
  ({ (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm with
       map_lie' := by
         intro x y
         exact cancelBaseChange_inverse_map_lie R S T L x y } :
    T ⊗[R] L ≃ₗ⁅T⁆ T ⊗[S] (S ⊗[R] L)).symm

/-- The underlying linear map of Lie scalar cancellation is native tensor cancellation.

For a compatible commutative ring tower R → S → T and an R-Lie algebra L, forgetting the bracket
from cancelBaseChange gives the existing T-linear equivalence on the two scalar extensions. -/
theorem cancelBaseChange_toLinearEquiv :
    (cancelBaseChange R S T L).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L := by
  apply LinearEquiv.ext
  intro x
  rfl

/-- Pure-tensor formula for Lie scalar cancellation along a compatible commutative ring tower.

For t ∈ T, s ∈ S and x in the R-Lie algebra L, the image of t ⊗ (s ⊗ x) in T ⊗[R] L is
(s • t) ⊗ x, using the S-action on T. -/
@[simp] theorem cancelBaseChange_tmul (t : T) (s : S) (x : L) :
    cancelBaseChange R S T L (t ⊗ₜ[S] (s ⊗ₜ[R] x)) = (s • t) ⊗ₜ[R] x := by
  change TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L
      (t ⊗ₜ[S] (s ⊗ₜ[R] x)) = _
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S T t x s

/-- Inverse pure-tensor formula for Lie scalar cancellation.

For a compatible commutative ring tower R → S → T and an R-Lie algebra L, the inverse Lie
comparison sends t ⊗ x to t ⊗ (1 ⊗ x) for t ∈ T and x ∈ L. -/
@[simp] theorem cancelBaseChange_symm_tmul (t : T) (x : L) :
    (cancelBaseChange R S T L).symm (t ⊗ₜ[R] x) = t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x) := by
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T L).symm (t ⊗ₜ[R] x) = _
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R S T t x

/-- Cancelling the repeated coefficient ring agrees with the linear tensor unitor.

For a commutative algebra S over a commutative ring R and an R-Lie algebra L, the T = S
case of the Lie equivalence has the same underlying linear equivalence as the left tensor
unitor on S ⊗[R] L. -/
theorem cancelBaseChange_self_toLinearEquiv :
    (cancelBaseChange R S S L).toLinearEquiv =
      TensorProduct.lid S (S ⊗[R] L) := by
  rw [cancelBaseChange_toLinearEquiv,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid]

/-- Direct and successive scalar-extension units agree under Lie cancellation.

For a compatible commutative ring tower R → S → T and x in an R-Lie algebra L, the two
unit-tensor maps give 1 ⊗ (1 ⊗ x). The comparison sends this to 1 ⊗ x, the direct unit.
-/
@[simp] theorem cancelBaseChange_comp_units (x : L) :
    cancelBaseChange R S T L
        (LieHom.baseChangeUnit S T (S ⊗[R] L) (LieHom.baseChangeUnit R S L x)) =
      LieHom.baseChangeUnit R T L x := by
  simp only [LieHom.baseChangeUnit_apply, cancelBaseChange_tmul, one_smul]

variable {L} {L' : Type l'} [LieRing L'] [LieAlgebra R L']

/-- The Lie tensor comparison is natural in maps of the original Lie algebras.

For a compatible commutative ring tower R → S → T and an R-Lie map f : L → L', cancelling
then extending f to T agrees with extending f to S and then to T before cancelling in L'.
The two maps are T-Lie maps. -/
theorem cancelBaseChange_naturality (f : L →ₗ⁅R⁆ L') :
    (LieHom.baseChange R T f).comp (cancelBaseChange R S T L).toLieHom =
      (cancelBaseChange R S T L').toLieHom.comp
        (LieHom.baseChange S T (LieHom.baseChange R S f)) := by
  apply LieHom.ext
  intro y
  exact LinearMap.congr_fun
    (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange R S T
      (M := T) f.toLinearMap) y

section Equivalences

/-- Scalar extension of a Lie equivalence.

For a commutative algebra S over a commutative ring R, an R-Lie equivalence from L to L'
extends to an S-Lie equivalence from S ⊗[R] L to S ⊗[R] L'. The inverse is the extension
of the inverse Lie map. -/
def baseChange (e : L ≃ₗ⁅R⁆ L') : S ⊗[R] L ≃ₗ⁅S⁆ S ⊗[R] L' where
  toLieHom := LieHom.baseChange R S e.toLieHom
  invFun := LieHom.baseChange R S e.symm.toLieHom
  left_inv := by
    intro x
    have h : e.symm.toLieHom.comp e.toLieHom = (LieHom.id : L →ₗ⁅R⁆ L) := by
      apply LieHom.ext
      intro y
      exact e.symm_apply_apply y
    change ((LieHom.baseChange R S e.symm.toLieHom).comp
      (LieHom.baseChange R S e.toLieHom)) x = x
    rw [← LieHom.baseChange_comp, h, LieHom.baseChange_id, LieHom.id_apply]
  right_inv := by
    intro x
    have h : e.toLieHom.comp e.symm.toLieHom = (LieHom.id : L' →ₗ⁅R⁆ L') := by
      apply LieHom.ext
      intro y
      exact e.apply_symm_apply y
    change ((LieHom.baseChange R S e.toLieHom).comp
      (LieHom.baseChange R S e.symm.toLieHom)) x = x
    rw [← LieHom.baseChange_comp, h, LieHom.baseChange_id, LieHom.id_apply]

/-- Pure-tensor value of an extended Lie equivalence.

For a commutative algebra S over a commutative ring R and an R-Lie equivalence e from L to L',
the scalar extension of e sends s ⊗ x to s ⊗ e(x). -/
@[simp] theorem baseChange_tmul (e : L ≃ₗ⁅R⁆ L') (s : S) (x : L) :
    baseChange R S e (s ⊗ₜ[R] x) = s ⊗ₜ[R] e x := rfl

/-- Pure-tensor value of the inverse of an extended Lie equivalence.

For a commutative algebra S over a commutative ring R and an R-Lie equivalence e from L to L',
the inverse after scalar extension takes s ⊗ y to s ⊗ e⁻¹(y). -/
@[simp] theorem baseChange_symm_tmul (e : L ≃ₗ⁅R⁆ L') (s : S) (y : L') :
    (baseChange R S e).symm (s ⊗ₜ[R] y) = s ⊗ₜ[R] e.symm y := rfl

/-- Two consecutive extensions of a Lie equivalence agree with direct extension.

For a compatible commutative ring tower R → S → T and an R-Lie equivalence e from L to L',
extend e first to S and then to T. Cancelling in the target after this map gives the
same T-Lie equivalence as cancelling in the source before extending e directly to T. -/
theorem cancelBaseChange_naturality_equiv (e : L ≃ₗ⁅R⁆ L') :
    (cancelBaseChange R S T L).trans (baseChange R T e) =
      (baseChange S T (baseChange R S e)).trans (cancelBaseChange R S T L') := by
  apply LieEquiv.ext
  intro x
  exact DFunLike.congr_fun (cancelBaseChange_naturality R S T e.toLieHom) x

end Equivalences

variable (L) (U : Type x) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- The two ways to cancel three successive Lie scalar extensions agree.

For compatible commutative ring algebras R → S → T → U and an R-Lie algebra L, the map
from U ⊗[T] (T ⊗[S] (S ⊗[R] L)) to U ⊗[R] L is a U-Lie map. Cancelling S at T then
extending to U and cancelling T gives the same map as cancelling T before S. -/
theorem cancelBaseChange_assoc :
    (cancelBaseChange R T U L).toLieHom.comp
        (LieHom.baseChange T U (cancelBaseChange R S T L).toLieHom) =
      (cancelBaseChange R S U L).toLieHom.comp
        (cancelBaseChange S T U (S ⊗[R] L)).toLieHom := by
  apply LieHom.ext
  intro x
  exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.cancelBaseChange_assoc R S T U L) x

end LieEquiv

namespace LieHom

universe u v w l n

variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] (T : Type w) [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {L : Type l} [LieRing L] [LieAlgebra R L]
  {N : Type n} [LieRing N] [LieAlgebra R N] [LieAlgebra S N] [LieAlgebra T N]
  [IsScalarTower R S N] [IsScalarTower R T N] [IsScalarTower S T N]

/-- The Lie scalar-extension lift respects the tensor cancellation comparison.

For compatible commutative rings R → S → T and an R-Lie algebra L, let N carry compatible
R-, S- and T-Lie structures satisfying the scalar tower laws. Lifting an R-Lie map
f : L → N directly to T and composing with cancellation agrees with lifting f first
to S and then to T. Both maps take t ⊗ (s ⊗ x) to t • (s • f x). -/
theorem liftBaseChange_cancelBaseChange (f : L →ₗ⁅R⁆ N) :
    (liftBaseChange R T f).comp (LieEquiv.cancelBaseChange R S T L).toLieHom =
      liftBaseChange S T (liftBaseChange R S f) := by
  apply LieHom.ext
  intro x
  exact LinearMap.congr_fun (LinearMap.liftBaseChange_cancelBaseChange R S T f.toLinearMap) x


section Units

variable {L' : Type n} [LieRing L'] [LieAlgebra R L']

/-- The scalar-extension unit is natural in Lie maps.

For a commutative algebra S over a commutative ring R and an R-Lie map f from L to L',
first taking the unit tensor then applying the scalar extension of f gives the same
R-Lie map as applying f and taking the unit tensor in L'. -/
theorem baseChangeUnit_naturality (f : L →ₗ⁅R⁆ L') :
    (restrictScalars R S (baseChange R S f)).comp (baseChangeUnit R S L) =
      (baseChangeUnit R S L').comp f := by
  apply LieHom.ext
  intro x
  simp only [LieHom.comp_apply, restrictScalars_apply, baseChangeUnit_apply, baseChange_tmul]

/-- The unit is preserved by a homomorphism of coefficient algebras.

For commutative R-algebras S and T over the commutative ring R and an R-algebra map
k : S →ₐ[R] T, the native tensor Lie map using k and the identity on L carries
the unit tensor in S ⊗[R] L to the unit tensor in T ⊗[R] L. -/
theorem baseChangeUnit_comp_coefficients (k : S →ₐ[R] T) :
    (LieAlgebra.ExtendScalars.map k (LieHom.id : L →ₗ⁅R⁆ L)).comp (baseChangeUnit R S L) =
      baseChangeUnit R T L := by
  apply LieHom.ext
  intro x
  simp only [LieHom.comp_apply, baseChangeUnit_apply, LieAlgebra.ExtendScalars.map_apply_tmul,
    map_one, LieHom.id_apply]

/-- Lifting the scalar-extension unit gives the identity on the extended Lie algebra.

For a commutative algebra S over a commutative ring R and an R-Lie algebra L, the
universal S-Lie lift of the unit map from L to S ⊗[R] L is the identity on S ⊗[R] L.
-/
theorem liftBaseChange_baseChangeUnit :
    liftBaseChange R S (baseChangeUnit R S L) =
      (LieHom.id : S ⊗[R] L →ₗ⁅S⁆ S ⊗[R] L) := by
  let e := liftBaseChangeEquiv R S L (S ⊗[R] L)
  change e (baseChangeUnit R S L) = LieHom.id
  apply e.symm.injective
  rw [e.symm_apply_apply] <;> exact LieHom.ext fun _ => rfl

end Units

end LieHom
