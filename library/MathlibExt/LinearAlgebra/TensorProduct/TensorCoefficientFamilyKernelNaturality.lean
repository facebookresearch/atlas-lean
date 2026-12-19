/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyQuotientMixedNaturality
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Native tensor coefficient maps and actual family-kernel containment

For a commutative ring, native TensorProduct.map(u,id) changes the tensor
coefficient while retaining the original right module. Its composition and
commutation with actual right-endomorphism actions follow from native map_comp.
This earns simultaneous-kernel preservation from the actual tensor operators;
native mapQ descends only after that necessary containment is proved. No new
quotient-map factory, tensor exactness or flatness hypothesis is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.RelationKernelLattice

universe uR vM vN vP vV uJ

variable {R : Type uR} [CommRing R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {P : Type vP} [AddCommGroup P] [Module R P]
  {V : Type vV} [AddCommGroup V] [Module R V] {J : Type uJ}

/-- **Native tensor coefficient change commutes with every original right-module operator.**
For actual u:M→N and a:End_R V, TensorProduct.map(u,id) after id⊗a
is the same as id⊗a after TensorProduct.map(u,id). Native map_comp proves
the original tensor square; no quotient action, commutative operator family or flatness is assumed.

Source: derived here.
-/
theorem tensorCoefficientMap_rightOperator_square (u : M →ₗ[R] N)
    (a : Module.End R V) :
    (TensorProduct.map u (LinearMap.id : V →ₗ[R] V)).comp
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) a) =
      (TensorProduct.map (LinearMap.id : N →ₗ[R] N) a).comp
        (TensorProduct.map u (LinearMap.id : V →ₗ[R] V)) := by
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  simp only [LinearMap.comp_id, LinearMap.id_comp]

/-- **Actual tensor coefficient change preserves the original simultaneous right-action kernel.**
For actual u:M→N and a:J→End_R V, the preceding native tensor squares
earn the containment of ⋂ker(id_M⊗aⱼ) in the preimage of ⋂ker(id_N⊗aⱼ).
The original tensor carriers and all action equations are retained; no tensor
of an earlier common kernel or coefficient flatness is used.

Source: derived here.
-/
theorem tensorCoefficientMap_simultaneousKernel_containment (u : M →ₗ[R] N)
    (a : J → Module.End R V) :
    (⨅ j, (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j)).ker) ≤
      (⨅ j, (TensorProduct.map (LinearMap.id : N →ₗ[R] N) (a j)).ker).comap
        (TensorProduct.map u (LinearMap.id : V →ₗ[R] V)) :=
  familyIntertwiner_kernel_containment
    (fun j => TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j))
    (fun j => TensorProduct.map (LinearMap.id : N →ₗ[R] N) (a j)) id
    (TensorProduct.map u (LinearMap.id : V →ₗ[R] V))
    (fun j => tensorCoefficientMap_rightOperator_square u (a j))

/-- **Native tensor coefficient changes respect actual coefficient-map composition.**
For u:M→N and v:N→P, TensorProduct.map(v,id)∘TensorProduct.map(u,id)
is TensorProduct.map(v∘u,id) on the original V tensor carriers. The scalar
ring and coefficient order remain the actual ones, with no exactness premise.

Source: derived here.
-/
theorem tensorCoefficientMap_comp (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    (TensorProduct.map v (LinearMap.id : V →ₗ[R] V)).comp
        (TensorProduct.map u (LinearMap.id : V →ₗ[R] V)) =
      TensorProduct.map (v.comp u) (LinearMap.id : V →ₗ[R] V) := by
  rw [← TensorProduct.map_comp, LinearMap.comp_id]

/-- **The native tensor family-kernel quotient retains the original pure tensor coefficient map.**
For u,a and original m⊗v, native mapQ along TensorProduct.map(u,id) sends
its class modulo ⋂ker(id⊗aⱼ) to the class of u(m)⊗v. The needed kernel
containment is earned from native tensor squares; no quotient-model or flatness is supplied.

Source: derived here.
-/
theorem tensorCoefficientNativeFamilyQuotientMap_mk_tmul (u : M →ₗ[R] N)
    (a : J → Module.End R V) (m : M) (v : V) :
    Submodule.mapQ (⨅ j, (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j)).ker)
        (⨅ j, (TensorProduct.map (LinearMap.id : N →ₗ[R] N) (a j)).ker)
        (TensorProduct.map u (LinearMap.id : V →ₗ[R] V))
        (tensorCoefficientMap_simultaneousKernel_containment u a)
        (Submodule.Quotient.mk (m ⊗ₜ[R] v)) =
      Submodule.Quotient.mk (u m ⊗ₜ[R] v) := rfl

/-- **Actual tensor family-quotient coefficient maps respect native composition.**
For u,v,a, native mapQ of TensorProduct.map(v∘u,id) equals the composite
of the native quotient maps for u then v. Every common-kernel containment is
earned from its actual right-action square, and the original tensor carriers are retained.

Source: derived here.
-/
theorem tensorCoefficientNativeFamilyQuotientMap_comp (u : M →ₗ[R] N)
    (v : N →ₗ[R] P) (a : J → Module.End R V) :
    Submodule.mapQ (⨅ j, (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j)).ker)
        (⨅ j, (TensorProduct.map (LinearMap.id : P →ₗ[R] P) (a j)).ker)
        (TensorProduct.map (v.comp u) (LinearMap.id : V →ₗ[R] V))
        (tensorCoefficientMap_simultaneousKernel_containment (v.comp u) a) =
      (Submodule.mapQ (⨅ j, (TensorProduct.map (LinearMap.id : N →ₗ[R] N) (a j)).ker)
        (⨅ j, (TensorProduct.map (LinearMap.id : P →ₗ[R] P) (a j)).ker)
        (TensorProduct.map v (LinearMap.id : V →ₗ[R] V))
        (tensorCoefficientMap_simultaneousKernel_containment v a)).comp
      (Submodule.mapQ (⨅ j, (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j)).ker)
        (⨅ j, (TensorProduct.map (LinearMap.id : N →ₗ[R] N) (a j)).ker)
        (TensorProduct.map u (LinearMap.id : V →ₗ[R] V))
        (tensorCoefficientMap_simultaneousKernel_containment u a)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j,
    (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (a j)).ker).mkQ_surjective q
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (tensorCoefficientMap_comp u v) x).symm

end MathlibExt.RelationKernelLattice
