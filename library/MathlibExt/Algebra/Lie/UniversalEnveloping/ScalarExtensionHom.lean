/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import MathlibExt.RingTheory.TensorProduct.AssociativeScalarTower

/-!
# Algebra maps out of a scalar-extended enveloping algebra

An algebra map over the extended scalars is determined by the original Lie
generators. The resulting comparison is natural in the target algebra and
coherent under successive scalar extensions.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v w z z' t

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) [CommRing R] (S : Type v) [CommSemiring S] [Algebra R S]
  (L : Type w) [LieRing L] [LieAlgebra R L]
  (A : Type z) [Ring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The enveloping lift followed by extension of scalars classifies maps to the target algebra. -/
def baseChangeAlgHomEquiv :
    (L →ₗ⁅R⁆ A) ≃ (S ⊗[R] UniversalEnvelopingAlgebra R L →ₐ[S] A) :=
  (UniversalEnvelopingAlgebra.lift R).trans
    (AlgHom.liftEquiv R S (UniversalEnvelopingAlgebra R L) A)

/-- The extended algebra map applies the external scalar to the image of the Lie generator. -/
@[simp]
theorem baseChangeAlgHomEquiv_tmul_ι (f : L →ₗ⁅R⁆ A) (s : S) (x : L) :
    baseChangeAlgHomEquiv R S L A f (s ⊗ₜ[R] ι R x) = s • f x := by
  change AlgHom.liftEquiv R S (UniversalEnvelopingAlgebra R L) A
    (UniversalEnvelopingAlgebra.lift R f) (s ⊗ₜ[R] ι R x) = _
  rw [AlgHom.liftEquiv_tmul, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Restriction reads the original generator with coefficient one. -/
@[simp]
theorem baseChangeAlgHomEquiv_symm_apply
    (F : S ⊗[R] UniversalEnvelopingAlgebra R L →ₐ[S] A) (x : L) :
    (baseChangeAlgHomEquiv R S L A).symm F x = F ((1 : S) ⊗ₜ[R] ι R x) := by
  change ((AlgHom.liftEquiv R S (UniversalEnvelopingAlgebra R L) A).symm F) (ι R x) = _
  exact AlgHom.liftEquiv_symm_apply F (ι R x)

/-- The original generators detect equality of maps from the scalar-extended enveloping algebra. -/
theorem baseChangeAlgHom_ext {F G : S ⊗[R] UniversalEnvelopingAlgebra R L →ₐ[S] A}
    (h : ∀ x : L, F ((1 : S) ⊗ₜ[R] ι R x) = G ((1 : S) ⊗ₜ[R] ι R x)) : F = G := by
  apply (baseChangeAlgHomEquiv R S L A).symm.injective
  apply LieHom.ext
  intro x
  simpa only [baseChangeAlgHomEquiv_symm_apply] using h x

/-- Postcomposing an extended enveloping lift transports the same images of the Lie generators. -/
theorem comp_baseChangeAlgHomEquiv {B : Type z'} [Ring B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] (g : A →ₐ[S] B) (f : L →ₗ⁅R⁆ A) :
    g.comp (baseChangeAlgHomEquiv R S L A f) =
      baseChangeAlgHomEquiv R S L B (((g.restrictScalars R) : A →ₗ⁅R⁆ B).comp f) := by
  apply baseChangeAlgHom_ext R S L B
  intro x
  simp only [AlgHom.comp_apply, baseChangeAlgHomEquiv_tmul_ι, one_smul, LieHom.comp_apply,
    AlgHom.coe_toLieHom, AlgHom.coe_restrictScalars']

variable (T : Type t) [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Algebra T A] [IsScalarTower R T A] [IsScalarTower S T A]

/-- Successive scalar extension gives the same enveloping lift through the tensor-tower chart. -/
theorem baseChangeAlgHomEquiv_tower (f : L →ₗ⁅R⁆ A) :
    (AlgHom.liftEquiv S T (S ⊗[R] UniversalEnvelopingAlgebra R L) A
      (baseChangeAlgHomEquiv R S L A f)).comp
        (Algebra.TensorProduct.cancelBaseChangeSemiring R S T
          (UniversalEnvelopingAlgebra R L)).symm.toAlgHom =
      baseChangeAlgHomEquiv R T L A f := by
  apply baseChangeAlgHom_ext R T L A
  intro x
  change AlgHom.liftEquiv S T (S ⊗[R] UniversalEnvelopingAlgebra R L) A
      (baseChangeAlgHomEquiv R S L A f)
      ((Algebra.TensorProduct.cancelBaseChangeSemiring R S T
        (UniversalEnvelopingAlgebra R L)).symm ((1 : T) ⊗ₜ[R] ι R x)) =
    baseChangeAlgHomEquiv R T L A f ((1 : T) ⊗ₜ[R] ι R x)
  simp only [Algebra.TensorProduct.cancelBaseChangeSemiring_symm_tmul, AlgHom.liftEquiv_tmul,
    baseChangeAlgHomEquiv_tmul_ι, one_smul]

end UniversalEnvelopingAlgebra
