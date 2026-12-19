/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelCoefficients

/-!
# Integer coefficients on native composition cokernels

Integer scalar operators commute with every original module map and preserve
every submodule. They therefore instantiate the coefficient representation
on the native composition cokernel. This representation is exactly the
ordinary integer scalar action, with no extra flatness or exactness input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP

namespace LinearMap

variable {R : Type uR} [Ring R]

/-- The native integer coefficient system on the endomorphism ring of a module. -/
def integerCoefficient (M : Type uM) [AddCommGroup M] [Module R M] :
    ℤ →+* Module.End R M := Int.castRingHom _

/-- Integer coefficients act by the original additive-group scalar action. -/
@[simp]
theorem integerCoefficient_apply
    {M : Type uM} [AddCommGroup M] [Module R M] (z : ℤ) (x : M) :
    integerCoefficient (R := R) M z x = z • x := rfl

/-- Every module map intertwines the native integer coefficient systems. -/
theorem integerCoefficient_comm
    {M : Type uM} [AddCommGroup M] [Module R M]
    {N : Type uN} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (z : ℤ) :
    f.comp (integerCoefficient (R := R) M z) =
      (integerCoefficient (R := R) N z).comp f := by
  apply LinearMap.ext
  intro x
  change f (z • x) = z • f x
  simp only [map_zsmul]

/-- Every submodule is preserved by the native integer coefficient system. -/
theorem integerCoefficient_preserves
    {M : Type uM} [AddCommGroup M] [Module R M] (F : Submodule R M) (z : ℤ) :
    F ≤ F.comap (integerCoefficient (R := R) M z) := by
  intro x hx
  change z • x ∈ F
  exact F.toAddSubgroup.zsmul_mem hx z

variable {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hsource : F ≤ G.comap f) (htarget : G ≤ H.comap g)

/-- Integer scalars instantiate the coefficient representation on the chosen cokernel. -/
def compositionCokernelIntegerRepresentation :
    ℤ →+* Module.End R
      (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :=
  f.compositionCokernelCoefficientRepresentation g F G H
    (integerCoefficient (R := R) M) (integerCoefficient (R := R) N)
    (integerCoefficient (R := R) P) (integerCoefficient_comm f) (integerCoefficient_comm g)
    (integerCoefficient_preserves F) (integerCoefficient_preserves G)
    (integerCoefficient_preserves H) hsource htarget

/-- The instantiated coefficient system is ordinary scalar multiplication on every point. -/
theorem compositionCokernelIntegerRepresentation_apply (z : ℤ)
    (x : cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :
    f.compositionCokernelIntegerRepresentation g F G H hsource htarget z x = z • x :=
  congrArg
    (fun A : Module.End R
      (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) => A x)
    ((f.compositionCokernelIntegerRepresentation g F G H hsource htarget).map_intCast z)

/-- The original integer coefficient is the corresponding scalar multiple of the identity. -/
theorem compositionCokernelIntegerRepresentation_eq_smul (z : ℤ) :
    ModuleCat.ofHom (f.compositionCokernelIntegerRepresentation g F G H hsource htarget z) =
      z • (𝟙 (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget)))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact f.compositionCokernelIntegerRepresentation_apply g F G H hsource htarget z x

/-- The integer coefficient unit retains the native cokernel point. -/
theorem compositionCokernelIntegerRepresentation_one
    (x : cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :
    f.compositionCokernelIntegerRepresentation g F G H hsource htarget 1 x = x := by
  rw [compositionCokernelIntegerRepresentation_apply, one_zsmul]

/-- The negative integer coefficient is the original additive inverse. -/
theorem compositionCokernelIntegerRepresentation_neg_one
    (x : cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :
    f.compositionCokernelIntegerRepresentation g F G H hsource htarget (-1) x = -x := by
  rw [compositionCokernelIntegerRepresentation_apply, neg_one_zsmul]

end LinearMap
