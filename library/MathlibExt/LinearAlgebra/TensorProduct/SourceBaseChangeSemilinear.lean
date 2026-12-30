/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.TensorProduct.SourceBaseChangeModule

/-!
# Original source coordinates are semilinear for the whole tensor-ring action

The actual scalar-extension source map and its original unit determine a
semilinear source coordinate for the full source tensor ring. The map's
function is unchanged. The proof uses its original scalar maps and unit
equation, with no localization or module-comparison outcome as an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace TensorProduct
universe r a b c d m n t
variable (R : Type r) (A : Type a) (B : Type b) (M : Type m)
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable (C : Type c) [CommRing C] (N : Type n) [AddCommGroup N] [Module B N]
variable (eRing : C ≃+* (A ⊗[R] B)) (eModule : (B ⊗[R] M) ≃ₗ[B] N)
variable (D : Type d) [CommRing D] (T : Type t) [AddCommGroup T] [Module D T]
variable (α : A →+* D) (β : B →+* D) (φ : C →+* D)
variable (γ : M →ₛₗ[α] T) (ρ : N →ₛₗ[β] T)

/-- The whole-source scalar extension preserves the original source-coordinate function. -/
def sourceBaseChangeTargetSemilinear
    (hφ : ∀ a : A, ∀ b : B, φ (eRing.symm (a ⊗ₜ[R] b)) = α a * β b)
    (hunit : ∀ m : M, ρ (eModule ((1 : B) ⊗ₜ[R] m)) = γ m) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    N →ₛₗ[φ] T := by
  letI := sourceBaseChangeModule R A B M
  letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
  have hρ (b : B) (m : M) : ρ (eModule (b ⊗ₜ[R] m)) = β b • γ m := by
    have ht : (b ⊗ₜ[R] m) = b • ((1 : B) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, eModule.map_smul, ρ.map_smulₛₗ, hunit]
  refine { toFun := ρ, map_add' := ρ.map_add, map_smul' := ?_ }
  intro c n
  obtain ⟨c', rfl⟩ := eRing.symm.surjective c
  obtain ⟨n', rfl⟩ := eModule.surjective n
  induction c' with
  | tmul a b =>
    induction n' with
    | tmul b' m =>
      rw [sourceBaseChangeTargetModule_smul, eModule.symm_apply_apply, eRing.apply_symm_apply,
        sourceBaseChangeModule_smul_tmul, hρ, hρ, hφ, γ.map_smulₛₗ, map_mul]
      simp only [← mul_smul]
      exact congrArg (fun d : D => d • γ m)
        ((mul_comm (β b * β b') (α a)).trans (mul_assoc (α a) (β b) (β b')).symm)
    | add x y hx hy =>
      simpa only [eModule.map_add, ρ.map_add, smul_add] using congrArg₂ (· + ·) hx hy
  | add c₁ c₂ hc₁ hc₂ =>
    simpa only [eRing.symm.map_add, map_add, add_smul, ρ.map_add] using congrArg₂ (· + ·) hc₁ hc₂

/-- The new whole-source semilinear map is literally the original source-coordinate function. -/
theorem sourceBaseChangeTargetSemilinear_apply
    (hφ : ∀ a : A, ∀ b : B, φ (eRing.symm (a ⊗ₜ[R] b)) = α a * β b)
    (hunit : ∀ m : M, ρ (eModule ((1 : B) ⊗ₜ[R] m)) = γ m) (n : N) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    sourceBaseChangeTargetSemilinear R A B M C N eRing eModule D T α β φ γ ρ hφ hunit n = ρ n := rfl

end TensorProduct
