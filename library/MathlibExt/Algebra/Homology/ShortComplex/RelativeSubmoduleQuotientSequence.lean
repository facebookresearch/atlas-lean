/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelSequenceMaps
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The concrete relative quotient in a nested-submodule sequence

For `P ≤ Q`, the concrete relative object `Q/(P.comap Q.subtype)` identifies
with the kernel of `M/P → M/Q`. The identification is a composite of
Quotient equivalence and the first isomorphism theorem. Its
inclusion reads `q ∈ Q` as the class of `q` in `M/P`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v

namespace Submodule

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **The relative quotient identifies with the factor kernel.**
The isomorphism from `Q/(P.comap Q.subtype)` to the kernel of `M/P → M/Q`
is induced by q ↦ [q] in M/P.
-/
def relativeQuotientKernelEquiv (h : P ≤ Q) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[R] factorKernel h := by
  let f : Q →ₗ[R] M ⧸ P := P.mkQ.comp Q.subtype
  have hk : P.comap Q.subtype = LinearMap.ker f := by
    dsimp [f]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = factorKernel h := by
    dsimp [f]
    rw [LinearMap.range_comp, Submodule.range_subtype, factorKernel_eq_image]
  exact (Submodule.quotEquivOfEq _ _ hk) ≪≫ₗ f.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ hr

/-- **The relative-kernel isomorphism preserves representatives.**
The class of q maps to its class in M/P.
-/
@[simp]
theorem relativeQuotientKernelEquiv_mk (h : P ≤ Q) (q : Q) :
    (relativeQuotientKernelEquiv h ((P.comap Q.subtype).mkQ q) : M ⧸ P) =
      P.mkQ (q : M) :=
  rfl

/-- **The relative quotient maps into the middle quotient.**
This inclusion sends the class of q to its class in M/P.
-/
def relativeQuotientInclusion (h : P ≤ Q) : (Q ⧸ P.comap Q.subtype) →ₗ[R] M ⧸ P :=
  (factorKernel h).subtype.comp (relativeQuotientKernelEquiv h).toLinearMap

/-- **The relative inclusion reads `q` as its class modulo `P`.**
This fixes the concrete first map used in the short exact sequence.
-/
@[simp]
theorem relativeQuotientInclusion_mk (h : P ≤ Q) (q : Q) :
    relativeQuotientInclusion h ((P.comap Q.subtype).mkQ q) = P.mkQ (q : M) :=
  rfl

/-- **The relative inclusion is injective.**
Its kernel is zero.
-/
theorem relativeQuotientInclusion_injective (h : P ≤ Q) :
    Function.Injective (relativeQuotientInclusion h) := by
  intro x y hxy
  apply (relativeQuotientKernelEquiv h).injective
  apply Subtype.ext
  exact hxy

/-- **Every class killed by the quotient factor comes from the relative quotient.**
The relative-kernel isomorphism supplies its preimage.
-/
theorem relativeQuotientInclusion_exists (h : P ≤ Q) (x : M ⧸ P)
    (hx : Submodule.factor h x = 0) :
    ∃ y : Q ⧸ P.comap Q.subtype, relativeQuotientInclusion h y = x := by
  let k : factorKernel h := ⟨x, hx⟩
  refine ⟨(relativeQuotientKernelEquiv h).symm k, ?_⟩
  change ((relativeQuotientKernelEquiv h
    ((relativeQuotientKernelEquiv h).symm k)) : M ⧸ P) = x
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Submodule

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **Nested submodules give the concrete relative quotient short complex.**
The middle and last objects are `M/P` and `M/Q`; its first object is the
relative quotient of `Q` by the restricted smaller submodule.
-/
def relativeSubmoduleRow (h : P ≤ Q) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.moduleCatMk (Submodule.relativeQuotientInclusion h)
    (Submodule.factor h) (by
      apply LinearMap.ext
      intro q
      exact (Submodule.relativeQuotientKernelEquiv h q).property)

/-- **Nested submodules give a short exact relative quotient row.**
For P ≤ Q the row is `Q/(P.comap Q.subtype) → M/P → M/Q`.
-/
theorem relativeSubmoduleRow_shortExact (h : P ≤ Q) :
    (relativeSubmoduleRow h).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
    Submodule.relativeQuotientInclusion_exists h x hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    (Submodule.relativeQuotientInclusion_injective h)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.factor_surjective h)

/-- **The relative row is isomorphic to the factor-kernel row.**
The first component is the relative-kernel isomorphism; the other two
components are identities on the quotient modules.
-/
def relativeSubmoduleRowIso (h : P ≤ Q) :
    relativeSubmoduleRow h ≅ submoduleFactorRow h where
  hom :=
    { τ₁ := ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        rfl
      comm₂₃ := by simp only [Category.id_comp, Category.comp_id] }
  inv :=
    { τ₁ := ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro k
        change (Submodule.relativeQuotientKernelEquiv h
          ((Submodule.relativeQuotientKernelEquiv h).symm k) : M ⧸ P) = (k : M ⧸ P)
        rw [LinearEquiv.apply_symm_apply]
      comm₂₃ := by simp only [Category.id_comp, Category.comp_id] }
  hom_inv_id := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      exact (Submodule.relativeQuotientKernelEquiv h).symm_apply_apply q
    · simp only [Category.comp_id]
    · simp only [Category.comp_id]
  inv_hom_id := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro k
      exact (Submodule.relativeQuotientKernelEquiv h).apply_symm_apply k
    · simp only [Category.comp_id]
    · simp only [Category.comp_id]

end CategoryTheory.ShortComplex
