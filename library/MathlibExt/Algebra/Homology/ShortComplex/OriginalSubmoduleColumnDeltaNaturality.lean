/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleRowInclusionProjectionDelta

/-!
# Original native submodule columns and their connecting-map naturality

Each actual submodule Kᵢ⊆Sᵢ has its native short exact column
Kᵢ→Sᵢ→Sᵢ/Kᵢ. The two original row maps preserving Kᵢ give actual morphisms
between these columns. Native single-triangle naturality relates the three
column connecting maps, independently of whether the restricted or quotient
horizontal rows are exact. No snake connecting-map outcome is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (K : Submodule R M) (L : Submodule R N)

/-- **Every actual original submodule has its native short exact column.**
For K⊆M over arbitrary Ring R, the column is K→M→M/K with native
subtype and mkQ maps. Their composite is zero, checked on each original
submodule representative, with no expected kernel or quotient model.

Source: derived here.
-/
def originalSubmoduleColumn : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom K.mkQ) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.eq_zero_iff_mem.mpr x.property)

/-- **The original native submodule column is genuinely short exact.**
For K⊆M, middle exactness says mkQ(x)=0 iff x∈K; the original subtype
is injective and native mkQ is surjective. These actual native facts earn
ShortExact(K→M→M/K), without assuming the column result or an expected inverse.

Source: derived here.
-/
theorem originalSubmoduleColumn_shortExact : (originalSubmoduleColumn K).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [moduleCat_exact_iff]
    intro x hx
    exact ⟨⟨x, Submodule.Quotient.eq_zero_iff_mem.mp hx⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr K.injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr K.mkQ_surjective

/-- **An actual original coefficient map preserving submodules gives the native column square.**
For u:M→N and h:K⊆u⁻¹L, restrict u to K→L and descend it with native
mapQ to M/K→N/L. These and the original u form a morphism between the
actual submodule columns, with both squares given by original representative values.

Source: derived here.
-/
def originalSubmoduleColumnMap (u : M →ₗ[R] N) (h : K ≤ L.comap u) :
    originalSubmoduleColumn K ⟶ originalSubmoduleColumn L where
  τ₁ := ModuleCat.ofHom (u.restrict h)
  τ₂ := ModuleCat.ofHom u
  τ₃ := ModuleCat.ofHom (K.mapQ L u h)
  comm₁₂ := by rfl
  comm₂₃ := by rfl

/-- **The native column map has the actual original quotient value.**
For x:M, originalSubmoduleColumnMap(u,h) sends its last quotient class to
[u x] in N/L. This is the native mapQ characteristic, with the original
submodule containment as the only necessary quotient descent hypothesis.

Source: derived here.
-/
@[simp]
theorem originalSubmoduleColumnMap_third_mk (u : M →ₗ[R] N) (h : K ≤ L.comap u)
    (x : M) : (originalSubmoduleColumnMap K L u h).τ₃ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (u x) := rfl

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **Actual original submodule column maps give native intrinsic δ naturality.**
For u,h, the genuine columns K→M→M/K and L→N→N/L have native δ maps.
They obey δK;single(u|K)[1]=single(mapQ u);δL, preserving the original
positive shift and actual restricted/quotient maps. No horizontal row exactness
or snake connecting-map outcome is supplied as an input.

Source: derived here.
-/
theorem originalSubmoduleColumn_singleDelta_naturality
    (u : M →ₗ[R] N) (h : K ≤ L.comap u) :
    (originalSubmoduleColumn_shortExact K).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom (u.restrict h)))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom (K.mapQ L u h)) ≫
        (originalSubmoduleColumn_shortExact L).singleδ :=
  ((originalSubmoduleColumn_shortExact K).singleTriangle.map
    (originalSubmoduleColumn_shortExact L) (originalSubmoduleColumnMap K L u h)).comm₃.symm

/-- **Native column δ vanishes precisely for an actual splitting of the original submodule column.**
For K⊆M, the original column K→M→M/K has zero native δ iff it has
an actual Splitting. Native zero/splitting detection applies to the earned
original column, not a supplied projective quotient or expected model.

Source: derived here.
-/
theorem originalSubmoduleColumn_singleDelta_zero_iff_splitting :
    (originalSubmoduleColumn_shortExact K).singleδ = 0 ↔
      Nonempty (originalSubmoduleColumn K).Splitting :=
  singleDelta_eq_zero_iff_splitting _

end NativeDelta

end CategoryTheory.ShortComplex
