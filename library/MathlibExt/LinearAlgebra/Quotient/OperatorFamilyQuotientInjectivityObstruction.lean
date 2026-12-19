/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyNativeQuotientComposition

/-!
# Actual quotient-layer injectivity and lifting with minimal kernel containment

An arbitrary coefficient map u:M→N need only carry the original simultaneous
kernel into the target one. Native mapQ then descends u. Its zero-class and
injectivity criteria are precisely target-kernel preimage conditions; its
surjectivity follows from actual ambient surjectivity. These laws retain the
original operator-family quotient layers without assuming an expected model
or strengthening the coefficient map to an exact functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN uJ uK

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {J : Type uJ} {K : Type uK}

/-- **Minimal actual kernel containment gives the exact zero quotient obstruction.**
For a,b,u and hs:⋂ker a≤u⁻¹(⋂ker b), native mapQ([x])=0 iff
u x∈⋂ker b. The only required input is hs, and the conclusion is a native
quotient representative criterion, not an expected kernel equality.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_mk_zero_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs
        (Submodule.Quotient.mk x) = 0 ↔ u x ∈ (⨅ k, (b k).ker) :=
  Submodule.Quotient.eq_zero_iff_mem

/-- **The actual quotient map is injective when target-kernel preimages are already source-kernel.**
For minimal hs and ht:u⁻¹(⋂ker b)≤⋂ker a, native mapQ along u is
injective. Its kernel consists of original [x] whose u x lies in the target
kernel; ht makes precisely those original classes zero, without ambient injectivity.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_injective
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (ht : (⨅ k, (b k).ker).comap u ≤ (⨅ j, (a j).ker)) :
    Function.Injective (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs) := by
  intro q r hqr
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  obtain ⟨y, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective r
  apply (Submodule.Quotient.eq (p := ⨅ j, (a j).ker)).mpr
  apply ht
  rw [map_sub]
  apply (Submodule.Quotient.eq (p := ⨅ k, (b k).ker)).mp
  simpa only [Submodule.mapQ_apply, map_sub] using hqr

/-- **Actual quotient injectivity forces the required target-kernel preimage containment.**
For a,b,u,hs and injective native mapQ, any x with u x in the target
simultaneous kernel has zero quotient image. Injectivity makes [x]=0, so x
lies in the original source kernel. This proves necessity of the obstruction criterion.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_preimage_of_injective
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (hi : Function.Injective
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs)) :
    (⨅ k, (b k).ker).comap u ≤ (⨅ j, (a j).ker) := by
  intro x hx
  have hz := (containedFamilyNativeQuotientMap_mk_zero_iff a b u hs x).mpr hx
  have hq : (Submodule.Quotient.mk x : M ⧸ (⨅ j, (a j).ker)) = 0 :=
    hi (hz.trans (map_zero _).symm)
  exact Submodule.Quotient.eq_zero_iff_mem.mp hq

/-- **Actual quotient injectivity is exactly equality of the source kernel with target preimage.**
For minimal hs, native mapQ is injective iff u⁻¹(⋂ker b)=⋂ker a.
The forward direction is the necessary preimage containment, and the reverse
uses that exact original obstruction condition. No expected isomorphism is assumed.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_injective_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u) :
    Function.Injective (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs) ↔
      (⨅ k, (b k).ker).comap u = (⨅ j, (a j).ker) := by
  constructor
  · intro hi
    exact le_antisymm (containedFamilyNativeQuotientMap_preimage_of_injective a b u hs hi) hs
  · intro he
    exact containedFamilyNativeQuotientMap_injective a b u hs he.le

/-- **Actual ambient coefficient surjectivity supplies every target quotient class.**
For a,b,u,hs and surjective u, native mapQ is surjective. Lift an original
target representative y through u and take its original source quotient class;
this needs no source/target kernel equality or flatness assumption.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_surjective
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (hu : Function.Surjective u) :
    Function.Surjective (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs) := by
  intro q
  obtain ⟨y, rfl⟩ := (⨅ k, (b k).ker).mkQ_surjective q
  obtain ⟨x, rfl⟩ := hu y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- **The native quotient image obstruction detects a genuine nonzero source class killed by u.**
For a,b,u,hs, if x is outside the source simultaneous kernel but u x is
inside the target kernel, [x] is nonzero and its native quotient image is zero.
This original representative is a concrete failure of quotient injectivity.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_noninjective_witness
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (x : M) (hx : x ∉ (⨅ j, (a j).ker))
    (hu : u x ∈ (⨅ k, (b k).ker)) :
    (Submodule.Quotient.mk x : M ⧸ (⨅ j, (a j).ker)) ≠ 0 ∧
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs
        (Submodule.Quotient.mk x) = 0 := by
  refine ⟨?_, (containedFamilyNativeQuotientMap_mk_zero_iff a b u hs x).mpr hu⟩
  intro hq
  exact hx (Submodule.Quotient.eq_zero_iff_mem.mp hq)

end MathlibExt.RelationKernelLattice
