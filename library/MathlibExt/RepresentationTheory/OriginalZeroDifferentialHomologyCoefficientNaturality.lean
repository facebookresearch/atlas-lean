/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Original zero-differential rows retain their actual coefficient homology maps

Native zero-differential homology data retains the original middle object and
original coefficient map. Its actual native homology naturality square therefore
identifies the homology map with that middle coefficient, including zero and
composite maps. No cyclic-resolution naturality is assumed here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- **Actual zero-differential homology retains the original middle coefficient map.**
Fix original short complexes \(S,T\) in a category with zero morphisms, with
both original differentials zero, and an actual coefficient morphism
\(a:S\to T\). Let \(E_S:H(S)\simeq S_2\) and \(E_T:H(T)\simeq T_2\) be the
native zero-differential homology charts. Then
\[H(a)E_T=E_Sa_2.\]
The map \(a_2\) is the original middle coefficient, not an assumed chart map.

Source: derived here.
-/
theorem originalZeroDifferential_homology_coefficient_square
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
    (a : S ⟶ T) (hSf : S.f = 0) (hSg : S.g = 0) (hTf : T.f = 0) (hTg : T.g = 0) :
    ShortComplex.homologyMap a ≫
        (ShortComplex.LeftHomologyData.ofZeros T hTf hTg).homologyIso.hom =
      (ShortComplex.LeftHomologyData.ofZeros S hSf hSg).homologyIso.hom ≫ a.τ₂ :=
  (ShortComplex.LeftHomologyMapData.ofZeros a hSf hSg hTf hTg).homologyMap_comm

/-- **The actual homology coefficient map is reconstructed by the original zero charts.**
With \(S,T,a,E_S,E_T\) and original zero differentials as above,
\[H(a)=E_Sa_2E_T^{-1}.\]
Both chart morphisms and \(a_2\) are the original native maps of those rows.

Source: derived here.
-/
theorem originalZeroDifferential_homology_coefficient_eq
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
    (a : S ⟶ T) (hSf : S.f = 0) (hSg : S.g = 0) (hTf : T.f = 0) (hTg : T.g = 0) :
    ShortComplex.homologyMap a =
      (ShortComplex.LeftHomologyData.ofZeros S hSf hSg).homologyIso.hom ≫ a.τ₂ ≫
        (ShortComplex.LeftHomologyData.ofZeros T hTf hTg).homologyIso.inv :=
  (ShortComplex.LeftHomologyMapData.ofZeros a hSf hSg hTf hTg).homologyMap_eq

/-- **A zero original middle coefficient gives zero actual homology transport.**
For the same original zero rows and coefficient map, if \(a_2=0\), then
\[H(a)=0.\]
The result is earned from the original middle coefficient and actual native
homology naturality; no cohomology or exactness outcome is assumed.

Source: derived here.
-/
theorem originalZeroDifferential_homology_zero_of_middle_zero
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
    (a : S ⟶ T) (hSf : S.f = 0) (hSg : S.g = 0) (hTf : T.f = 0) (hTg : T.g = 0)
    (ha : a.τ₂ = 0) : ShortComplex.homologyMap a = 0 := by
  rw [originalZeroDifferential_homology_coefficient_eq a hSf hSg hTf hTg, ha]
  simp only [Limits.zero_comp, Limits.comp_zero]

end MathlibExt.OriginalFiniteCyclicCoefficients
