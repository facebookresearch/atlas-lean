/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativeRightHomologyNaturality

/-! # Native morphisms of spectral sequences from spectral-object morphisms -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C ι κ : Type*} [Category* C] [Abelian C] [Preorder ι]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {X Y Z : SpectralObject C ι}
  (φ : X ⟶ Y) (data : SpectralSequenceDataCore ι c r₀)
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data]

/-- The original fixed-page maps commute with the actual native successor isomorphisms. -/
theorem Hom.nativeSpectralSequencePageMap_comm (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    HomologicalComplex.homologyMap (φ.spectralSequencePageMap data r hr) pq ≫
        ((Y.spectralSequence data).iso r r' pq hrr' hr).hom =
      ((X.spectralSequence data).iso r r' pq hrr' hr).hom ≫
        (φ.spectralSequencePageMap data r' (by omega)).f pq := by
  rw [nativeSuccessorRightHomologyData_iso, nativeSuccessorRightHomologyData_iso]
  apply (cancel_mono (nativeSuccessorRightPageXIso Y data r r' pq hrr' hr).hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [Hom.nativeSuccessorRightPageXIso_naturality]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    φ.nativeSuccessorRightHomologyMap_comm data r r' pq hrr' hr

/-- A spectral-object morphism induces a native spectral-sequence morphism.
Its successor compatibility is determined by the original right homology data. -/
def Hom.nativeSpectralSequenceMap : X.spectralSequence data ⟶ Y.spectralSequence data where
  hom r hr := φ.spectralSequencePageMap data r hr
  comm r r' pq hrr' hr := φ.nativeSpectralSequencePageMap_comm data r r' pq hrr' hr

/-- The page of the native spectral-sequence morphism is the original fixed-page map. -/
@[simp]
theorem Hom.nativeSpectralSequenceMap_hom (r : ℤ) (hr : r₀ ≤ r) :
    (φ.nativeSpectralSequenceMap data).hom r hr = φ.spectralSequencePageMap data r hr := rfl

omit [Y.HasSpectralSequence data] in
/-- The native spectral-sequence morphism preserves the identity spectral-object map. -/
@[simp]
theorem Hom.nativeSpectralSequenceMap_id :
    (𝟙 X).nativeSpectralSequenceMap data = 𝟙 (X.spectralSequence data) := by
  apply SpectralSequence.hom_ext
  intro r hr
  change Hom.pageMap (𝟙 X) data r hr = 𝟙 _
  exact Hom.pageMap_id X data r hr

/-- Native spectral-sequence morphisms preserve composition of spectral-object maps. -/
@[simp]
theorem Hom.nativeSpectralSequenceMap_comp [Z.HasSpectralSequence data] (ψ : Y ⟶ Z) :
    (φ ≫ ψ).nativeSpectralSequenceMap data =
      φ.nativeSpectralSequenceMap data ≫ ψ.nativeSpectralSequenceMap data := by
  apply SpectralSequence.hom_ext
  intro r hr
  change Hom.pageMap (φ ≫ ψ) data r hr =
    Hom.pageMap φ data r hr ≫ Hom.pageMap ψ data r hr
  exact Hom.pageMap_comp φ ψ data r hr

end CategoryTheory.Abelian.SpectralObject
