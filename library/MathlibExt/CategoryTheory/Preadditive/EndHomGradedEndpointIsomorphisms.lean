/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomGradedOperatorSquares
public import MathlibExt.CategoryTheory.Preadditive.EndHomEndpointTransport

/-!
# Actual endpoint-isomorphism transport of graded End-Hom sequences

An actual target isomorphism intertwining the two original End values gives
the native Hom congruence operator square. Its actual graded kernel-layer
sequence map has the original inverse endpoint map as inverse. The two
native quotient and range restrictions retain the original representatives.

The resulting sequence isomorphism is earned from the given endpoint
isomorphism and actual operator square, not assumed as an expected graded
comparison or produced from coefficient flatness.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y Y' : E}

/-- **The actual endpoint Hom congruence gives the original operator square.**
For \(t:Y\cong Y'\) with \(e\gg t=t\gg e'\), the native map
\(L_t(f)=(1_X\gg f)\gg t\) intertwines the two actual End-Hom operators.

**Context.** The source Hom object stays fixed and all target maps
are the given native endpoint maps, without an expected sequence isomorphism premise.

Source: derived here. -/
theorem endpointOperatorSquare (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) :
    (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t).toLinearMap.comp (postOperator X e) =
      (postOperator X e').comp (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t).toLinearMap := by
  apply LinearMap.ext
  intro f
  exact homCongr_postOperator (Iso.refl X) t e e' ht f

/-- **Actual endpoint transport induces the original graded kernel-layer sequence map.**
For \(t:Y\cong Y'\), \(e\gg t=t\gg e'\), the actual map is
\(T_t:S_{X,e,n}\to S_{X,e',n}\), where
\(S_{X,e,n}=(K_{n+1}/K_n\to I_n\to I_{n+1})\).
The three components are the native Hom-congruence restrictions on the
original kernel quotient and the two original ranges.

**Context.** The target isomorphism and original intertwining equation
have already supplied the actual operator square, so no quotient comparison is assumed.

Source: derived here. -/
def endpointKernelLayerMap (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (n : ℕ) :
    kernelLayerRangeSequence X e n ⟶ kernelLayerRangeSequence X e' n :=
  kernelLayerRangeSquare e e' (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t).toLinearMap
    (endpointOperatorSquare t e e' ht) n

/-- **The actual inverse endpoint map restores the original graded sequence.**
Endpoint transport followed by transport by \(t^{-1}\) is the original
sequence identity, retaining every quotient and range representative.

**Context.** The inverse target intertwining equation is the native
endpoint equation; only native Hom inverse identities are used.

Source: derived here. -/
theorem endpointKernelLayerMap_inverse (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (n : ℕ) :
    endpointKernelLayerMap (X := X) t e e' ht n ≫
      endpointKernelLayerMap t.symm e' e (inverse_endpoint_intertwining t e e' ht) n = 𝟙 _ := by
  apply ShortComplex.Hom.ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := (kernelLayerSubmodule X e n).mkQ_surjective q
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t.symm
      (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t (f : X ⟶ Y)) = (f : X ⟶ Y)
    simp only [CategoryTheory.Linear.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
      Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t.symm
      (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t (f : X ⟶ Y)) = (f : X ⟶ Y)
    simp only [CategoryTheory.Linear.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
      Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t.symm
      (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t (f : X ⟶ Y)) = (f : X ⟶ Y)
    simp only [CategoryTheory.Linear.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
      Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The actual endpoint sequence map is an earned isomorphism.**
For \(t:Y\cong Y'\), \(e\gg t=t\gg e'\), the map
\(T_t:S_{X,e,n}\cong S_{X,e',n}\) has inverse \(T_{t^{-1}}\).
These are the actual original graded kernel-layer range sequences.

**Context.** Both sequence inverse equations are proved from native
Hom congruence, not supplied as an expected comparison or flatness outcome.

Source: derived here. -/
def endpointKernelLayerIso (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (n : ℕ) :
    kernelLayerRangeSequence X e n ≅ kernelLayerRangeSequence X e' n where
  hom := endpointKernelLayerMap t e e' ht n
  inv := endpointKernelLayerMap t.symm e' e (inverse_endpoint_intertwining t e e' ht) n
  hom_inv_id := endpointKernelLayerMap_inverse t e e' ht n
  inv_hom_id := by
    simpa only [Iso.symm_symm] using
      endpointKernelLayerMap_inverse (X := X) t.symm e' e
        (inverse_endpoint_intertwining t e e' ht) n

end MathlibExt.EndHom
