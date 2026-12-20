/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementMaps

/-!
# Functoriality of original source-refinement row maps

Identity original squares retain the native source-refinement row. Composing
the original source and target maps composes the existing relative quotient
row maps and hence the constructed native row maps. This follows from native
range-square composition and the already published quotient-row functoriality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N M' N' M'' N'' : Type uM}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [AddCommGroup M''] [AddCommGroup N'']
  [Module R M] [Module R N] [Module R M'] [Module R N']
  [Module R M''] [Module R N'']
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)

/-- The original identity maps retain the existing source-refinement quotient row. -/
theorem filteredRangeSourceRefinementRowMap_id :
    f.filteredRangeSourceRefinementRowMap f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (le_refl F₀) (le_refl F₁) (le_refl G) =
        𝟙 (f.filteredRangeSourceRefinementRow F₀ F₁ G hF h₁) := by
  have hr : (f.sourceRefinementSquareZero f F₀ G F₀ G LinearMap.id LinearMap.id
      (by rw [LinearMap.comp_id, LinearMap.id_comp]) (le_refl F₀) (le_refl G)).
      filteredRangeMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rfl
  unfold filteredRangeSourceRefinementRowMap
  rw [hr]
  exact Submodule.relativeSubmoduleRowMap_id _

/-- The original identity maps retain the native source-refinement exact row. -/
theorem filteredRangeSourceRefinementNativeRowMap_id :
    f.filteredRangeSourceRefinementNativeRowMap f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (le_refl F₀) (le_refl F₁) (le_refl G) =
        𝟙 (f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁) := by
  simp only [filteredRangeSourceRefinementNativeRowMap,
    filteredRangeSourceRefinementRowMap_id, Category.id_comp, Iso.inv_hom_id]

variable (f' : M' →ₗ[R] N') (f'' : M'' →ₗ[R] N'')
  (F₀' F₁' : Submodule R M') (G' : Submodule R N')
  (F₀'' F₁'' : Submodule R M'') (G'' : Submodule R N'')
  (hF' : F₀' ≤ F₁') (h₁' : F₁' ≤ G'.comap f')
  (hF'' : F₀'' ≤ F₁'') (h₁'' : F₁'' ≤ G''.comap f'')
  (u : M →ₗ[R] M') (v : N →ₗ[R] N') (w : f'.comp u = v.comp f)
  (hu₀ : F₀ ≤ F₀'.comap u) (hu₁ : F₁ ≤ F₁'.comap u) (hv : G ≤ G'.comap v)
  (u' : M' →ₗ[R] M'') (v' : N' →ₗ[R] N'') (w' : f''.comp u' = v'.comp f')
  (hu₀' : F₀' ≤ F₀''.comap u') (hu₁' : F₁' ≤ F₁''.comap u')
  (hv' : G' ≤ G''.comap v')

/-- The actual composed original maps give the same lower-stage filtered range map. -/
theorem sourceRefinementSquareZero_rangeMap_comp :
    (f.sourceRefinementSquareZero f'' F₀ G F₀'' G'' (u'.comp u) (v'.comp v)
      ((f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).comp
        (f'.sourceRefinementSquareZero f'' F₀' G' F₀'' G'' u' v' w' hu₀' hv')).comm
      (fun x hx => hu₀' (hu₀ hx)) (fun x hx => hv' (hv hx))).filteredRangeMap =
        (f'.sourceRefinementSquareZero f'' F₀' G' F₀'' G'' u' v' w' hu₀' hv').
          filteredRangeMap.comp
          (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).filteredRangeMap := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rfl

/-- Composing original squares composes their existing source-refinement quotient row maps. -/
theorem filteredRangeSourceRefinementRowMap_comp :
    f.filteredRangeSourceRefinementRowMap f'' F₀ F₁ G F₀'' F₁'' G'' hF h₁ hF'' h₁''
      (u'.comp u) (v'.comp v)
      ((f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).comp
        (f'.sourceRefinementSquareZero f'' F₀' G' F₀'' G'' u' v' w' hu₀' hv')).comm
      (fun x hx => hu₀' (hu₀ hx)) (fun x hx => hu₁' (hu₁ hx))
      (fun x hx => hv' (hv hx)) =
        f.filteredRangeSourceRefinementRowMap f' F₀ F₁ G F₀' F₁' G' hF h₁ hF' h₁'
          u v w hu₀ hu₁ hv ≫
        f'.filteredRangeSourceRefinementRowMap f'' F₀' F₁' G' F₀'' F₁'' G''
          hF' h₁' hF'' h₁'' u' v' w' hu₀' hu₁' hv' := by
  unfold filteredRangeSourceRefinementRowMap
  rw [sourceRefinementSquareZero_rangeMap_comp]
  exact Submodule.relativeSubmoduleRowMap_comp _ _ _ _ _ _ _ _ _

/-- Composing original squares composes the constructed native source-refinement row maps. -/
theorem filteredRangeSourceRefinementNativeRowMap_comp :
    f.filteredRangeSourceRefinementNativeRowMap f'' F₀ F₁ G F₀'' F₁'' G''
      hF h₁ hF'' h₁'' (u'.comp u) (v'.comp v)
      ((f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).comp
        (f'.sourceRefinementSquareZero f'' F₀' G' F₀'' G'' u' v' w' hu₀' hv')).comm
      (fun x hx => hu₀' (hu₀ hx)) (fun x hx => hu₁' (hu₁ hx))
      (fun x hx => hv' (hv hx)) =
        f.filteredRangeSourceRefinementNativeRowMap f' F₀ F₁ G F₀' F₁' G'
          hF h₁ hF' h₁' u v w hu₀ hu₁ hv ≫
        f'.filteredRangeSourceRefinementNativeRowMap f'' F₀' F₁' G' F₀'' F₁'' G''
          hF' h₁' hF'' h₁'' u' v' w' hu₀' hu₁' hv' := by
  simp only [filteredRangeSourceRefinementNativeRowMap,
    filteredRangeSourceRefinementRowMap_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

end LinearMap
