/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureRetractSourceReindexing

/-!
# Zero morphisms under actual arrow retracts

Let \(D\) be a category with zero morphisms. A retract of a zero arrow is
again zero: the small arrow is the composite of the large zero arrow with
the actual source inclusion and target retraction. Thus the zero-morphism
property is stable under arrow retracts.

This provides the zero-property case of source-retract-cover transport.
The native Mono and Epi retract-stability instances apply in arbitrary categories;
the zero-property case needs zero morphisms but no additive or abelian structure.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits
universe uI uC vC uC' vC' uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI}
  {C : Type uC} [Category.{vC} C]
  {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

private theorem zero_of_retractArrow {X Y Z W : D}
    {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) (hg : g = 0) : f = 0 := by
  calc
    f = 𝟙 X ≫ f := (Category.id_comp f).symm
    _ = (h.i.left ≫ h.r.left) ≫ f := by rw [h.retract_left]
    _ = h.i.left ≫ (h.r.left ≫ f) := Category.assoc _ _ _
    _ = h.i.left ≫ (g ≫ h.r.right) := by rw [h.r_w]
    _ = 0 := by rw [hg, zero_comp, comp_zero]

/-- **The zero-morphism property is stable under arrow retracts.** Let \(D\)
be a category with zero morphisms. If \(f\) is an actual arrow retract of
\(g\) and \(g=0\), then \(f=0\). The source inclusion, target retraction
and commuting square supply the composite through the zero arrow.

Source: derived here. -/
theorem zeroMorphisms_isStableUnderRetracts :
    (fun {X Y : D} (f : X ⟶ Y) => f = 0).IsStableUnderRetracts := by
  constructor
  intro X Y Z W f g h hg
  exact zero_of_retractArrow h hg

/-- **Retract image covers preserve zero-morphism failure support.** Let
\(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams, with zero morphisms
in \(D\). If every source object is an actual retract of an image under
\(H:C'\to C\), the failure support for being zero is preserved by source
precomposition. No additive, exactness or faithful-functor hypothesis is needed.

Source: derived here. -/
theorem arrowFailureSupport_zero_precomposition_eq_of_retractCover
    (Φ : I → (C ⥤ Arrow D)) (H : C' ⥤ C)
    (hH : ∀ X : C, ∃ Y : C', Nonempty (Retract X (H.obj Y))) :
    arrowFailureSupport (fun {X Y : D} (f : X ⟶ Y) => f = 0) (fun i => H ⋙ Φ i) =
      arrowFailureSupport (fun {X Y : D} (f : X ⟶ Y) => f = 0) Φ := by
  let P : MorphismProperty D := fun {X Y} f => f = 0
  letI : P.IsStableUnderRetracts := zeroMorphisms_isStableUnderRetracts
  exact arrowFailureSupport_precomposition_eq_of_retractCover P Φ H hH

end CategoryTheory.FunctorFamily
