/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakReverseMixedCoefficientClassLifts

/-!
# Successive original weak reverse squares and actual class lifts

Two original source morphisms and their reverse-square chain homotopies compose
using native homotopy composition. The actual reverse-map class transport keeps
the original source order. A final original middle homotopy gives the same
explicit preimage of every transported kernel class.

Arbitrary coefficient transport precedes both original source maps. No composed
homology square, preferred class witness or exact coefficient is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S T U : ShortComplex (HomologicalComplex C c))
  (rS : S.X₂ ⟶ S.X₁) (rT : T.X₂ ⟶ T.X₁) (rU : U.X₂ ⟶ U.X₁)
  (a : S ⟶ T) (b : T ⟶ U)
  (qa : Homotopy (a.τ₂ ≫ rT) (rS ≫ a.τ₁))
  (qb : Homotopy (b.τ₂ ≫ rU) (rT ≫ b.τ₁))

/-- Two original reverse-square homotopies compose to the actual reverse
square of the native composite source morphism. Native left/right homotopy
composition and equality homotopies only reassociate original cochain maps;
no final homology-class square is supplied as data. -/
def successive_reverse_source_homotopy :
    Homotopy ((a ≫ b).τ₂ ≫ rU) (rS ≫ (a ≫ b).τ₁) :=
  (Homotopy.ofEq (Category.assoc a.τ₂ b.τ₂ rU)).trans
    ((qb.compLeft a.τ₂).trans
      ((Homotopy.ofEq (Category.assoc a.τ₂ rT b.τ₁).symm).trans
        ((qa.compRight b.τ₁).trans
          (Homotopy.ofEq (Category.assoc rS a.τ₁ b.τ₁)))))

section Coefficient

variable (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- The actual reverse-map class image retains two original source maps
in their stated order. Each stage supplies an original reverse-square chain
homotopy; the final class equation follows from the two native homology squares,
without a chosen preimage or expected composed comparison. -/
theorem successive_reverse_source_class_square
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((F.mapHomologicalComplex c).map rU) i
      (homologyMap ((F.mapHomologicalComplex c).map b.τ₂) i
        (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x)) =
    homologyMap ((F.mapHomologicalComplex c).map b.τ₁) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i
        (homologyMap ((F.mapHomologicalComplex c).map rS) i x)) := by
  rw [weak_reverse_source_class_square T U rT rU b qb F i]
  rw [weak_reverse_source_class_square S T rS rT a qa F i x]

/-- A final original middle homotopy gives the explicit class preimage
after two weak original source squares. The preimage is the two original
first source components applied to the original reverse-map class image;
no coefficient exactness or abstract class-lift selection is required. -/
theorem successive_reverse_source_kernel_class_lift
    (sU : U.X₃ ⟶ U.X₂) (hU : Homotopy (rU ≫ U.f + U.g ≫ sU) (𝟙 U.X₂))
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map U.f) i
      (homologyMap ((F.mapHomologicalComplex c).map b.τ₁) i
        (homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i
          (homologyMap ((F.mapHomologicalComplex c).map rS) i x))) =
    homologyMap ((F.mapHomologicalComplex c).map b.τ₂) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x) := by
  have hh := weak_reverse_source_kernel_class_lift S U rS rU (a ≫ b)
    (successive_reverse_source_homotopy S T U rS rT rU a b qa qb) F i sU hU x hx
  simpa only [Functor.map_comp, homologyMap_comp] using hh

section MixedCoefficient

variable (G : C ⥤ ModuleCat.{vM} R) [G.Additive]

/-- Arbitrary coefficient transport precedes the two original source maps
in the actual reverse-class equation. Native reverse-map coefficient naturality
and both original weak source squares retain this order, without a coefficient
inverse or expected final homology rectangle as a premise. -/
theorem successive_reverse_mixed_coefficient_square (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((G.mapHomologicalComplex c).map rU) i
      (homologyMap ((G.mapHomologicalComplex c).map b.τ₂) i
        (homologyMap ((G.mapHomologicalComplex c).map a.τ₂) i
          (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x))) =
    homologyMap ((G.mapHomologicalComplex c).map b.τ₁) i
      (homologyMap ((G.mapHomologicalComplex c).map a.τ₁) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
          (homologyMap ((F.mapHomologicalComplex c).map rS) i x))) := by
  rw [successive_reverse_source_class_square S T U rS rT rU a b qa qb G i]
  rw [reverse_class_coefficient_naturality S rS F i G τ x]

end MixedCoefficient
end Coefficient

end HomologicalComplex.NativeHomotopyModels
