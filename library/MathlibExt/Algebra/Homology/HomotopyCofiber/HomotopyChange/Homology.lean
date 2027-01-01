/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Coefficients

/-!
# Homology of homotopy-change maps and descents

The explicit cofiber isomorphism induces an isomorphism on each existing
homology object. The same holds after every additive coefficient functor,
because the chain isomorphism itself is preserved. This assertion does
not compare the coefficient of original homology with mapped homology.

The difference between the homology maps of two descents is the homology
map of their loop descent. Thus the loop gives the exact obstruction to
independence of the chosen nullhomotopy on homology.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K : HomologicalComplex C c} {φ ψ : F ⟶ G}
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The homology isomorphism
induced by the actual cofiber change isomorphism. Only these two homology objects are required.
Source: derived here. -/
def homotopyChangeHomologyIso (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [(homotopyCofiber ψ).HasHomology i] :
    (homotopyCofiber φ).homology i ≅ (homotopyCofiber ψ).homology i :=
  (HomotopyEquiv.ofIso (homotopyChangeIso h hc)).toHomologyIso i

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The forward homology map is
the map of the explicit shear. Source: derived here. -/
@[simp] theorem homotopyChangeHomologyIso_hom (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [(homotopyCofiber ψ).HasHomology i] :
    (homotopyChangeHomologyIso h hc i).hom = homologyMap (homotopyChangeMap h hc) i := rfl

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The inverse homology map is
induced by the reversed homotopy. Source: derived here. -/
@[simp] theorem homotopyChangeHomologyIso_inv (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [(homotopyCofiber ψ).HasHomology i] :
    (homotopyChangeHomologyIso h hc i).inv = homologyMap (homotopyChangeMap h.symm hc) i := rfl

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Taking homology retains the
ordered composition of homotopies. Source: derived here. -/
theorem homologyMap_homotopyChangeMap_trans {χ : F ⟶ G} [HasHomotopyCofiber χ]
    (h : Homotopy φ ψ) (k : Homotopy ψ χ) (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [(homotopyCofiber ψ).HasHomology i]
    [(homotopyCofiber χ).HasHomology i] :
    homologyMap (homotopyChangeMap (h.trans k) hc) i =
      homologyMap (homotopyChangeMap h hc) i ≫ homologyMap (homotopyChangeMap k hc) i := by
  rw [homotopyChangeMap_trans, homologyMap_comp]

/-- The homology obstruction to changing a nullhomotopy is precisely the
homology map of the associated difference loop. Source: derived here. -/
theorem homologyMap_desc_difference (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [K.HasHomology i] :
    homologyMap (desc φ α k) i - homologyMap (desc φ α h) i =
      homologyMap (loopDescent (φ := φ) (h.symm.trans k)) i := by
  rw [← homologyMap_sub, desc_sub_eq_loopDescent]

/-- Let `h` and `k` be nullhomotopies of the same composite `φ ≫ α`. Their descents
induce the same degree-i homology map exactly when the degree-i homology map
of the loop descent for the second minus the first, `h.symm.trans k`, is zero.
This criterion permits homology to forget a nonzero loop-descent chain map.
Source: derived here. -/
theorem homologyMap_desc_eq_iff (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) (i : ι)
    [(homotopyCofiber φ).HasHomology i] [K.HasHomology i] :
    homologyMap (desc φ α h) i = homologyMap (desc φ α k) i ↔
      homologyMap (loopDescent (φ := φ) (h.symm.trans k)) i = 0 := by
  rw [← homologyMap_desc_difference, sub_eq_zero, eq_comm]

section Coefficients

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (H : C ⥤ D) [H.Additive]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. First map both cofiber
complexes and their explicit chain isomorphism by the additive coefficient functor, then take
degreewise homology of those mapped complexes in the target category. Only the two mapped
complexes are required to have homology in the selected degree. Source: derived here. -/
def mappedHomotopyChangeHomologyIso (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [((H.mapHomologicalComplex c).obj (homotopyCofiber φ)).HasHomology i]
    [((H.mapHomologicalComplex c).obj (homotopyCofiber ψ)).HasHomology i] :
    ((H.mapHomologicalComplex c).obj (homotopyCofiber φ)).homology i ≅
      ((H.mapHomologicalComplex c).obj (homotopyCofiber ψ)).homology i :=
  (HomotopyEquiv.ofIso
    ((H.mapHomologicalComplex c).mapIso (homotopyChangeIso h hc))).toHomologyIso i

end Coefficients

end HomologicalComplex.homotopyCofiber
