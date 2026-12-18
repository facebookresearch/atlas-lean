/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.Functor

/-!
# The explicit mapped cocycle is the native shifted-Hom image

The native additive-functor map on cochains preserves the Hom-complex differential.
Its resulting native cocycle therefore has a shifted-Hom representative. The
representative is exactly the existing shifted-Hom image through the functor on
complexes, including its native shift comparison. Passing to the homotopy category
retains this same original cochain map and shift component.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive] {K L : CochainComplex C ℤ} {n : ℤ}

private lemma map_XIsoOfEq_inv (L : CochainComplex C ℤ) {p q : ℤ} (h : p = q) :
    Φ.map (L.XIsoOfEq h).inv =
      (((Φ.mapHomologicalComplex (.up ℤ)).obj L).XIsoOfEq h).inv := by
  subst q
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Functor.map_id]

/-- **The native shifted-Hom image is represented by the explicit mapped cocycle.**
Fix preadditive categories $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom
universes $v_C,v_D$ and additive $\Phi:C\to D$. For integer-indexed complexes
$K,L$, $n\in\mathbb Z$ and $z\in Z^n\operatorname{Hom}(K,L)$, let $z_\Phi$ be the
native cocycle whose cochain is $\Phi_*z$, with closedness earned by native
$\delta(\Phi_*z)=\Phi_*(\delta z)$. Then
$\operatorname{equivHomShift}^{-1}(z).\operatorname{map}(\Phi_{\mathrm{HC}})
=\operatorname{equivHomShift}^{-1}(z_\Phi)$, retaining the actual shift comparison.

Source: derived here. -/
lemma equivHomShift_mappedCocycle_normalization (z : Cocycle K L n) :
    (Cocycle.equivHomShift.symm z).map (Φ.mapHomologicalComplex (.up ℤ)) =
      Cocycle.equivHomShift.symm
        (Cocycle.mk ((z : Cochain K L n).map Φ) (n + 1) rfl
          (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])) := by
  ext i
  simp only [ShiftedHom.map, HomologicalComplex.comp_f,
    Φ.mapHomologicalComplex_commShiftIso_hom_app_f, Category.comp_id,
    Cocycle.equivHomShift_symm_apply, Cochain.rightShift_v _ _ _ _ _ _ _ _ rfl,
    Cochain.map_v, Functor.map_comp,
    CochainComplex.shiftFunctorObjXIso, map_XIsoOfEq_inv]

/-- **The mapped native cohomology representative retains its homotopy-category formula.**
Fix preadditive $C,D$ with independent Hom universes $v_C,v_D$ and additive
$\Phi:C\to D$. For complexes $K,L$, integer $n$ and cocycle $z$, let $z_\Phi$
be the explicit mapped cocycle built using native $\delta$-compatibility.
If $Q_D$ is the native homotopy quotient and $s_{\Phi,n}$ the native shift
comparison, then $\operatorname{toHom}([z_\Phi])=
Q_D(\Phi_{\mathrm{HC}}(\operatorname{equivHomShift}^{-1}z));Q_D(s_{\Phi,n,L})$.
Both factors are the original complex morphism and actual shift component.

Source: derived here. -/
lemma toHom_mk_mappedCocycle_normalization (z : Cocycle K L n) :
    CohomologyClass.toHom
        (CohomologyClass.mk
          (Cocycle.mk ((z : Cochain K L n).map Φ) (n + 1) rfl
            (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero]))) =
      (HomotopyCategory.quotient D (.up ℤ)).map
          ((Φ.mapHomologicalComplex (.up ℤ)).map (Cocycle.equivHomShift.symm z)) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map
          (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L) := by
  rw [CohomologyClass.toHom_mk, ← equivHomShift_mappedCocycle_normalization Φ z,
    ShiftedHom.map, Functor.map_comp]

end CochainComplex.HomComplex
