/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalBarFreeCoefficientNaturality

/-!
# Actual group-cohomology coefficients commute with native Ext and resolution charts

The existing group-cohomology Ext chart is the native bar-complex comparison
followed by the inverse projective Ext chart. Both component coefficient
squares are proved from the actual original maps. Their composition compares
the actual native group-cohomology coefficient with the native Ext coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory Opposite

variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual native group-cohomology coefficient commutes with the existing Ext chart.**
Fix \(k,G\), original representations \(A,B\), an actual coefficient morphism
\(a:A\to B\), and original degree \(n\). Let
\(E_A:H^n(G,A)\simeq\operatorname{Ext}^n(k,A)\) and \(E_B\) be the existing
native group-cohomology Ext charts. Then
\[H^n(a)E_B=E_A\operatorname{Ext}^n(k,a).\]
The square comes from original free generators, native bar homology and the
chosen native projective-resolution coefficient comparison.

Source: derived here.
-/
theorem originalGroupCohomologyExt_coefficient_square {A B : Rep k G}
    (a : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) a n ≫ (groupCohomologyIsoExt B n).hom =
      (groupCohomologyIsoExt A n).hom ≫
        ((Ext k (Rep k G) n).obj (op (Rep.trivial k G k))).map a := by
  let P := Rep.barResolution k G
  have hBar := originalBarCohomologyCoefficient_chart_square a n
  have hExt := originalProjectiveExtCoefficient_chart_square (R := k) P a n
  apply (cancel_mono (P.isoExt n B).hom).mp
  dsimp only [groupCohomologyIsoExt, Rep.barResolution.extIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [hExt]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [HomologicalComplex.isoOfQuasiIsoAt_hom] using hBar

/-- **The actual original coefficient map commutes with every chosen resolution chart.**
For \(k,G,A,B,a,n\) above, fix an original projective resolution \(P\) of the
trivial representation \(k\). The existing native chart
\(E_A:H^n(G,A)\simeq H^n(\operatorname{Hom}(P,A))\) satisfies
\[H^n(a)E_B=E_AH^n(\operatorname{Hom}(P,a)).\]
The native Ext chart and the actual projective coefficient square give this
comparison; no expected resolution-natural-square hypothesis is introduced.

Source: derived here.
-/
theorem originalGroupCohomologyResolution_coefficient_square {A B : Rep k G}
    (a : A ⟶ B) (n : ℕ) (P : ProjectiveResolution (Rep.trivial k G k)) :
    groupCohomology.map (MonoidHom.id G) a n ≫ (groupCohomologyIso B n P).hom =
      (groupCohomologyIso A n P).hom ≫
        HomologicalComplex.homologyMap (originalProjectiveHomCoefficientMap (R := k) P a) n := by
  dsimp only [groupCohomologyIso]
  simp only [Iso.trans_hom, ← Category.assoc]
  rw [originalGroupCohomologyExt_coefficient_square]
  simp only [Category.assoc]
  rw [originalProjectiveExtCoefficient_chart_square]

end MathlibExt.OriginalFiniteCyclicCoefficients
