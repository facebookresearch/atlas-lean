/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicHomCoefficientNaturality

/-!
# Actual group-cohomology coefficients retain the native cyclic-complex comparison

Compose the existing native chosen-resolution cohomology chart with the native
cyclic Hom-complex chart. The two original coefficient squares then compare the
actual native cohomology coefficient map with the original componentwise cyclic map.
No new cohomology object or periodic resolution is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **The original cyclic comparison uses the existing chosen resolution and Hom chart.**
Fix \(k,G,A\), an original cyclic generator \(g\), and actual generation
\(G=\langle g\rangle\). For original degree \(n\), the native charts give
\[E_A:H^n(G,A)\simeq H^n(\operatorname{Cyc}(A,g)).\]
This is their actual composition; no new group-cohomology type is defined.

Source: derived here.
-/
def originalFiniteCyclicComplexCohomologyIso (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    groupCohomology A n ≅ (Rep.FiniteCyclicGroup.moduleCatCochainComplex A g).homology n :=
  groupCohomologyIso A n (Rep.FiniteCyclicGroup.resolution k g hg) ≪≫
    HomologicalComplex.homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso A g hg) n

/-- **The actual native cyclic cohomology comparison retains original coefficients.**
For original \(k,G,A,B,g,h_G,n\) above and actual \(a:A\to B\),
\[H^n(a)E_B=E_AH^n(\operatorname{Cyc}(a,g)).\]
The left map is the existing native coefficient map on group cohomology; the
right map comes from the original componentwise cyclic coefficient.

Source: derived here.
-/
theorem originalFiniteCyclicComplexCohomology_coefficient_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) a n ≫
        (originalFiniteCyclicComplexCohomologyIso B g hg n).hom =
      (originalFiniteCyclicComplexCohomologyIso A g hg n).hom ≫
        HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n := by
  dsimp only [originalFiniteCyclicComplexCohomologyIso]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, ← Category.assoc]
  rw [originalGroupCohomologyResolution_coefficient_square]
  simp only [Category.assoc]
  rw [originalFiniteCyclicHomologyCoefficient_chart_square]

/-- **The original cyclic chart reconstructs the actual native coefficient map.**
For the same original cyclic data and \(a:A\to B\),
\[H^n(a)=E_AH^n(\operatorname{Cyc}(a,g))E_B^{-1}.\]
The equation retains both original maps and the existing native chart inverse.

Source: derived here.
-/
theorem originalFiniteCyclicComplexCohomology_coefficient_conjugation {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) a n =
      (originalFiniteCyclicComplexCohomologyIso A g hg n).hom ≫
        HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n ≫
        (originalFiniteCyclicComplexCohomologyIso B g hg n).inv := by
  apply (cancel_mono (originalFiniteCyclicComplexCohomologyIso B g hg n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact originalFiniteCyclicComplexCohomology_coefficient_square a g hg n

/-- **An actual zero cyclic homology coefficient gives a zero native cohomology map.**
Fix the same original cyclic data and coefficient \(a:A\to B\). If the actual
native cyclic-complex homology map is zero, then
\[H^n(a)=0.\]
The hypothesis concerns the original mapped complex, not an assumed derived
coefficient or exactness outcome.

Source: derived here.
-/
theorem originalFiniteCyclicCohomology_zero_of_cyclic_homology_zero {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ)
    (ha : HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n = 0) :
    groupCohomology.map (MonoidHom.id G) a n = 0 := by
  rw [originalFiniteCyclicComplexCohomology_coefficient_conjugation a g hg n, ha]
  simp only [Limits.zero_comp, Limits.comp_zero]

end MathlibExt.OriginalFiniteCyclicCoefficients
