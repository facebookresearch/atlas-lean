/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalGroupCohomologyExtCoefficientNaturality
public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicNativeRowCoefficientMaps

/-!
# Original finite-cyclic Hom-complex charts retain actual coefficients

The existing native cyclic Hom-complex chart evaluates an original regular
representation morphism at the identity group basis. Original postcomposition
therefore commutes with that chart, in every complex degree. Its homology map
combines with the actual chosen-resolution group-cohomology coefficient square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory Finsupp

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **The actual regular-generator chart retains original coefficient postcomposition.**
Fix original representations \(A,B\) of \(G\) over \(k\), an actual coefficient
map \(a:A\to B\), and original \(f:k[G]\to A\). Then
\[\operatorname{HomReg}_B(fa)=a(\operatorname{HomReg}_A(f)).\]
The existing native chart evaluates both original morphisms at \(\delta_1\).

Source: derived here.
-/
theorem originalLeftRegularHomEquiv_coefficient {A B : Rep k G}
    (a : A ⟶ B) (f : Rep.leftRegular k G ⟶ A) :
    Rep.leftRegularHomEquiv B (f ≫ a) = a.hom (Rep.leftRegularHomEquiv A f) := rfl

/-- **The original inverse regular chart retains the actual coefficient map.**
For \(k,G,A,B,a\) above and \(x\in A\),
\[\operatorname{HomReg}_A^{-1}(x)a
  =\operatorname{HomReg}_B^{-1}(a(x)).\]
The equality is of original representation morphisms and follows from their
actual native generator values.

Source: derived here.
-/
theorem originalLeftRegularHomEquiv_inverse_coefficient {A B : Rep k G}
    (a : A ⟶ B) (x : A.V) :
    (Rep.leftRegularHomEquiv A).symm x ≫ a =
      (Rep.leftRegularHomEquiv B).symm (a.hom x) := by
  apply (Rep.leftRegularHomEquiv B).injective
  rw [originalLeftRegularHomEquiv_coefficient]
  simp only [LinearEquiv.apply_symm_apply]

/-- **The actual original coefficient gives the componentwise native cyclic complex map.**
For \(k,G,A,B,a,g\) above, each component of the native alternating cyclic
complex has the original coefficient map \(a:A\to B\). Its differentials
commute by the actual generator intertwiner and original native norm square:
\[\operatorname{Cyc}(a,g)_n=a.\]
No comparison or cohomology-natural-square hypothesis is used.

Source: derived here.
-/
def originalFiniteCyclicCoefficientComplexMap {A B : Rep k G} (a : A ⟶ B) (g : G) :
    Rep.FiniteCyclicGroup.moduleCatCochainComplex A g ⟶
      Rep.FiniteCyclicGroup.moduleCatCochainComplex B g where
  f _ := ModuleCat.ofHom a.hom.toLinearMap
  comm' i j hij := by
    subst j
    by_cases hi : Even i
    · simpa [Rep.FiniteCyclicGroup.moduleCatCochainComplex, hi] using
        (originalCyclicCoefficient_difference_square a g).symm
    · simpa [Rep.FiniteCyclicGroup.moduleCatCochainComplex, hi] using
        (originalCyclicCoefficient_norm_square a).symm

/-- **The actual coefficient commutes with the original native cyclic Hom chart.**
Fix \(k,G,A,B,a\), an original cyclic generator \(g\), and actual generation
\(G=\langle g\rangle\). The native cyclic resolution \(P_g\) gives charts
\(E_A:\operatorname{Hom}(P_g,A)\simeq\operatorname{Cyc}(A,g)\).
The actual original coefficient map satisfies
\[\operatorname{Hom}(P_g,a)E_B=E_A\operatorname{Cyc}(a,g).\]
Every component is the original regular-generator coefficient calculation.

Source: derived here.
-/
theorem originalFiniteCyclicHomCoefficient_chart_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    originalProjectiveHomCoefficientMap (R := k) (Rep.FiniteCyclicGroup.resolution k g hg) a ≫
        (Rep.FiniteCyclicGroup.homResolutionIso B g hg).hom =
      (Rep.FiniteCyclicGroup.homResolutionIso A g hg).hom ≫
        originalFiniteCyclicCoefficientComplexMap a g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change Rep.leftRegularHomEquiv B (f ≫ a) =
    a.hom (Rep.leftRegularHomEquiv A f)
  exact originalLeftRegularHomEquiv_coefficient a f

/-- **Actual original cyclic Hom-chart coefficients commute after native homology.**
With \(k,G,A,B,a,g,h_G\) above and original degree \(n\), the existing native
cyclic Hom-chart gives
\[H^n(\operatorname{Hom}(P_g,a))H^n(E_B)
  =H^n(E_A)H^n(\operatorname{Cyc}(a,g)).\]
This is the actual original complex coefficient square under native homology.

Source: derived here.
-/
theorem originalFiniteCyclicHomologyCoefficient_chart_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    HomologicalComplex.homologyMap
        (originalProjectiveHomCoefficientMap (R := k)
          (Rep.FiniteCyclicGroup.resolution k g hg) a) n ≫
        HomologicalComplex.homologyMap (Rep.FiniteCyclicGroup.homResolutionIso B g hg).hom n =
      HomologicalComplex.homologyMap (Rep.FiniteCyclicGroup.homResolutionIso A g hg).hom n ≫
        HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f n)
    (originalFiniteCyclicHomCoefficient_chart_square a g hg)

end MathlibExt.OriginalFiniteCyclicCoefficients
