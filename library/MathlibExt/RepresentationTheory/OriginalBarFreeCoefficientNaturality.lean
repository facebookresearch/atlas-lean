/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalProjectiveExtCoefficientComparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Original free generators retain actual bar-complex coefficient maps

The native free-lift equivalence evaluates the original representation morphism
at a basis generator. Postcomposition by the actual coefficient map therefore
commutes with this equivalence. The native inhomogeneous/bar-complex chart
retains that coefficient square in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory Finsupp

variable {k G : Type u} [CommRing k] [Group G]

/-- **The native free-lift coefficient is the original postcomposition map.**
Fix \(k,G\), original representations \(A,B\), an actual coefficient morphism
\(a:A\to B\), and original free generators \(\alpha\). For an original
\(f:\operatorname{Free}(\alpha)\to A\) and \(i\in\alpha\),
\[\operatorname{freeLift}(fa)(i)=a(\operatorname{freeLift}(f)(i)).\]
Both values use the original basis generator \(\delta_i\delta_1\).

Source: derived here.
-/
theorem originalFreeLiftLEquiv_coefficient_apply {A B : Rep k G}
    (a : A ⟶ B) (α : Type v) (f : Rep.free k G α ⟶ A) (i : α) :
    Rep.freeLiftLEquiv k G α B (f ≫ a) i =
      a.hom (Rep.freeLiftLEquiv k G α A f i) := rfl

/-- **The native inverse free-lift retains the actual original coefficient map.**
For \(k,G,A,B,a,\alpha\) above and an original function \(x:\alpha\to A\),
\[\operatorname{freeLift}^{-1}(x)a
  =\operatorname{freeLift}^{-1}(i\mapsto a(x_i)).\]
This is equality of original representation morphisms, proved by evaluation on
the actual native free generators.

Source: derived here.
-/
theorem originalFreeLiftLEquiv_inverse_coefficient {A B : Rep k G}
    (a : A ⟶ B) (α : Type v) (x : α → A.V) :
    (Rep.freeLiftLEquiv k G α A).symm x ≫ a =
      (Rep.freeLiftLEquiv k G α B).symm (fun i => a.hom (x i)) := by
  apply (Rep.freeLiftLEquiv k G α B).injective
  funext i
  rw [originalFreeLiftLEquiv_coefficient_apply]
  simp only [LinearEquiv.apply_symm_apply]

/-- **The original inhomogeneous/bar chart commutes with the actual coefficient map.**
Fix \(k,G,A,B\) above and the actual original coefficient \(a:A\to B\).
Let \(E_A:C^\bullet(G,A)\simeq\operatorname{Hom}(\operatorname{Bar},A)\)
and \(E_B\) be the existing native charts. Then
\[C^\bullet(a)E_B=E_A\operatorname{Hom}(\operatorname{Bar},a).\]
The square uses the actual native cochain map and original postcomposition;
no chart-naturality result is assumed as a premise.

Source: derived here.
-/
theorem originalBarInhomogeneousCoefficient_chart_square {A B : Rep k G}
    (a : A ⟶ B) :
    groupCohomology.cochainsMap (MonoidHom.id G) a ≫
        (groupCohomology.inhomogeneousCochainsIso B).hom =
      (groupCohomology.inhomogeneousCochainsIso A).hom ≫
        originalProjectiveHomCoefficientMap (R := k) (Rep.barResolution k G) a := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Rep.freeLiftLEquiv k G (Fin n → G) B).symm (fun i => a.hom (x i)) =
    (Rep.freeLiftLEquiv k G (Fin n → G) A).symm x ≫ a
  exact (originalFreeLiftLEquiv_inverse_coefficient a (Fin n → G) x).symm

/-- **The original bar comparison retains the actual native cohomology coefficient.**
For \(k,G,A,B,a\) above and original degree \(n\), let
\(E_A:H^n(G,A)\simeq H^n(\operatorname{Hom}(\operatorname{Bar},A))\)
and \(E_B\) be the native homology maps of the existing bar charts. Then
\[H^n(a)E_B=E_AH^n(\operatorname{Hom}(\operatorname{Bar},a)).\]
This is the actual cochain coefficient square after applying native homology.

Source: derived here.
-/
theorem originalBarCohomologyCoefficient_chart_square {A B : Rep k G}
    (a : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) a n ≫
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso B).hom n =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).hom n ≫
        HomologicalComplex.homologyMap
          (originalProjectiveHomCoefficientMap (R := k) (Rep.barResolution k G) a) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f n)
    (originalBarInhomogeneousCoefficient_chart_square a)

end MathlibExt.OriginalFiniteCyclicCoefficients
