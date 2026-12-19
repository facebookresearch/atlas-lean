/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicZeroDifferentialsCohomology
public import MathlibExt.RepresentationTheory.OriginalZeroDifferentialHomologyCoefficientNaturality

/-!
# Actual finite-cyclic coefficient morphisms retain the original native rows

The original representation coefficient intertwines both the original generator
difference and native norm. It gives native short-complex maps on the original
odd and even rows. On actual zero-differential rows, the native homology charts
retain the original middle coefficient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **The actual original coefficient map intertwines generator differences.**
Fix \(k,G\), original representations \(A,B\), an actual coefficient morphism
\(a:A\to B\), and \(g\in G\). Its original underlying module map satisfies
\[(\rho_A(g)-1)a=a(\rho_B(g)-1).\]
The equality comes from the actual native representation intertwiner.

Source: derived here.
-/
theorem originalCyclicCoefficient_difference_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) :
    ModuleCat.ofHom (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap ≫
        ModuleCat.ofHom a.hom.toLinearMap =
      ModuleCat.ofHom a.hom.toLinearMap ≫
        ModuleCat.ofHom (Rep.applyAsHom B g - 𝟙 B).hom.toLinearMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change a.hom (A.ρ g x - x) = B.ρ g (a.hom x) - a.hom x
  rw [map_sub, Rep.hom_comm_apply]

/-- **The actual original coefficient map intertwines the native norms.**
For the original \(k,G,A,B,a\) above, the original norm maps satisfy
\[N_Aa=aN_B.\]
Both norms are the actual finite sums of original representation actions.

Source: derived here.
-/
theorem originalCyclicCoefficient_norm_square {A B : Rep k G} (a : A ⟶ B) :
    ModuleCat.ofHom A.norm.asHom.hom.toLinearMap ≫ ModuleCat.ofHom a.hom.toLinearMap =
      ModuleCat.ofHom a.hom.toLinearMap ≫ ModuleCat.ofHom B.norm.asHom.hom.toLinearMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f : A ⟶ B => f.hom x) (Rep.norm_comm a)
  change a.hom (A.norm.asHom.hom x) = B.norm.asHom.hom (a.hom x)
  exact h.symm

/-- **An actual original coefficient morphism gives the native odd cyclic row map.**
For \(k,G,A,B,a,g\) above, use the original odd rows
\[A\xrightarrow{\rho_A(g)-1}A\xrightarrow{N_A}A,\qquad
  B\xrightarrow{\rho_B(g)-1}B\xrightarrow{N_B}B.\]
The native short-complex morphism has the original coefficient \(a\) in each
position, with both commuting squares earned from the original maps.

Source: derived here.
-/
def originalOddCyclicCoefficientRowMap {A B : Rep k G} (a : A ⟶ B) (g : G) :
    Rep.FiniteCyclicGroup.subCompNormHom A g ⟶ Rep.FiniteCyclicGroup.subCompNormHom B g :=
  { τ₁ := ModuleCat.ofHom a.hom.toLinearMap
    τ₂ := ModuleCat.ofHom a.hom.toLinearMap
    τ₃ := ModuleCat.ofHom a.hom.toLinearMap
    comm₁₂ := (originalCyclicCoefficient_difference_square a g).symm
    comm₂₃ := (originalCyclicCoefficient_norm_square a).symm }

/-- **An actual original coefficient morphism gives the native even cyclic row map.**
For the original \(k,G,A,B,a,g\), use the native even rows
\[A\xrightarrow{N_A}A\xrightarrow{\rho_A(g)-1}A,\qquad
  B\xrightarrow{N_B}B\xrightarrow{\rho_B(g)-1}B.\]
The original coefficient \(a\) is retained in all three positions.

Source: derived here.
-/
def originalEvenCyclicCoefficientRowMap {A B : Rep k G} (a : A ⟶ B) (g : G) :
    Rep.FiniteCyclicGroup.normHomCompSub A g ⟶ Rep.FiniteCyclicGroup.normHomCompSub B g :=
  { τ₁ := ModuleCat.ofHom a.hom.toLinearMap
    τ₂ := ModuleCat.ofHom a.hom.toLinearMap
    τ₃ := ModuleCat.ofHom a.hom.toLinearMap
    comm₁₂ := (originalCyclicCoefficient_norm_square a).symm
    comm₂₃ := (originalCyclicCoefficient_difference_square a g).symm }

/-- **Actual zero odd-row homology charts retain the original coefficient.**
Fix original \(k,G,A,B,a,g\), with actual identity generator morphisms and zero
native norms on both representations. Let \(E_A,E_B\) be the native homology
charts of the original odd rows. Then
\[H(a_{\mathrm{odd}})E_B=E_Aa.\]
This compares the actual row homology map; global cyclic cohomology-chart
naturality is a separate proof obligation.

Source: derived here.
-/
theorem originalOddCyclicCoefficient_zero_homology_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hDA : Rep.applyAsHom A g = 𝟙 A) (hNA : A.norm.asHom = 0)
    (hDB : Rep.applyAsHom B g = 𝟙 B) (hNB : B.norm.asHom = 0) :
    ShortComplex.homologyMap (originalOddCyclicCoefficientRowMap a g) ≫
        (originalSubNormZeroHomologyIso B g hDB hNB).hom =
      (originalSubNormZeroHomologyIso A g hDA hNA).hom ≫ ModuleCat.ofHom a.hom.toLinearMap := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros (originalOddCyclicCoefficientRowMap a g)
    (by simp [Rep.FiniteCyclicGroup.subCompNormHom, hDA])
    (by simpa [Rep.FiniteCyclicGroup.subCompNormHom] using
      congrArg (fun u : A ⟶ A => ModuleCat.ofHom u.hom.toLinearMap) hNA)
    (by simp [Rep.FiniteCyclicGroup.subCompNormHom, hDB])
    (by simpa [Rep.FiniteCyclicGroup.subCompNormHom] using
      congrArg (fun u : B ⟶ B => ModuleCat.ofHom u.hom.toLinearMap) hNB)).homologyMap_comm

/-- **Actual zero even-row homology charts retain the original coefficient.**
For the same original \(k,G,A,B,a,g\) with identity generator morphisms and zero
native norms, let \(E_A,E_B\) be the native homology charts of the even rows.
Then the actual original coefficient map satisfies
\[H(a_{\mathrm{even}})E_B=E_Aa.\]
Both norm maps and generator differences are the original morphisms of those rows.

Source: derived here.
-/
theorem originalEvenCyclicCoefficient_zero_homology_square {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hDA : Rep.applyAsHom A g = 𝟙 A) (hNA : A.norm.asHom = 0)
    (hDB : Rep.applyAsHom B g = 𝟙 B) (hNB : B.norm.asHom = 0) :
    ShortComplex.homologyMap (originalEvenCyclicCoefficientRowMap a g) ≫
        (originalNormSubZeroHomologyIso B g hDB hNB).hom =
      (originalNormSubZeroHomologyIso A g hDA hNA).hom ≫ ModuleCat.ofHom a.hom.toLinearMap := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros (originalEvenCyclicCoefficientRowMap a g)
    (by simpa [Rep.FiniteCyclicGroup.normHomCompSub] using
      congrArg (fun u : A ⟶ A => ModuleCat.ofHom u.hom.toLinearMap) hNA)
    (by simp [Rep.FiniteCyclicGroup.normHomCompSub, hDA])
    (by simpa [Rep.FiniteCyclicGroup.normHomCompSub] using
      congrArg (fun u : B ⟶ B => ModuleCat.ofHom u.hom.toLinearMap) hNB)
    (by simp [Rep.FiniteCyclicGroup.normHomCompSub, hDB])).homologyMap_comm

end MathlibExt.OriginalFiniteCyclicCoefficients
