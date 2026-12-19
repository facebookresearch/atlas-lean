/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Finite-cyclic higher classes from actual zero native differentials

The native cyclic resolution gives an alternating short-complex description of
cohomology. When the original generator difference and original norm both vanish,
native zero-differential homology data identifies every positive-degree group
with the original coefficient module. No new periodic complex is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **The actual zero generator difference has original coefficient homology.**
Fix a commutative coefficient ring (k), a finite commutative group (G), a
representation (A), and an original \(g\in G\). Suppose the actual native
generator morphism is the identity and the actual native norm is zero.
For the original odd-degree short complex,
\[H(A\xrightarrow{\rho(g)-1}A\xrightarrow{N}A)\simeq A.\]
The isomorphism is native zero-differential homology data on that original row.

Source: derived here.
-/
def originalSubNormZeroHomologyIso (A : Rep k G) (g : G)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0) :
    (Rep.FiniteCyclicGroup.subCompNormHom A g).homology ≅ ModuleCat.of k A.V :=
  (ShortComplex.LeftHomologyData.ofZeros
    (Rep.FiniteCyclicGroup.subCompNormHom A g)
    (by simpa only [Rep.FiniteCyclicGroup.subCompNormHom, hD, sub_self])
    (by simpa only [Rep.FiniteCyclicGroup.subCompNormHom] using
      congrArg (fun u : A ⟶ A => ModuleCat.ofHom u.hom.toLinearMap) hN)).homologyIso

/-- **The actual zero norm has original coefficient homology.**
For (k,G,A,g,h_D,h_N) above, the native even-degree row gives
\[H(A\xrightarrow{N}A\xrightarrow{\rho(g)-1}A)\simeq A.\]
Its source, middle and target are the original coefficient module, and the
isomorphism uses the same native zero-differential homology data.

Source: derived here.
-/
def originalNormSubZeroHomologyIso (A : Rep k G) (g : G)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0) :
    (Rep.FiniteCyclicGroup.normHomCompSub A g).homology ≅ ModuleCat.of k A.V :=
  (ShortComplex.LeftHomologyData.ofZeros
    (Rep.FiniteCyclicGroup.normHomCompSub A g)
    (by simpa only [Rep.FiniteCyclicGroup.normHomCompSub] using
      congrArg (fun u : A ⟶ A => ModuleCat.ofHom u.hom.toLinearMap) hN)
    (by simpa only [Rep.FiniteCyclicGroup.normHomCompSub, hD, sub_self])).homologyIso

/-- **Original odd-degree cohomology recovers every coefficient class.**
Fix (k,G,A,g) above, with (g) generating (G), and assume the actual native
generator difference and norm are zero. For an odd original degree (n),
\[H^n(G,A)\simeq A.\]
The map first uses the existing native finite-cyclic cohomology chart, then the
zero-differential homology chart on the original row.

Source: derived here.
-/
def originalOddCoefficientCohomologyIso (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0)
    (n : ℕ) (hn : Odd n) : groupCohomology A n ≅ ModuleCat.of k A.V :=
  Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg n hn ≪≫
    originalSubNormZeroHomologyIso A g hD hN

/-- **Original positive even-degree cohomology recovers every coefficient class.**
For (k,G,A,g,h_G,h_D,h_N) above and a positive even original degree (n),
\[H^n(G,A)\simeq A.\]
The positivity condition selects the actual native even-degree cyclic chart;
no vanishing or desired cohomology isomorphism is assumed.

Source: derived here.
-/
def originalEvenCoefficientCohomologyIso (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0)
    (n : ℕ) [NeZero n] (hn : Even n) : groupCohomology A n ≅ ModuleCat.of k A.V :=
  Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg n hn ≪≫
    originalNormSubZeroHomologyIso A g hD hN

/-- **Actual zero native differentials recover all positive-degree classes.**
For the same original cyclic group and coefficient data, every positive (n)
has the original coefficient chart
\[H^n(G,A)\simeq A.\]
The chart retains the original parity-dependent native cyclic resolution map.
The norm and generator assumptions concern the original morphisms themselves.

Source: derived here.
-/
def originalPositiveCoefficientCohomologyIso (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0)
    (n : ℕ) (hn : 0 < n) : groupCohomology A n ≅ ModuleCat.of k A.V := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rcases Nat.even_or_odd n with he | ho
  · exact originalEvenCoefficientCohomologyIso A g hg hD hN n he
  · exact originalOddCoefficientCohomologyIso A g hg hD hN n ho

/-- **Actual higher-degree zero objects detect the original coefficient module.**
Fix (k,G,A,g,h_G,h_D,h_N,n>0) above. The original coefficient chart gives
\[H^n(G,A)\text{ is zero}\ \Longleftrightarrow\ A\text{ is zero}.\]
Thus an actual nonzero original coefficient module yields nonzero cohomology in
every positive degree under these earned differential conditions.

Source: derived here.
-/
theorem originalPositiveCohomology_isZero_iff (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hD : Rep.applyAsHom A g = 𝟙 A) (hN : A.norm.asHom = 0)
    (n : ℕ) (hn : 0 < n) :
    IsZero (groupCohomology A n) ↔ IsZero (ModuleCat.of k A.V) :=
  (originalPositiveCoefficientCohomologyIso A g hg hD hN n hn).isZero_iff

end MathlibExt.OriginalFiniteCyclicCoefficients
