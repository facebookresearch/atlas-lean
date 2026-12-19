/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealGaugeClassNativeH1Comparison
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual original ideal maps present the existing native H0 and H1

Use the original ideal, crossed coefficients and principal map. The explicit
normalization lifts only carriers; native H0 invariants and H1 projection give
the actual sequence H0→I→Z1→H1. Native short-complex exactness characterizes
the original kernels and ranges, with no cohomology factory duplicated.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **The native H0 invariant map gives the actual original ideal inclusion.**
Fix \(G,R,I,v\) with arbitrary group, ring and two-sided ideal. Let
\(\widehat A_v\) be the normalized native integer representation.
The existing H0 invariant isomorphism and actual invariant subtype give
\[j_0:H^0(\widehat A_v)\to_{\mathbb Z}\widehat I.\]
Its values are the actual normalized original fixed ideal coefficients.

Source: derived here.
-/
def originalNativeH0IdealInclusion (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) :
    groupCohomology.H0 (normalizedIdealConjugationIntRep I v) →ₗ[ℤ] ULift.{uG} I :=
  (((normalizedIdealConjugationIntRep I v).ρ.invariants.subtype).toAddMonoidHom.comp
    (groupCohomology.H0Iso (normalizedIdealConjugationIntRep I v)).hom.hom.toAddMonoidHom).
    toIntLinearMap

/-- **The actual original principal map lifts to the common carrier height.**
Fix \(G,R,I,v\) above. The original ideal down map and principal map give
\[\widehat d_v:\widehat I\to_{\mathbb Z}Z_v,\qquad
\widehat d_v(\hat b)=d_v(\mathrm{down}(\hat b)).\]
The scalar linearity is the actual native integer linearity of an additive homomorphism.

Source: derived here.
-/
def originalPrincipalIdealMapLift (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    ULift.{uG} I →ₗ[ℤ] originalCrossedIdealCoefficientAddSubgroup I v :=
  ((principalCrossedIdealCoefficientAddMap I v).comp
    (AddEquiv.ulift : ULift.{uG} I ≃+ I).toAddMonoidHom).toIntLinearMap

/-- **The native H0 fixed coefficient is in the actual principal-map kernel.**
Fix \(G,R,I,v\) above and \(x\in H^0(\widehat A_v)\).
The actual invariant value satisfies
\[\widehat d_v(j_0(x))=0.\]
This is the original fixed-coefficient criterion for the principal map.

Source: derived here.
-/
theorem originalPrincipalIdealMapLift_nativeH0_zero (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ)
    (x : groupCohomology.H0 (normalizedIdealConjugationIntRep I v)) :
    originalPrincipalIdealMapLift I v (originalNativeH0IdealInclusion I v x) = 0 := by
  apply (principalCrossedIdealCoefficientAddMap_eq_zero_iff I v _).mpr
  intro g
  have hg := ((groupCohomology.H0Iso (normalizedIdealConjugationIntRep I v)).hom x).
    property (ULift.up g)
  exact congrArg ULift.down hg

/-- **The actual original maps give the native H0-to-principal short complex.**
Fix \(G,R,I,v\) above. The original fixed and principal coefficients give
\[H^0(\widehat A_v)\xrightarrow{j_0}\widehat I\xrightarrow{\widehat d_v}Z_v.\]
The native short complex uses integer-linear versions of those actual original maps.

Source: derived here.
-/
def originalNativeH0IdealShortComplex (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    ShortComplex (ModuleCat.{max uG uR} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (originalNativeH0IdealInclusion I v))
    (ModuleCat.ofHom (originalPrincipalIdealMapLift I v)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact originalPrincipalIdealMapLift_nativeH0_zero I v x)

/-- **The actual original maps give the native principal-to-H1 short complex.**
Fix \(G,R,I,v\) above. The original principal map and actual native H1 projection give
\[\widehat I\xrightarrow{\widehat d_v}Z_v\xrightarrow{F_v}H^1(\widehat A_v).\]
Native H1 detects original principal coefficients, so the actual composition is zero.

Source: derived here.
-/
def originalIdealNativeH1ShortComplex (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    ShortComplex (ModuleCat.{max uG uR} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (originalPrincipalIdealMapLift I v))
    (ModuleCat.ofHom (originalCrossedNativeH1Map I v).toIntLinearMap) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro b
      apply (originalCrossedNativeH1Map_eq_zero_iff I v _).mpr
      exact AddMonoidHom.mem_range.mpr ⟨b.down, rfl⟩)

/-- **The actual principal-to-H1 presentation is exact in native ModuleCat.**
Fix \(G,R,I,v\) above. The existing native H1 kernel criterion gives
\[\ker(F_v)=\operatorname{range}(\widehat d_v).\]
For a principal coefficient \(d_vb\), its original preimage is \(\mathrm{up}(b)\).
No exactness hypothesis or desired H1 presentation is imposed.

Source: derived here.
-/
theorem originalIdealNativeH1ShortComplex_exact (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : (originalIdealNativeH1ShortComplex I v).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp
    ((originalCrossedNativeH1Map_eq_zero_iff I v a).mp ha)
  exact ⟨ULift.up b, hb⟩

/-- **The actual native H1 presentation ends in an epimorphism.**
Fix \(G,R,I,v\) above. The existing H1 induction theorem and original cocycle comparison give
\[Z_v\xrightarrow{F_v}H^1(\widehat A_v)\quad\text{epimorphic}.\]
The conclusion follows from the proved actual representative surjectivity.

Source: derived here.
-/
theorem originalIdealNativeH1ShortComplex_epi (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : Epi (originalIdealNativeH1ShortComplex I v).g := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact originalCrossedNativeH1Map_surjective I v

/-- **The original principal-map kernel is exactly the image of native H0.**
Fix \(G,R,I,v\) above. For \(\hat b\in\widehat I\) with \(\widehat d_v(\hat b)=0\),
the original fixed-coefficient criterion gives an actual native invariant.
The inverse native H0 invariant isomorphism supplies its preimage, so
\[\ker(\widehat d_v)=\operatorname{range}(j_0).\]
No fixed-point outcome is assumed for the original coefficient.

Source: derived here.
-/
theorem originalNativeH0IdealShortComplex_exact (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : (originalNativeH0IdealShortComplex I v).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro b hb
  have hfix := (principalCrossedIdealCoefficientAddMap_eq_zero_iff I v b.down).mp hb
  have hinv : b ∈ (normalizedIdealConjugationIntRep I v).ρ.invariants := by
    intro g
    apply ULift.ext
    exact hfix g.down
  let e := groupCohomology.H0Iso (normalizedIdealConjugationIntRep I v)
  refine ⟨e.inv ⟨b, hinv⟩, ?_⟩
  have h := e.toLinearEquiv.apply_symm_apply ⟨b, hinv⟩
  exact congrArg Subtype.val h

/-- **The actual original native H0 ideal inclusion is monomorphic.**
Fix \(G,R,I,v\) above. The native H0 invariant isomorphism is injective,
and the original invariant subtype retains its coefficient. Therefore
\[H^0(\widehat A_v)\xrightarrow{j_0}\widehat I\quad\text{is monomorphic}.\]
The statement uses actual native maps, not an assumed H0 identification.

Source: derived here.
-/
theorem originalNativeH0IdealShortComplex_mono (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : Mono (originalNativeH0IdealShortComplex I v).f := by
  apply (ModuleCat.mono_iff_injective _).mpr
  exact Subtype.val_injective.comp
    (groupCohomology.H0Iso (normalizedIdealConjugationIntRep I v)).toLinearEquiv.injective

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
