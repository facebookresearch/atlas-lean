/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeCocycleUniverseComparison

/-!
# Original ideal gauge classes map through the actual native H1 projection

The explicit cocycle comparison composes with Mathlib's existing H1π. Its
kernel is the original principal range, by the native boundary criterion.
The native H1 induction theorem gives surjectivity; the existing additive
quotient first-isomorphism theorem gives the specific model comparison.
No new H1 type, complex, or generic cohomology factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **The actual native H1 projection receives original crossed ideal coefficients.**
Fix an arbitrary group \(G\), ring \(R\), two-sided ideal \(I\), and
\(v:G\to R^\times\), with independent universes. Let \(\widehat A_v\)
be the explicit common-height native integer representation and \(E_v\)
the original-to-native cocycle comparison. Define
\[F_v:Z_v\to^+H^1(\widehat A_v),\qquad F_v(a)=H1\pi(E_va).\]
The codomain and projection are Mathlib's existing native cohomology objects.

Source: derived here.
-/
def originalCrossedNativeH1Map (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      groupCohomology.H1 (normalizedIdealConjugationIntRep I v) :=
  (groupCohomology.H1π (normalizedIdealConjugationIntRep I v)).hom.toAddMonoidHom.comp
    (originalCrossedNativeCocyclesEquiv I v).toAddMonoidHom

/-- **The native H1 map is zero exactly on the original principal range.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalCrossedNativeH1Map_eq_zero_iff (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedNativeH1Map I v a = 0 ↔
      a ∈ (principalCrossedIdealCoefficientAddMap I v).range := by
  change groupCohomology.H1π (normalizedIdealConjugationIntRep I v)
      (originalCrossedNativeCocyclesEquiv I v a) = 0 ↔ _
  rw [groupCohomology.H1π_eq_zero_iff]
  exact originalCrossedNativeCocyclesEquiv_boundary_iff I v a

/-- **Native H1 equality detects the actual original principal difference.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalCrossedNativeH1Map_eq_iff (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a b : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedNativeH1Map I v a = originalCrossedNativeH1Map I v b ↔
      a - b ∈ (principalCrossedIdealCoefficientAddMap I v).range := by
  rw [← sub_eq_zero, ← map_sub, originalCrossedNativeH1Map_eq_zero_iff]

/-- **The native H1 map has exactly the original principal-range kernel.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalCrossedNativeH1Map_ker (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    (originalCrossedNativeH1Map I v).ker =
      (principalCrossedIdealCoefficientAddMap I v).range := by
  apply AddSubgroup.ext
  intro a
  exact originalCrossedNativeH1Map_eq_zero_iff I v a

/-- **Every actual native H1 class comes from original crossed ideal coefficients.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalCrossedNativeH1Map_surjective (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : Function.Surjective (originalCrossedNativeH1Map I v) := by
  intro x
  refine groupCohomology.H1_induction_on x ?_
  intro f
  refine ⟨(originalCrossedNativeCocyclesEquiv I v).symm f, ?_⟩
  change groupCohomology.H1π (normalizedIdealConjugationIntRep I v)
      (originalCrossedNativeCocyclesEquiv I v
        ((originalCrossedNativeCocyclesEquiv I v).symm f)) =
    groupCohomology.H1π (normalizedIdealConjugationIntRep I v) f
  rw [AddEquiv.apply_symm_apply]

/-- **Original gauge classes have an actual comparison with the existing native H1.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
def originalGaugeClassNativeH1Equiv (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range ≃+
      groupCohomology.H1 (normalizedIdealConjugationIntRep I v) :=
  QuotientAddGroup.liftEquiv (principalCrossedIdealCoefficientAddMap I v).range
    (originalCrossedNativeH1Map_surjective I v) (originalCrossedNativeH1Map_ker I v).symm

/-- **The gauge-class comparison retains the actual native H1 representative.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalGaugeClassNativeH1Equiv_class (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalGaugeClassNativeH1Equiv I v (originalCrossedIdealGaugeClassMap I v a) =
      originalCrossedNativeH1Map I v a := rfl

/-- **Original unit-group lifts give actual native H1 classes.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
The recovered original crossed coefficient \(a_{m,v}(g)=m(g)v(g)^{-1}-1\) defines
\[[m]_{\mathrm{native}}=F_v(a_{m,v})\in H^1(\widehat A_v).\]
The actual native H1 projection receives the original coefficient and its earned laws.

Source: derived here.
-/
def originalUnitLiftNativeH1Class (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ g : G, idealUnitReduction I (m g) = idealUnitReduction I (v g)) :
    groupCohomology.H1 (normalizedIdealConjugationIntRep I v) :=
  originalCrossedNativeH1Map I v
    ⟨actualUnitLiftIdealCoefficient I hI m v hm,
      actualUnitLiftIdealCoefficient_one I hI m v hm,
      actualUnitLiftIdealCoefficient_crossed I hI m v hm⟩

/-- **The original lift gauge quotient maps to its actual native H1 class.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
For the original recovered-coefficient gauge class \([m]_v\),
\[C_v([m]_v)=[m]_{\mathrm{native}}.\]
The equality retains the original pointwise coefficient, its native cocycle image,
and the existing native H1 projection.

Source: derived here.
-/
theorem originalGaugeClassNativeH1Equiv_unitLift (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ g : G, idealUnitReduction I (m g) = idealUnitReduction I (v g)) :
    originalGaugeClassNativeH1Equiv I v (originalUnitLiftGaugeClass I hI m v hm) =
      originalUnitLiftNativeH1Class I hI m v hm := rfl

/-- **Actual native H1 equality classifies original invisible kernel-unit gauges.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.

Source: derived here.
-/
theorem originalUnitGroupKernelGauge_exists_iff_nativeH1_eq
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m n v : G →* Rˣ)
    (hm : ∀ g : G, idealUnitReduction I (m g) = idealUnitReduction I (v g))
    (hn : ∀ g : G, idealUnitReduction I (n g) = idealUnitReduction I (v g)) :
    (∃ b : I, originalUnitGroupKernelGauge I hI b m = n) ↔
      originalUnitLiftNativeH1Class I hI n v hn = originalUnitLiftNativeH1Class I hI m v hm := by
  rw [originalUnitGroupKernelGauge_exists_iff_class_eq I hI m n v hm hn]
  change originalUnitLiftGaugeClass I hI n v hn = originalUnitLiftGaugeClass I hI m v hm ↔
    originalGaugeClassNativeH1Equiv I v (originalUnitLiftGaugeClass I hI n v hn) =
      originalGaugeClassNativeH1Equiv I v (originalUnitLiftGaugeClass I hI m v hm)
  exact (originalGaugeClassNativeH1Equiv I v).injective.eq_iff.symm

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
