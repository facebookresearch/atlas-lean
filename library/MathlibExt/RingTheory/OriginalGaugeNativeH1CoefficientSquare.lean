/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeH1CoefficientComposition

/-!
# Original gauge-class transport commutes with the actual native H1 functor

At an explicit common height, original crossed coefficients map to native
cocycles and through the existing H1 projection. Original principal differences
map to native boundaries, so the original gauge quotient maps to native H1.
The actual coefficient square follows from native H1 projection naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS uH

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original crossed coefficients give actual native cocycles at a chosen height.**
Fix \(H:\mathrm{Type}\,u_H\), a group \(G\), ring \(R\), two-sided ideal \(I\),
and \(v:G\to R^\times\). For \(a\in Z_v\), the actual lifted function
\[\widehat a(\hat g)=\mathrm{up}(a(\mathrm{down}(\hat g)))\]
is a native one-cocycle of the earned common-height representation \(A_{v,H}\).
Its additive law retains the original pointwise ideal values.

Source: derived here.
-/
def originalCrossedNativeCocyclesAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      groupCohomology.cocycles₁ (idealConjugationIntRepAtHeight H I v) where
  toFun a := ⟨fun g => ULift.up (a.val g.down), by
    apply (groupCohomology.mem_cocycles₁_iff _).mpr
    intro g h
    apply ULift.ext
    change a.val (g.down * h.down) =
      unitIdealConjugation I (v g.down) (a.val h.down) + a.val g.down
    simpa only [add_comm] using a.property.2 g.down h.down⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The actual native H1 projection receives those original lifted cocycles.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(H:\mathrm{Type}\,u_H\) specify an auxiliary lift
height; no inhabitant or smallness condition is required.

Source: derived here.
-/
def originalCrossedNativeH1MapAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      groupCohomology.H1 (idealConjugationIntRepAtHeight H I v) :=
  (groupCohomology.H1π (idealConjugationIntRepAtHeight H I v)).hom.toAddMonoidHom.comp
    (originalCrossedNativeCocyclesAtHeight H I v)

/-- **The original principal coefficient maps to zero in actual native H1.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(H:\mathrm{Type}\,u_H\) specify an auxiliary lift
height; no inhabitant or smallness condition is required.
Consequently
\[F_{v,H}(d_vb)=0.\]
No native H1 vanishing or desired boundary result is assumed.

Source: derived here.
-/
theorem originalCrossedNativeH1MapAtHeight_principal (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (b : I) :
    originalCrossedNativeH1MapAtHeight H I v (principalCrossedIdealCoefficientAddMap I v b) =
      0 := by
  apply (groupCohomology.H1π_eq_zero_iff _).mpr
  refine ⟨-ULift.up b, ?_⟩
  funext g
  apply ULift.ext
  change unitIdealConjugation I (v g.down) (-b) - (-b) =
    b - unitIdealConjugation I (v g.down) b
  rw [map_neg]
  abel

/-- **The original gauge quotient maps through the actual native H1 projection.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
def originalGaugeClassToNativeH1AtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range →+
      groupCohomology.H1 (idealConjugationIntRepAtHeight H I v) :=
  QuotientAddGroup.lift (principalCrossedIdealCoefficientAddMap I v).range
    (originalCrossedNativeH1MapAtHeight H I v) (by
      intro a ha
      obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp ha
      exact originalCrossedNativeH1MapAtHeight_principal H I v b)

/-- **The actual native H1 image of original crossed coefficients is natural.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
For the original crossed map \(A_f\), native coefficient map \(H^1(\Phi_f)\),
and \(a\in Z_v\),
\[F_{v_f,R\times H}(A_fa)=H^1(\Phi_f)(F_{v,S\times H}(a)).\]
The proof uses native H1 projection naturality and equality of actual lifted ideal values.

Source: derived here.
-/
theorem originalCrossedNativeH1MapAtHeight_ring_naturality (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedNativeH1MapAtHeight (R × H) J (mappedUnitGroupBase f v)
        (crossedIdealCoefficientRingAddMap I J f h v a) =
      idealCoefficientNativeH1MapAtHeight H I J f h v
        (originalCrossedNativeH1MapAtHeight (S × H) I v a) := by
  change groupCohomology.H1π
      (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v))
      (originalCrossedNativeCocyclesAtHeight (R × H) J (mappedUnitGroupBase f v)
        (crossedIdealCoefficientRingAddMap I J f h v a)) =
    idealCoefficientNativeH1MapAtHeight H I J f h v
      (groupCohomology.H1π (idealConjugationIntRepAtHeight (S × H) I v)
        (originalCrossedNativeCocyclesAtHeight (S × H) I v a))
  rw [idealCoefficientNativeH1MapAtHeight_projection_apply]
  apply congrArg (groupCohomology.H1π
    (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)))
  apply Subtype.ext
  funext g
  rfl

/-- **Original gauge-class coefficient transport commutes with actual native H1.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
theorem originalGaugeClassToNativeH1AtHeight_ring_naturality (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (q : originalCrossedIdealCoefficientAddSubgroup I v ⧸
      (principalCrossedIdealCoefficientAddMap I v).range) :
    originalGaugeClassToNativeH1AtHeight (R × H) J (mappedUnitGroupBase f v)
        (originalCrossedGaugeClassRingMap I J f h v q) =
      idealCoefficientNativeH1MapAtHeight H I J f h v
        (originalGaugeClassToNativeH1AtHeight (S × H) I v q) := by
  refine QuotientAddGroup.induction_on q ?_
  intro a
  exact originalCrossedNativeH1MapAtHeight_ring_naturality H I J f h v a

/-- **Actual original unit-lift classes retain the native coefficient square.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required. Assume every pair of original elements of \(I\) has zero product. Assume every pair of
original elements of \(J\) has zero product.

Source: derived here.
-/
theorem originalUnitLiftGaugeClass_nativeH1_ring_naturality (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ g : G, idealUnitReduction I (m g) = idealUnitReduction I (v g)) :
    originalGaugeClassToNativeH1AtHeight (R × H) J (mappedUnitGroupBase f v)
        (originalUnitLiftGaugeClass J hJ (mappedUnitGroupBase f m) (mappedUnitGroupBase f v)
          (mappedUnitGroupLift_reduction I J f h m v hm)) =
      idealCoefficientNativeH1MapAtHeight H I J f h v
        (originalGaugeClassToNativeH1AtHeight (S × H) I v
          (originalUnitLiftGaugeClass I hI m v hm)) := by
  rw [← originalUnitLiftGaugeClass_ring_naturality I J f h hI hJ m v hm]
  exact originalGaugeClassToNativeH1AtHeight_ring_naturality H I J f h v _

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
