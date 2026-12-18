/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedIdealGaugeQuotient

/-!
# Actual ring coefficients and original group restriction descend to native gauge classes

The original principal-map squares imply actual range inclusions. Native additive
quotient maps therefore transport crossed-coefficient classes, and retain the
original recovered gauge class of every original quotient lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original ring coefficient maps the actual principal range into the target range.**
Fix groups \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
For the native crossed map \(A_f\) and principal maps \(d_v,d_{v_f}\),
\[A_f(\operatorname{range}d_v)\subseteq\operatorname{range}d_{v_f}.\]
Each original \(d_vb\) maps to the actual \(d_{v_f}(f_Ib)\).

Source: derived here.
-/
theorem principalCrossedIdealRange_ringMap (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    (principalCrossedIdealCoefficientAddMap I v).range ≤
      (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range.comap
        (crossedIdealCoefficientRingAddMap I J f h v) := by
  intro a ha
  obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp ha
  apply AddMonoidHom.mem_range.mpr
  refine ⟨idealCoefficientAddMap I J f h b, ?_⟩
  exact (congrArg (fun k => k b)
    (principalCrossedIdealCoefficientAddMap_ring_naturality I J f h v)).symm

/-- **Actual coefficient rings induce the original native crossed-gauge quotient map.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
def originalCrossedGaugeClassRingMap (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range →+
      originalCrossedIdealCoefficientAddSubgroup J (mappedUnitGroupBase f v) ⧸
        (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range :=
  QuotientAddGroup.map (principalCrossedIdealCoefficientAddMap I v).range
    (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range
    (crossedIdealCoefficientRingAddMap I J f h v) (principalCrossedIdealRange_ringMap I J f h v)

/-- **The actual quotient ring map retains every original crossed-coefficient class.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem originalCrossedGaugeClassRingMap_class (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedGaugeClassRingMap I J f h v (originalCrossedIdealGaugeClassMap I v a) =
      originalCrossedIdealGaugeClassMap J (mappedUnitGroupBase f v)
        (crossedIdealCoefficientRingAddMap I J f h v a) := rfl

/-- **Original group restriction carries actual principal coefficients to principal coefficients.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
\(k:H\to G\), and \(v:G\to R^\times\). Then
\[A_k(\operatorname{range}d_v)\subseteq\operatorname{range}d_{v\circ k}.\]
The original ideal coefficient \(b\) remains unchanged in this range inclusion.

Source: derived here.
-/
theorem principalCrossedIdealRange_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (k : H →* G) (v : G →* Rˣ) :
    (principalCrossedIdealCoefficientAddMap I v).range ≤
      (principalCrossedIdealCoefficientAddMap I (v.comp k)).range.comap
        (crossedIdealCoefficientGroupRestrictionAddMap I k v) := by
  intro a ha
  obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp ha
  exact AddMonoidHom.mem_range.mpr ⟨b, rfl⟩

/-- **Original group restriction induces the actual native gauge quotient map.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(H\) be a group and \(k:H\to G\) the original group homomorphism. Write \(v:G\to R^\times\) for
the original unit representation.

Source: derived here.
-/
def originalCrossedGaugeClassGroupRestriction (I : Ideal R) [I.IsTwoSided]
    (k : H →* G) (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range →+
      originalCrossedIdealCoefficientAddSubgroup I (v.comp k) ⧸
        (principalCrossedIdealCoefficientAddMap I (v.comp k)).range :=
  QuotientAddGroup.map (principalCrossedIdealCoefficientAddMap I v).range
    (principalCrossedIdealCoefficientAddMap I (v.comp k)).range
    (crossedIdealCoefficientGroupRestrictionAddMap I k v)
    (principalCrossedIdealRange_groupRestriction I k v)

/-- **The actual recovered unit-lift gauge class is natural in original ring coefficients.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
Assume every pair of elements of \(I\) has zero product. Assume the same pairwise-zero product
condition in \(J\).

Source: derived here.
-/
theorem originalUnitLiftGaugeClass_ring_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) :
    originalCrossedGaugeClassRingMap I J f h v (originalUnitLiftGaugeClass I hI m v hm) =
      originalUnitLiftGaugeClass J hJ (mappedUnitGroupBase f m) (mappedUnitGroupBase f v)
        (mappedUnitGroupLift_reduction I J f h m v hm) := by
  apply congrArg (originalCrossedIdealGaugeClassMap J (mappedUnitGroupBase f v))
  apply Subtype.ext
  funext x
  exact actualUnitLiftIdealCoefficient_naturality I J f h hI hJ m v hm x

/-- **The actual recovered gauge class is natural in original group restriction.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(H\) be a group and \(k:H\to G\) the original group homomorphism. Write \(v:G\to R^\times\) for
the original unit representation. Assume every pair of elements of \(I\) has zero product.

Source: derived here.
-/
theorem originalUnitLiftGaugeClass_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (k : H →* G) (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) :
    originalCrossedGaugeClassGroupRestriction I k v (originalUnitLiftGaugeClass I hI m v hm) =
      originalUnitLiftGaugeClass I hI (m.comp k) (v.comp k) (fun y => hm (k y)) := by
  apply congrArg (originalCrossedIdealGaugeClassMap I (v.comp k))
  apply Subtype.ext
  funext y
  exact (actualUnitLiftIdealCoefficient_groupRestriction I hI k m v hm y).symm

end MathlibExt.UnitGroupLiftReconstruction
