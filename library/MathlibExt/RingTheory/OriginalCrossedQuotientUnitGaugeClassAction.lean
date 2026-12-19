/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedGaugeClassCoefficientTransport
public import MathlibExt.RingTheory.QuotientUnitIdealActionCoefficientNaturality

/-!
# Original quotient units act on actual crossed gauge classes and retain ring coefficients

A quotient unit that commutes with the original quotient representation acts on
crossed coefficients by the existing actual quotient-unit ideal action. The actual
principal range is preserved, so the action descends to the native gauge quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {G : Type uG} [Group G] {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The actual quotient-unit action commutes with original representation conjugation.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
Write \(C_q\) for the existing actual quotient-unit action on \(I\).
For every \(b\in I,x\in G\),
\[C_q(v(x)bv(x)^{-1})=v(x)C_q(b)v(x)^{-1}.\]
This follows from actual commutation of the two original quotient units.

Source: derived here.
-/
theorem quotientUnitIdealAction_originalRepresentation_commute
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) (x : G) (b : I) :
    quotientUnitIdealAction I hI q (unitIdealConjugation I (v x) b) =
      unitIdealConjugation I (v x) (quotientUnitIdealAction I hI q b) := by
  have h := congrArg (fun r => quotientUnitIdealAction I hI r b) (hq x).eq
  simpa only [quotientUnitIdealAction_mul I hI q (idealUnitReduction I (v x)),
    quotientUnitIdealAction_mul I hI (idealUnitReduction I (v x)) q, AddEquiv.trans_apply,
    quotientUnitIdealAction_reduction I hI (v x)] using h

/-- **An original commuting quotient unit acts additively on the actual crossed subgroup.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
For \(a\in Z_v\), the original pointwise coefficient is
\[(Q_qa)(x)=C_q(a(x)).\]
The existing additive action and the earned conjugation square make \(Q_q:Z_v\to^+Z_v\)
an actual additive homomorphism of the original crossed subgroup.

Source: derived here.
-/
def originalCrossedQuotientUnitAddMap (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      originalCrossedIdealCoefficientAddSubgroup I v where
  toFun a := ⟨fun x => quotientUnitIdealAction I hI q (a.val x), by
    constructor
    · change quotientUnitIdealAction I hI q (a.val 1) = 0
      rw [a.property.1, map_zero]
    · intro x y
      change quotientUnitIdealAction I hI q (a.val (x * y)) =
        quotientUnitIdealAction I hI q (a.val x) +
          unitIdealConjugation I (v x) (quotientUnitIdealAction I hI q (a.val y))
      rw [a.property.2, map_add, quotientUnitIdealAction_originalRepresentation_commute]⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    funext x
    exact map_add _ _ _

/-- **The original quotient-unit action retains the actual principal map.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.

Source: derived here.
-/
theorem originalCrossedQuotientUnitAddMap_principal (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    (originalCrossedQuotientUnitAddMap I hI v q hq).comp
        (principalCrossedIdealCoefficientAddMap I v) =
      (principalCrossedIdealCoefficientAddMap I v).comp
        (quotientUnitIdealAction I hI q).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro b
  apply Subtype.ext
  funext x
  change quotientUnitIdealAction I hI q (b - unitIdealConjugation I (v x) b) =
    quotientUnitIdealAction I hI q b -
      unitIdealConjugation I (v x) (quotientUnitIdealAction I hI q b)
  rw [map_sub, quotientUnitIdealAction_originalRepresentation_commute]

/-- **The original quotient-unit action preserves the actual principal range.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
Then
\[Q_q(\operatorname{range}d_v)\subseteq\operatorname{range}d_v.\]
The actual original coefficient of the image principal element is \(C_qb\).

Source: derived here.
-/
theorem originalCrossedQuotientUnitAddMap_principalRange (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    (principalCrossedIdealCoefficientAddMap I v).range ≤
      (principalCrossedIdealCoefficientAddMap I v).range.comap
        (originalCrossedQuotientUnitAddMap I hI v q hq) := by
  intro a ha
  obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp ha
  apply AddMonoidHom.mem_range.mpr
  refine ⟨quotientUnitIdealAction I hI q b, ?_⟩
  exact (congrArg (fun k => k b)
    (originalCrossedQuotientUnitAddMap_principal I hI v q hq)).symm

/-- **The original commuting quotient unit acts on the actual native gauge quotient.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
The earned principal-range inclusion gives
\[\overline Q_q:Z_v/\operatorname{range}d_v\to^+Z_v/\operatorname{range}d_v,
\qquad[a]\mapsto[Q_qa].\]
The action uses the existing original quotient-unit ideal map and native quotient factory.

Source: derived here.
-/
def originalCrossedQuotientUnitGaugeClassMap (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range →+
      originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range :=
  QuotientAddGroup.map (principalCrossedIdealCoefficientAddMap I v).range
    (principalCrossedIdealCoefficientAddMap I v).range
    (originalCrossedQuotientUnitAddMap I hI v q hq)
    (originalCrossedQuotientUnitAddMap_principalRange I hI v q hq)

/-- **Actual ring coefficients retain the original quotient-unit commutation condition.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
If \(q\) commutes with each \(\overline{v(x)}\), its actual quotient-unit
image \(q_f\) commutes with every \(\overline{v_f(x)}\).
This is original quotient multiplication transported through the native coefficient map.

Source: derived here.
-/
theorem quotientUnitCoefficientMap_originalRepresentation_commute
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    ∀ x : G, Commute (quotientUnitCoefficientMap I J f h q)
      (idealUnitReduction J (mappedUnitGroupBase f v x)) := by
  intro x
  change Commute (quotientUnitCoefficientMap I J f h q)
    (idealUnitReduction J (Units.map f.toMonoidHom (v x)))
  rw [unitReduction_coefficient_square I J f h (v x)]
  change quotientUnitCoefficientMap I J f h q *
      quotientUnitCoefficientMap I J f h (idealUnitReduction I (v x)) =
    quotientUnitCoefficientMap I J f h (idealUnitReduction I (v x)) *
      quotientUnitCoefficientMap I J f h q
  rw [← map_mul, (hq x).eq, map_mul]

/-- **Actual ring coefficients commute with the original crossed quotient-unit action.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
Assume every pair of elements of \(I\) has zero product. Assume the same pairwise-zero product
condition in \(J\).
The actual target commutation is earned from the original quotient square, and
\[A_f\circ Q_q=Q_{q_f}\circ A_f.\]
This equality of additive maps retains original ideal values and unit action order.

Source: derived here.
-/
theorem originalCrossedQuotientUnitAddMap_ring_naturality
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    (crossedIdealCoefficientRingAddMap I J f h v).comp
        (originalCrossedQuotientUnitAddMap I hI v q hq) =
      (originalCrossedQuotientUnitAddMap J hJ (mappedUnitGroupBase f v)
        (quotientUnitCoefficientMap I J f h q)
        (quotientUnitCoefficientMap_originalRepresentation_commute I J f h v q hq)).comp
        (crossedIdealCoefficientRingAddMap I J f h v) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext x
  exact quotientUnitIdealAction_coefficient_naturality I J f h hI hJ q (a.val x)

end MathlibExt.UnitGroupLiftReconstruction
