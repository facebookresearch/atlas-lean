/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedQuotientUnitGaugeClassAction
public import Mathlib.Tactic.Group

/-!
# Original quotient-unit products and inverses retain the actual crossed gauge action

The actual quotient commutation condition is preserved under original products and
inverses. Native ideal-action laws therefore give identity, ordered composition and
actual inverse maps on the crossed subgroup and its original gauge quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **Original quotient commutation is retained by actual unit products.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem originalQuotientUnitRepresentationCommute_mul (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (q r : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x)))
    (hr : ∀ x : G, Commute r (idealUnitReduction I (v x))) :
    ∀ x : G, Commute (q * r) (idealUnitReduction I (v x)) := by
  intro x
  change (q * r) * idealUnitReduction I (v x) = idealUnitReduction I (v x) * (q * r)
  calc
    _ = q * (r * idealUnitReduction I (v x)) := mul_assoc _ _ _
    _ = q * (idealUnitReduction I (v x) * r) := by rw [(hr x).eq]
    _ = (q * idealUnitReduction I (v x)) * r := (mul_assoc _ _ _).symm
    _ = (idealUnitReduction I (v x) * q) * r := by rw [(hq x).eq]
    _ = _ := mul_assoc _ _ _

/-- **Original quotient commutation is retained by the actual unit inverse.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem originalQuotientUnitRepresentationCommute_inv (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    ∀ x : G, Commute q⁻¹ (idealUnitReduction I (v x)) := by
  intro x
  change q⁻¹ * idealUnitReduction I (v x) = idealUnitReduction I (v x) * q⁻¹
  apply mul_left_cancel (a := q)
  calc
    _ = idealUnitReduction I (v x) := by group
    _ = q * (idealUnitReduction I (v x) * q⁻¹) := by
      rw [← mul_assoc, (hq x).eq]
      group

/-- **The original identity quotient unit acts as the actual crossed-subgroup identity.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.

Source: derived here.
-/
theorem originalCrossedQuotientUnitAddMap_one (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (v : G →* Rˣ)
    (h1 : ∀ x : G, Commute (1 : (R ⧸ I)ˣ) (idealUnitReduction I (v x))) :
    originalCrossedQuotientUnitAddMap I hI v 1 h1 = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext x
  change quotientUnitIdealAction I hI 1 (a.val x) = a.val x
  rw [quotientUnitIdealAction_one]

/-- **The actual crossed action retains the original ordered quotient-unit product.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
The induced maps satisfy
\[Q_q\circ Q_r=Q_{qr}.\]
The original unit order \(qr\) is retained; no commutation between \(q\) and \(r\) is required.

Source: derived here.
-/
theorem originalCrossedQuotientUnitAddMap_comp (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q r : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x)))
    (hr : ∀ x : G, Commute r (idealUnitReduction I (v x))) :
    (originalCrossedQuotientUnitAddMap I hI v q hq).comp
        (originalCrossedQuotientUnitAddMap I hI v r hr) =
      originalCrossedQuotientUnitAddMap I hI v (q * r)
        (originalQuotientUnitRepresentationCommute_mul I v q r hq hr) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext x
  exact (congrArg (fun e : I ≃+ I => e (a.val x))
    (quotientUnitIdealAction_mul I hI q r)).symm

/-- **The original commuting quotient unit gives an actual crossed-subgroup automorphism.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
The original pointwise map \(a(x)\mapsto C_q(a(x))\) is an additive equivalence
\[Z_v\simeq^+Z_v.\]
Its actual inverse is \(C_{q^{-1}}\) on each original coefficient; both inverse laws
follow from the original native quotient-unit product law.

Source: derived here.
-/
def originalCrossedQuotientUnitAddEquiv (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x))) :
    originalCrossedIdealCoefficientAddSubgroup I v ≃+
      originalCrossedIdealCoefficientAddSubgroup I v where
  toFun := originalCrossedQuotientUnitAddMap I hI v q hq
  invFun := originalCrossedQuotientUnitAddMap I hI v q⁻¹
    (originalQuotientUnitRepresentationCommute_inv I v q hq)
  left_inv a := by
    apply Subtype.ext
    funext x
    have h := congrArg (fun e : I ≃+ I => e (a.val x))
      (quotientUnitIdealAction_mul I hI q⁻¹ q)
    simpa only [inv_mul_cancel, quotientUnitIdealAction_one, AddEquiv.refl_apply,
      AddEquiv.trans_apply] using h.symm
  right_inv a := by
    apply Subtype.ext
    funext x
    have h := congrArg (fun e : I ≃+ I => e (a.val x))
      (quotientUnitIdealAction_mul I hI q q⁻¹)
    simpa only [mul_inv_cancel, quotientUnitIdealAction_one, AddEquiv.refl_apply,
      AddEquiv.trans_apply] using h.symm
  map_add' a b := (originalCrossedQuotientUnitAddMap I hI v q hq).map_add a b

/-- **Original quotient-unit products retain the actual gauge quotient action.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.

Source: derived here.
-/
theorem originalCrossedQuotientUnitGaugeClassMap_comp (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q r : (R ⧸ I)ˣ)
    (hq : ∀ x : G, Commute q (idealUnitReduction I (v x)))
    (hr : ∀ x : G, Commute r (idealUnitReduction I (v x))) :
    (originalCrossedQuotientUnitGaugeClassMap I hI v q hq).comp
        (originalCrossedQuotientUnitGaugeClassMap I hI v r hr) =
      originalCrossedQuotientUnitGaugeClassMap I hI v (q * r)
        (originalQuotientUnitRepresentationCommute_mul I v q r hq hr) := by
  apply AddMonoidHom.ext
  intro z
  refine QuotientAddGroup.induction_on z ?_
  intro a
  apply congrArg (originalCrossedIdealGaugeClassMap I v)
  exact congrArg (fun k => k a) (originalCrossedQuotientUnitAddMap_comp I hI v q r hq hr)

/-- **The original identity quotient unit acts trivially on actual gauge classes.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.

Source: derived here.
-/
theorem originalCrossedQuotientUnitGaugeClassMap_one (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (v : G →* Rˣ)
    (h1 : ∀ x : G, Commute (1 : (R ⧸ I)ˣ) (idealUnitReduction I (v x))) :
    originalCrossedQuotientUnitGaugeClassMap I hI v 1 h1 = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro z
  refine QuotientAddGroup.induction_on z ?_
  intro a
  apply congrArg (originalCrossedIdealGaugeClassMap I v)
  exact congrArg (fun k => k a) (originalCrossedQuotientUnitAddMap_one I hI v h1)

end MathlibExt.UnitGroupLiftReconstruction
