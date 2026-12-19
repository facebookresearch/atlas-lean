/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.Quotient.IntegralTwoRelationEndPairs
public import Mathlib.Data.ZMod.Basic

/-!
# Actual quotient coefficient actions retain nonzero values and ordered products

The original coefficient quotient is Z^2/range(diag(8,4)). Its first
coordinate detector takes values in Z/8 and kills the actual relation
image. The actual twice-first-generator class is therefore nonzero.

The upper coefficient action sends the second original class to this
nonzero value, while the two ordered coefficient products differ on the
first class. Nilpotency is transported by the earned original relation ring action.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped Matrix
open MathlibExt.FiniteRelationCoefficient

namespace MathlibExtTest.IntegralTwoRelationQuotientControls

open IntegralTwoRelationEndPairs

/-- **The original finite presented coefficient quotient is explicit.**
The module is \(C=V/\operatorname{range}(A)\), for the original \(A=\operatorname{diag}(8,4)\).

**Context.** Native finite matrix relation presentation proves this
actual coefficient module is finitely presented; no abstract expected quotient is selected.

Source: derived here. -/
abbrev C := V ⧸ LinearMap.range A

/-- **The original first-coordinate detector is integer-linear.**
The map \(p:V\to\mathbb Z/8\) sends \(v\) to the residue of \(v_0\).

**Context.** Native integer residue and original coordinate projection
give the actual detector, before any class nonzero assertion.

Source: derived here. -/
def detectorEight : V →ₗ[ℤ] ZMod 8 :=
  (Int.castAddHom (ZMod 8)).toIntLinearMap.comp (LinearMap.proj 0)

/-- **The actual first-coordinate detector kills every original relation.**
One has \(\operatorname{range}(A)\le\ker(p)\).

**Context.** The original first coordinate of \(A(v)\) is \(8v_0\),
whose actual residue modulo eight is zero.

Source: derived here. -/
theorem detectorEight_kills_relations : LinearMap.range A ≤ LinearMap.ker detectorEight := by
  rintro v ⟨w,rfl⟩
  change ((A w 0 : ℤ) : ZMod 8) = 0
  have h : A w 0 = (8 : ℤ) * w 0 := by
    simp [A,matrixRelation,relationMatrix,Matrix.toLin'_apply,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two]
  rw [h,Int.cast_mul,show (8 : ZMod 8) = 0 from by decide,zero_mul]

/-- **The original coefficient quotient has an earned actual detector.**
The map \(\bar p:C\to\mathbb Z/8\) sends \([v]\) to \(p(v)\).

**Context.** Native liftQ uses the proved original relation-killing
property, not an assumed class-readout or nonzero value.

Source: derived here. -/
def quotientDetector : C →ₗ[ℤ] ZMod 8 :=
  (LinearMap.range A).liftQ detectorEight detectorEight_kills_relations

/-- **The actual twice-first-generator quotient class is nonzero.**
One has \([2g_0]\ne0\) in the original coefficient quotient \(C\).

**Context.** The original detector sends this class to the nonzero
actual residue two modulo eight; a zero class would have detector value zero.

Source: derived here. -/
theorem twice_gen0_class_nonzero :
    (Submodule.Quotient.mk ((2 : ℤ) • gen0) : C) ≠ 0 := by
  intro hz
  have h := congrArg quotientDetector hz
  change (2 : ZMod 8) = 0 at h
  exact (by decide : (2 : ZMod 8) ≠ 0) h

/-- **The actual upper quotient End carries the original second class to a nonzero value.**
One has \(\bar b([g_1])=[2g_0]\ne0\).

**Context.** The actual original coefficient value \(b(g_1)=2g_0\)
is retained by native mapQ, and its class nonzero property was proved by the original detector.

Source: derived here. -/
theorem upper_quotient_gen1 : relationQuotientEnd upperPair (Submodule.Quotient.mk gen1) =
    (Submodule.Quotient.mk ((2 : ℤ) • gen0) : C) := by
  rw [relationQuotientEnd_mk,upper_gen1]

/-- **The actual original upper quotient End is nonzero.**
One has \(\bar b\ne0\) in \(\operatorname{End}_{\mathbb Z}(C)\).

**Context.** Its original second-generator class has the already
proved actual nonzero image \([2g_0]\).

Source: derived here. -/
theorem upper_quotient_nonzero : relationQuotientEnd upperPair ≠ 0 := by
  intro hz
  have h := LinearMap.congr_fun hz (Submodule.Quotient.mk gen1)
  rw [upper_quotient_gen1,LinearMap.zero_apply] at h
  exact twice_gen0_class_nonzero h

/-- **The actual upper original quotient End is square-zero.**
One has \(\bar b^2=0\) on \(C\).

**Context.** The original relation pair \(x^2=0\) is proved before
quotienting, and the earned ring action transports its actual nilpotency.

Source: derived here. -/
theorem upper_quotient_sq_zero : (relationQuotientEnd upperPair) ^ 2 = 0 :=
  relationQuotientEnd_nilpotent upperPair 2 upperPair_sq_zero

/-- **The first ordered original coefficient product has nonzero value on the first class.**
One has \(\overline{xy}([g_0])=[2g_0]\), where \(x\) is upper and \(y\) lower.

**Context.** Native relation-pair multiplication applies the lower
coefficient first, so the actual original values \(c(g_0)=g_1\), \(b(g_1)=2g_0\) are retained.

Source: derived here. -/
theorem upper_lower_quotient_gen0 :
    relationQuotientEnd (upperPair * lowerPair) (Submodule.Quotient.mk gen0) =
      (Submodule.Quotient.mk ((2 : ℤ) • gen0) : C) := by
  change Submodule.Quotient.mk (coefficientEnd upperPair (coefficientEnd lowerPair gen0)) = _
  rw [lower_gen0,upper_gen1]

/-- **The reversed original coefficient product has zero value on the first class.**
One has \(\overline{yx}([g_0])=0\).

**Context.** The actual original upper coefficient kills \(g_0\),
so the reversed native coefficient order retains the resulting zero value.

Source: derived here. -/
theorem lower_upper_quotient_gen0 :
    relationQuotientEnd (lowerPair * upperPair) (Submodule.Quotient.mk gen0) = (0 : C) := by
  change Submodule.Quotient.mk (coefficientEnd lowerPair (coefficientEnd upperPair gen0)) = 0
  rw [upper_gen0,map_zero,Submodule.Quotient.mk_zero]

/-- **The actual ordered quotient coefficient End products are unequal.**
One has \(\overline{xy}\ne\overline{yx}\) on the original finite presented coefficient \(C\).

**Context.** Their actual first-generator values are respectively the
proved nonzero class \([2g_0]\) and zero, with no commutativity outcome assumed.

Source: derived here. -/
theorem ordered_quotient_products_unequal :
    relationQuotientEnd (upperPair * lowerPair) ≠ relationQuotientEnd (lowerPair * upperPair) := by
  intro h
  have hv := LinearMap.congr_fun h (Submodule.Quotient.mk gen0)
  rw [upper_lower_quotient_gen0,lower_upper_quotient_gen0] at hv
  exact twice_gen0_class_nonzero hv

end MathlibExtTest.IntegralTwoRelationQuotientControls
