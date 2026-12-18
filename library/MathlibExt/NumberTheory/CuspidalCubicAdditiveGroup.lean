/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The additive group of the cuspidal cubic

We use $X/Y$ as the parameter on the smooth locus of $Y^2 Z = X^3$. A nonzero parameter
$t$ gives the affine point $(1/t^2,1/t^3)$; parameter zero gives the point at infinity.

## References

* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. II, §3, “Cubic curves with a cusp”, p. 57.
-/

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K]

local notation "C" => (⟨0, 0, 0, 0, 0⟩ : Affine K)

private lemma nonsingular_param {a : K} (ha : a ≠ 0) : Nonsingular C (1 / a ^ 2) (1 / a ^ 3) := by
  rw [nonsingular_iff', equation_iff]
  simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero, mul_ne_zero_iff]
  constructor
  · field_simp
  · by_cases h : (2 : K) = 0
    · left
      refine ⟨?_, by simp [ha]⟩
      intro h₃
      exact one_ne_zero (by linear_combination h₃ - h)
    · exact .inr ⟨h, by simp [ha]⟩

private noncomputable def fromParam (a : K) : Point C := by
  classical exact if ha : a = 0 then 0 else .some _ _ (nonsingular_param ha)

private def toParam : Point C → K
  | .zero => 0
  | .some x y _ => x / y

private lemma toParam_fromParam (a : K) : toParam (fromParam a) = a := by
  by_cases h : a = 0
  · simp [h, fromParam, toParam, Point.zero_def]
  · simp [h, fromParam, toParam]; field_simp

private lemma fromParam_toParam (P : Point C) : fromParam (toParam P) = P := by
  cases P with
  | zero => simp [toParam, fromParam, Point.zero_def]
  | some x y h =>
    have he : y ^ 2 = x ^ 3 := by simpa [equation_iff] using h.1
    have hx : x ≠ 0 := by
      rintro rfl
      have hy : y = 0 := by simpa using he
      simp [hy, nonsingular_iff] at h
    have hy : y ≠ 0 := by rintro rfl; exact pow_ne_zero 3 hx (by simpa using he.symm)
    simp only [toParam, fromParam, div_ne_zero hx hy, ↓reduceDIte, Point.some.injEq]
    constructor <;> field_simp <;> linear_combination he

variable [DecidableEq K]

-- The chord slope in the parameter coordinates also gives the tangent slope when a = b.
private lemma slope_param {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b ≠ 0) :
    slope C (1 / a ^ 2) (1 / b ^ 2) (1 / a ^ 3) (1 / b ^ 3) =
      (a ^ 2 + a * b + b ^ 2) / (a * b * (a + b)) := by
  by_cases hx : 1 / a ^ 2 = 1 / b ^ 2
  · have hsq : a ^ 2 = b ^ 2 := by simpa using hx
    have he : a = b := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by
      intro h; apply hs; rw [h]; ring)
    subst b
    have ht : (2 : K) ≠ 0 := fun h ↦ hs (by rw [← two_mul, h, zero_mul])
    have hneg : 1 / a ^ 3 ≠ negY C (1 / a ^ 2) (1 / a ^ 3) := by
      simp only [negY, zero_mul, sub_zero]
      intro he
      field_simp at he
      exact ht (by linear_combination he)
    rw [slope_of_Y_ne rfl hneg]
    simp [negY, sub_neg_eq_add, ← two_mul]
    field_simp
    ring
  · rw [slope_of_X_ne hx]
    have hd : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr fun e ↦ hx (by rw [e])
    field_simp
    ring

private lemma fromParam_add (a b : K) : fromParam (a + b) = fromParam a + fromParam b := by
  by_cases ha : a = 0
  · simp [ha, fromParam]
  by_cases hb : b = 0
  · simp [hb, fromParam]
  by_cases hs : a + b = 0
  · have h : a = -b := eq_neg_of_add_eq_zero_left hs
    subst a
    simp only [fromParam, hs, ha, hb, ↓reduceDIte]
    symm
    apply Point.add_of_Y_eq <;> simp [negY, pow_succ]
  have hxy : ¬(1 / a ^ 2 = 1 / b ^ 2 ∧ 1 / a ^ 3 = negY C (1 / b ^ 2) (1 / b ^ 3)) := by
    rintro ⟨hx, hy⟩
    apply hs
    have ha' := toParam_fromParam a
    have hb' := toParam_fromParam b
    simp only [fromParam, ha, hb, ↓reduceDIte, toParam] at ha' hb'
    rw [← ha', ← hb', hx, hy]
    simp only [negY, zero_mul, sub_zero, div_neg, neg_add_cancel]
  simp only [fromParam, ha, hb, hs, ↓reduceDIte, Point.add_some hxy,
    Point.some.injEq, slope_param ha hb hs, addX, addY, negY, negAddY]
  constructor <;> field_simp <;> ring

/-- **Additive group of the cuspidal cubic.** Over any field $K$, the nonsingular points
of $y^2=x^3$, including the point at infinity, are isomorphic under the chord-and-tangent
law to $(K,+)$. The isomorphism sends infinity to $0$ and an affine point $(x,y)$ to $x/y$.

Source: Milne, *Elliptic Curves* (2006), Ch. II, §3, pp. 56–57, gives this isomorphism
over a perfect field of characteristic different from $2$. -/
public noncomputable def cuspidalCubicAddEquiv : Point C ≃+ K :=
  (⟨⟨fromParam, toParam, toParam_fromParam, fromParam_toParam⟩, fromParam_add⟩ : K ≃+ Point C).symm

public lemma cuspidalCubicAddEquiv_some {x y : K} (h : Nonsingular C x y) :
    cuspidalCubicAddEquiv (Point.some x y h) = x / y := by rfl

/-- **Failure of finite generation for the rational cuspidal cubic.** The group of nonsingular
rational points on $y^2=x^3$ is not finitely generated.

Source: Milne, *Elliptic Curves* (2006), Ch. I, Remark 2.2 and footnote 4, p. 20;
Ch. II, §3, p. 57. -/
public theorem not_fg_cuspidalCubic_rat :
    ¬ AddGroup.FG (Point (⟨0, 0, 0, 0, 0⟩ : Affine ℚ)) := by
  intro h
  let e := cuspidalCubicAddEquiv (K := ℚ)
  have : AddGroup.FG ℚ := AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective
  let : Module.Finite ℤ ℚ := Module.Finite.iff_addGroup_fg.mpr this
  exact Int.not_isField (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (Field.toIsField ℚ))

end WeierstrassCurve.Affine
