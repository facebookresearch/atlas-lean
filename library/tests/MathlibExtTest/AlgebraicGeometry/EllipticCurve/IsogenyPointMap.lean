/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPointMap

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate

namespace IsogenyPointMapTest

/-! ## Values of functions on `y² + y = x³ - x` (Cremona `37a1`) over `ℚ` -/

/-- `y² + y = x³ - x` (Cremona `37a1`) over `ℚ`. -/
private abbrev W37 : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩

/-- `37a1` is elliptic over `ℚ`: its discriminant is `37`. -/
instance : W37.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [W37, Δ, b₂, b₄, b₆, b₈])⟩

private theorem nonsingular_two_two : W37.toAffine.Nonsingular 2 2 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num)

/-- The point `(2, 2)` of `37a1`. -/
private noncomputable abbrev P22 : W37.toAffine.Point := .some 2 2 nonsingular_two_two

/-- The function `x` on `37a1` is nonzero: it would otherwise vanish at `(2, 2)`. -/
private theorem algebraMap_mk_X_ne_zero :
    algebraMap W37.toAffine.CoordinateRing W37.toAffine.FunctionField
      (Affine.CoordinateRing.mk W37.toAffine (C X)) ≠ 0 := fun h => by
  have h0 := Affine.evalEval_eq_zero_of_algebraMap_mk_eq_zero nonsingular_two_two.left h
  norm_num [evalEval_C] at h0

/-- The function `y / x` on `37a1`. -/
private noncomputable abbrev yOverX : W37.toAffine.FunctionField :=
  algebraMap _ _ (Affine.CoordinateRing.mk W37.toAffine Y) /
    algebraMap _ _ (Affine.CoordinateRing.mk W37.toAffine (C X))

/-- `y / x` is regular at `(2, 2)` with value `1`, written as `[y] / [x]`. -/
private theorem hasValueAt_yOverX : W37.toAffine.HasValueAt yOverX 2 2 1 :=
  ⟨nonsingular_two_two.left, Y, C X, by norm_num [evalEval_C],
    div_mul_cancel₀ _ algebraMap_mk_X_ne_zero, by norm_num [evalEval_C]⟩

/-- `y / x` is regular at `(2, 2)` with value `1`, also as `[x y] / [x²]`. -/
example : W37.toAffine.HasValueAt yOverX 2 2 1 := by
  refine ⟨nonsingular_two_two.left, C X * Y, C X ^ 2, by norm_num [evalEval_C], ?_,
    by norm_num [evalEval_C]⟩
  simp only [yOverX, map_mul, map_pow]
  field_simp [algebraMap_mk_X_ne_zero]

/-- The value of `y / x` at `(2, 2)` is not `0`. -/
example : ¬W37.toAffine.HasValueAt yOverX 2 2 0 := fun h =>
  one_ne_zero (Affine.HasValueAt.unique hasValueAt_yOverX h)

/-- Off the curve no function has a value: `(1, 1)` is not a point of `37a1`. -/
example (h : W37.toAffine.FunctionField) (c : ℚ) : ¬W37.toAffine.HasValueAt h 1 1 c := fun hc =>
  absurd hc.1 (by rw [Affine.equation_iff]; norm_num)

/-! ## Point maps, kernels, separability and duals -/

/-- The identity isogeny sends `(2, 2)` to itself, as `MapsPoint` and as `pointMap`. -/
example : (Isogeny.id W37).MapsPoint P22 P22 ∧ (Isogeny.id W37).pointMap P22 = P22 :=
  ⟨Isogeny.pointMap_eq_iff.mp (Isogeny.pointMap_id W37 P22), Isogeny.pointMap_id W37 P22⟩

/-- The zero isogeny sends `(2, 2)` to the origin, and `(2, 2)` to no affine point. -/
example : (0 : Isogeny W37 W37).pointMap P22 = 0 ∧ ¬(0 : Isogeny W37 W37).MapsPoint P22 P22 :=
  ⟨Isogeny.zero_pointMap P22, fun h => h.left rfl⟩

/-- The kernel of the identity of `37a1` is `{O}`. -/
example : (Isogeny.id W37).kernel = {0} := by
  ext P
  simp [Isogeny.mem_kernel]

/-- The kernel of the zero isogeny is everything. -/
example : (0 : Isogeny W37 W37).kernel = Set.univ := by
  ext P
  simp [Isogeny.mem_kernel]

section Negation

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- Negation `[-1] : W → W`, the point `-(x, y) = (x, -y - a₁ x - a₃)` over the function field:
its `x`-coordinate is `x`, which has a pole at the origin. -/
private noncomputable def negIsogeny : Isogeny W W :=
  ⟨-Affine.genericPoint W F, Or.inr <| by
    change 1 < W.valuationAtInfinity (Affine.genericX W F)
    rw [show W.valuationAtInfinity (Affine.genericX W F) = WithZero.exp 2 from
      W.valuationAtInfinity_affineX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num⟩

private theorem negIsogeny_ne_zero : negIsogeny W ≠ 0 := fun h =>
  Affine.Point.some_ne_zero _ (congrArg Isogeny.point h)

/-- **Negation on points.** The isogeny `[-1]` sends every point `P` to `-P`. -/
private theorem pointMap_negIsogeny (P : W.toAffine.Point) : (negIsogeny W).pointMap P = -P := by
  refine Isogeny.pointMap_eq_iff.mpr ?_
  rcases P with _ | ⟨a, b, hab⟩
  · rfl
  · refine ⟨negIsogeny_ne_zero W, ⟨hab.left, C X, 1, by simp, ?_, ?_⟩,
      ⟨hab.left, -(Y : F[X][Y]) - C (C W.a₁) * C X - C (C W.a₃), 1, by simp, ?_, ?_⟩⟩
    · rw [map_one, map_one, mul_one]
      rfl
    · rw [evalEval_C, eval_X, evalEval_one, mul_one]
    · rw [map_one, map_one, mul_one]
      simp only [negIsogeny, Affine.genericPoint, Affine.Point.neg_some, Affine.Point.yc_some,
        Affine.negY, Affine.baseChange_a₁, Affine.baseChange_a₃, map_sub, map_neg, map_mul]
      rw [IsScalarTower.algebraMap_apply F (Affine.baseChange W F).CoordinateRing,
        IsScalarTower.algebraMap_apply F (Affine.baseChange W F).CoordinateRing]
      rfl
    · simp [evalEval_C, Affine.negY]

/-- `[-1]` is not the identity on `(2, 2)`: it sends it to `(2, -3)`. -/
example : (negIsogeny W37).pointMap P22 ≠ P22 := by
  rw [pointMap_negIsogeny]
  simp [P22, Affine.negY]
  norm_num

/-- The kernel of `[-1]` on `37a1` is `{O}`. -/
example : (negIsogeny W37).kernel = {0} := by
  ext P
  simp [Isogeny.mem_kernel, pointMap_negIsogeny]

end Negation

/-- The identity is separable: `F(W)` is separable over the image `F(W)` of its pullback. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Isogeny.id W).IsSeparable := by
  refine ⟨Isogeny.id_ne_zero W, ⟨fun x => ?_⟩⟩
  have hx : x ∈ ((Isogeny.id W).pullback (Isogeny.id_ne_zero W)).fieldRange := by
    rw [Isogeny.pullback_id]
    exact ⟨x, rfl⟩
  exact isSeparable_algebraMap (⟨x, hx⟩ : ((Isogeny.id W).pullback _).fieldRange)

/-- The zero isogeny is not separable. -/
example : ¬(0 : Isogeny W37 W37).IsSeparable := fun h => h.ne_zero rfl

section Dual

-- Points over the function field are added with the instance `Isogeny.zsmulPoint` is stated with.
attribute [local instance high] Affine.instDecidableEqFunctionField

/-- The identity is its own dual: `id ∘ id = [1] = [deg id]`. -/
example {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Isogeny.id W).IsDual (Isogeny.id W) := by
  rw [Isogeny.IsDual, Isogeny.comp_id, Isogeny.degree_id, Isogeny.id_point, Isogeny.zsmulPoint,
    Nat.cast_one, one_zsmul]

end Dual

/-! ## A nonzero isogeny with a nontrivial kernel

The 2-isogeny `(x, y) ↦ ((x² + 1) / x, y (x² - 1) / x²)` from `y² = x³ + x` to `y² = x³ - 4x`
over `ℚ` (S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0, Example 25.1.5)
sends `(0, 0)` to the origin. -/

section TwoIsogeny

/-- `y² = x³ + x` over `ℚ`. -/
private abbrev E1 : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩

/-- `y² = x³ - 4x` over `ℚ`. -/
private abbrev E2 : WeierstrassCurve ℚ := ⟨0, 0, 0, -4, 0⟩

/-- `y² = x³ + x` is elliptic over `ℚ`: its discriminant is `-64`. -/
instance : E1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E1, Δ, b₂, b₄, b₆, b₈])⟩

/-- `y² = x³ - 4x` is elliptic over `ℚ`: its discriminant is `4096`. -/
instance : E2.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E2, Δ, b₂, b₄, b₆, b₈])⟩

/-- The valuation at the origin of `y² = x³ + x`, on its function field. -/
private noncomputable abbrev v₁ :
    Valuation (Affine.baseChange E1 ℚ).FunctionField (WithZero (Multiplicative ℤ)) :=
  E1.valuationAtInfinity

private theorem v₁_genericX : v₁ (Affine.genericX E1 ℚ) = WithZero.exp 2 :=
  E1.valuationAtInfinity_affineX

private theorem genericX_ne_zero : Affine.genericX E1 ℚ ≠ 0 := fun h => by
  have h2 := v₁_genericX
  rw [h, Valuation.map_zero] at h2
  exact WithZero.exp_ne_zero h2.symm

/-- `x + 1/x` has a pole at the origin, as `x` does. -/
private theorem one_lt_v₁ : 1 < v₁ (Affine.genericX E1 ℚ + (Affine.genericX E1 ℚ)⁻¹) := by
  have hlt : v₁ (Affine.genericX E1 ℚ)⁻¹ < v₁ (Affine.genericX E1 ℚ) := by
    rw [map_inv₀, v₁_genericX, ← WithZero.exp_neg, WithZero.exp_lt_exp]
    norm_num
  rw [Valuation.map_add_eq_of_lt_left _ hlt, v₁_genericX, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

/-- `(x + 1/x, y (x² - 1) / x²)` is a point of `y² = x³ - 4x` over the function field of
`y² = x³ + x`. -/
private theorem nonsingular_twoIsogeny :
    (Affine.baseChange E2 (Affine.baseChange E1 ℚ).FunctionField).Nonsingular
      (Affine.genericX E1 ℚ + (Affine.genericX E1 ℚ)⁻¹)
      (Affine.genericY E1 ℚ * (Affine.genericX E1 ℚ ^ 2 - 1) / Affine.genericX E1 ℚ ^ 2) := by
  have : (Affine.baseChange E2 (Affine.baseChange E1 ℚ).FunctionField).IsElliptic :=
    inferInstanceAs (E2.map (algebraMap ℚ (Affine.baseChange E1 ℚ).FunctionField)).IsElliptic
  refine Affine.equation_iff_nonsingular.mp ?_
  have heq := Affine.generic_equation E1 ℚ
  rw [Affine.equation_iff] at heq ⊢
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆] at heq ⊢
  simp only [map_zero, map_one, map_neg, map_ofNat, zero_mul, add_zero, one_mul] at heq ⊢
  have hx := genericX_ne_zero
  set x := Affine.genericX E1 ℚ
  set y := Affine.genericY E1 ℚ
  have key : (y * (x ^ 2 - 1) / x ^ 2) ^ 2 - ((x + x⁻¹) ^ 3 + -4 * (x + x⁻¹)) =
      (x ^ 2 - 1) ^ 2 / x ^ 4 * (y ^ 2 - (x ^ 3 + x)) := by
    field_simp
    ring
  linear_combination key + (x ^ 2 - 1) ^ 2 / x ^ 4 * heq

/-- The 2-isogeny `(x, y) ↦ ((x² + 1) / x, y (x² - 1) / x²)` from `y² = x³ + x` to
`y² = x³ - 4x`. -/
private noncomputable def twoIsogeny : Isogeny E1 E2 :=
  ⟨.some _ _ nonsingular_twoIsogeny, Or.inr one_lt_v₁⟩

private theorem nonsingular_zero_zero : E1.toAffine.Nonsingular 0 0 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num)

/-- **A nonzero isogeny with a nontrivial kernel.** The 2-isogeny is nonzero and sends the point
`(0, 0) ≠ O` to `O`: if `x + 1/x = [u] / [v]` with `v(0, 0) ≠ 0`, then the class of
`(x² + 1) v - x u` vanishes, so `v(0, 0) = 0`. -/
example : twoIsogeny ≠ 0 ∧
    (.some 0 0 nonsingular_zero_zero : E1.toAffine.Point) ∈ twoIsogeny.kernel := by
  refine ⟨fun h => Affine.Point.some_ne_zero _ (congrArg Isogeny.point h),
    Isogeny.pointMap_eq_iff.mpr (Or.inr ?_)⟩
  rintro ⟨c, d, ⟨hab, u, v, hv, hf, -⟩, -⟩
  apply hv
  have hx := genericX_ne_zero
  have hf' : (Affine.genericX E1 ℚ + (Affine.genericX E1 ℚ)⁻¹) *
      algebraMap _ (Affine.baseChange E1 ℚ).FunctionField
        (Affine.CoordinateRing.mk (Affine.baseChange E1 ℚ) v) =
      algebraMap _ _ (Affine.CoordinateRing.mk (Affine.baseChange E1 ℚ) u) := hf
  have key : algebraMap _ (Affine.baseChange E1 ℚ).FunctionField
      (Affine.CoordinateRing.mk (Affine.baseChange E1 ℚ) ((C X ^ 2 + 1) * v - C X * u)) = 0 := by
    have hX : algebraMap _ (Affine.baseChange E1 ℚ).FunctionField
        (Affine.CoordinateRing.mk (Affine.baseChange E1 ℚ) (C X)) = Affine.genericX E1 ℚ := rfl
    simp only [map_sub, map_mul, map_add, map_pow, map_one, hX, ← hf']
    field_simp
    ring
  have h0 := Affine.evalEval_eq_zero_of_algebraMap_mk_eq_zero hab key
  simpa [evalEval_C] using h0

end TwoIsogeny

end IsogenyPointMapTest
