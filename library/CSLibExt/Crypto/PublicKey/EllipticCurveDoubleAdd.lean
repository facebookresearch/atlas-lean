/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Computing `2P + Q` without the `y`-coordinate of `P + Q`

Let `P = (x₁, y₁)` and `Q = (x₂, y₂)` be points of an elliptic curve `y² = x³ + a x + b` with
`x₁ ≠ x₂`, so that `P + Q = (x₃, y₃)` with the chord slope `λ₁ = (y₂ - y₁) / (x₂ - x₁)`,
`x₃ = λ₁² - x₁ - x₂` and `y₃ = (x₁ - x₃) λ₁ - y₁`. If `x₃ ≠ x₁`, the chord through `P + Q` and `P`
has slope `λ₂ = (y₃ - y₁) / (x₃ - x₁) = -λ₁ - 2 y₁ / (x₃ - x₁)`, so `2P + Q = (P + Q) + P` can be
computed without `y₃`. Eisenträger, Lauter and Montgomery compute `2P + Q` this way with one field
multiplication, two squarings and two divisions, where a doubling followed by an addition takes two
multiplications, three squarings and two divisions when both take their generic branch (`2P ≠ 0`
and `2P ≠ ±Q`).

Points are those of Mathlib's `WeierstrassCurve.Affine.Point`, with its group law, on a curve in
short normal form (`WeierstrassCurve.IsShortNF`: `a₁ = a₂ = a₃ = 0`, so that the curve is
`y² = x³ + a₄ x + a₆`). The two computations are programs in Cslib's cost monad `TimeM`, whose cost
is a record `FieldOpCount` of the numbers of field multiplications, squarings and divisions:

* `doubleAdd x₁ y₁ x₂ y₂` computes `λ₁`, `x₃`, `λ₂ = -λ₁ - 2 y₁ / (x₃ - x₁)`,
  `x₄ = λ₂² - x₁ - x₃` and `y₄ = (x₁ - x₄) λ₂ - y₁`, and never `y₃`;
* `doubleThenAdd a P Q` doubles `P` with `affineDouble a` and adds `Q` to the result with
  `affineAdd a`, the affine doubling and addition algorithms on `y² = x³ + a x + b`, with `none` for
  the point at infinity. Each has a generic branch, the tangent for `affineDouble` and the chord for
  `affineAdd`; their other branches handle the point at infinity, vertical lines and, in
  `affineAdd`, equal points, which it doubles. On a curve in short normal form, with `a = a₄`, they
  compute the coordinates of `2P` and of `P + Q` for all points (`affineDouble_coords` and
  `affineAdd_coords`).

## Cost model

`mulT`, `sqT` and `divT` charge one multiplication, one squaring and one division. Additions,
subtractions, negations, multiplications by the constants `2` and `3`, and comparisons are free, as
in the source, which counts multiplications, squarings and divisions only, not counting
multiplication by `2` or `3`.

## Main statement

* `two_nsmul_add_of_X_ne`: the formulas for `P + Q` and, when `x₃ ≠ x₁`, for `2P + Q`, the second
  expression for `λ₂`, and the operation counts of `doubleAdd` and of `doubleThenAdd` when its
  doubling and its addition take their generic branch.

## References

* K. Eisenträger, K. Lauter and P. L. Montgomery, *Fast elliptic curve arithmetic and improved Weil
  pairing evaluation*, Topics in Cryptology (CT-RSA 2003), LNCS 2612, Springer, 2003, read in its
  arXiv version, arXiv:math/0208038v2: Sections 2, 3 and 3.1 and Table 1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd

open Cslib.Algorithms.Lean WeierstrassCurve WeierstrassCurve.Affine

/-! ### Cost model -/

-- The numbers of field multiplications (`mul`), squarings (`sq`) and divisions (`div`) that a
-- computation performs, added up field by field.
@[ext]
structure FieldOpCount where
  mul : ℕ
  sq : ℕ
  div : ℕ
  deriving DecidableEq

instance : Zero FieldOpCount :=
  ⟨⟨0, 0, 0⟩⟩

instance : Add FieldOpCount :=
  ⟨fun c d ↦ ⟨c.mul + d.mul, c.sq + d.sq, c.div + d.div⟩⟩

instance : SMul ℕ FieldOpCount :=
  ⟨fun n c ↦ ⟨n * c.mul, n * c.sq, n * c.div⟩⟩

-- Counts add up as triples of natural numbers do.
instance : AddCommMonoid FieldOpCount :=
  Function.Injective.addCommMonoid (fun c ↦ (c.mul, c.sq, c.div))
    (fun c d h ↦ by
      simp only [Prod.mk.injEq] at h
      exact FieldOpCount.ext h.1 h.2.1 h.2.2)
    rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

variable {F : Type*} [Field F]

-- The product `a * b`, charged as one multiplication.
def mulT (a b : F) : TimeM FieldOpCount F :=
  ⟨a * b, ⟨1, 0, 0⟩⟩

-- The square `a ^ 2`, charged as one squaring.
def sqT (a : F) : TimeM FieldOpCount F :=
  ⟨a ^ 2, ⟨0, 1, 0⟩⟩

-- The quotient `a / b`, charged as one division.
def divT (a b : F) : TimeM FieldOpCount F :=
  ⟨a / b, ⟨0, 0, 1⟩⟩

/-! ### Eisenträger, Lauter and Montgomery's `2P + Q` -/

-- `2P + Q` on its generic path (Section 3.1): from `P = (x₁, y₁)` and `Q = (x₂, y₂)`, the slope
-- `ℓ₁ = (y₂ - y₁) / (x₂ - x₁)`, `x₃ = ℓ₁ ^ 2 - x₁ - x₂`, the slope `ℓ₂ = -ℓ₁ - 2 * y₁ / (x₃ - x₁)`,
-- `x₄ = ℓ₂ ^ 2 - x₁ - x₃` and `y₄ = (x₁ - x₄) * ℓ₂ - y₁`. The `y`-coordinate of `P + Q` is never
-- computed.
def doubleAdd (x₁ y₁ x₂ y₂ : F) : TimeM FieldOpCount (F × F) := do
  let ℓ₁ ← divT (y₂ - y₁) (x₂ - x₁)
  let s₁ ← sqT ℓ₁
  let x₃ := s₁ - x₁ - x₂
  let d ← divT (2 * y₁) (x₃ - x₁)
  let ℓ₂ := -ℓ₁ - d
  let s₂ ← sqT ℓ₂
  let x₄ := s₂ - x₁ - x₃
  let m ← mulT (x₁ - x₄) ℓ₂
  return (x₄, m - y₁)

-- `doubleAdd` returns `(x₄, y₄)` with one multiplication, two squarings and two divisions.
theorem doubleAdd_eq {x₁ y₁ x₂ y₂ ℓ₁ x₃ ℓ₂ x₄ y₄ : F} (hℓ₁ : ℓ₁ = (y₂ - y₁) / (x₂ - x₁))
    (hx₃ : x₃ = ℓ₁ ^ 2 - x₁ - x₂) (hℓ₂ : ℓ₂ = -ℓ₁ - 2 * y₁ / (x₃ - x₁))
    (hx₄ : x₄ = ℓ₂ ^ 2 - x₁ - x₃) (hy₄ : y₄ = (x₁ - x₄) * ℓ₂ - y₁) :
    doubleAdd x₁ y₁ x₂ y₂ = ⟨(x₄, y₄), ⟨1, 2, 2⟩⟩ := by
  subst hℓ₁ hx₃ hℓ₂ hx₄ hy₄
  rfl

/-! ### Affine doubling and addition -/

-- The affine coordinates of a point, and `none` for the point at infinity.
def coords {W : Affine F} : W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

variable [DecidableEq F]

-- Affine doubling on `y ^ 2 = x ^ 3 + a * x + b`, with `none` for the point at infinity: the point
-- at infinity for the point at infinity and for a point with `2 * y = 0`, and otherwise, the
-- generic branch, the tangent slope `ℓ = (3 * x ^ 2 + a) / (2 * y)`, `x' = ℓ ^ 2 - 2 * x` and
-- `y' = (x - x') * ℓ - y`.
def affineDouble (a : F) : Option (F × F) → TimeM FieldOpCount (Option (F × F))
  | none => pure none
  | some (x, y) =>
    if 2 * y = 0 then pure none
    else do
      let s ← sqT x
      let ℓ ← divT (3 * s + a) (2 * y)
      let t ← sqT ℓ
      let x' := t - 2 * x
      let m ← mulT (x - x') ℓ
      return some (x', m - y)

-- Affine addition on `y ^ 2 = x ^ 3 + a * x + b`, with `none` for the point at infinity: the other
-- point when one of them is the point at infinity; for `x₁ = x₂`, the point at infinity if
-- `y₁ = -y₂` and the doubling of `(x₁, y₁)` otherwise; and for `x₁ ≠ x₂`, the generic branch, the
-- chord slope `ℓ = (y₂ - y₁) / (x₂ - x₁)`, `x₃ = ℓ ^ 2 - x₁ - x₂` and `y₃ = (x₁ - x₃) * ℓ - y₁`.
def affineAdd (a : F) : Option (F × F) → Option (F × F) → TimeM FieldOpCount (Option (F × F))
  | none, Q => pure Q
  | some P, none => pure (some P)
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if y₁ = -y₂ then pure none else affineDouble a (some (x₁, y₁))
    else do
      let ℓ ← divT (y₂ - y₁) (x₂ - x₁)
      let t ← sqT ℓ
      let x₃ := t - x₁ - x₂
      let m ← mulT (x₁ - x₃) ℓ
      return some (x₃, m - y₁)

-- A doubling followed by an addition: `2P + Q` computed as `(P + P) + Q`.
def doubleThenAdd (a : F) (P Q : Option (F × F)) : TimeM FieldOpCount (Option (F × F)) := do
  let R ← affineDouble a P
  affineAdd a R Q

-- The tangent branch of `affineDouble` costs one multiplication, two squarings and one division.
theorem affineDouble_some {a x y ℓ x' y' : F} (hy : 2 * y ≠ 0)
    (hℓ : ℓ = (3 * x ^ 2 + a) / (2 * y)) (hx' : x' = ℓ ^ 2 - 2 * x) (hy' : y' = (x - x') * ℓ - y) :
    affineDouble a (some (x, y)) = ⟨some (x', y'), ⟨1, 2, 1⟩⟩ := by
  subst hℓ hx' hy'
  simp only [affineDouble, hy, ↓reduceIte]
  rfl

-- The chord branch of `affineAdd` costs one multiplication, one squaring and one division.
theorem affineAdd_some_of_ne {a x₁ y₁ x₂ y₂ ℓ x₃ y₃ : F} (hx : x₁ ≠ x₂)
    (hℓ : ℓ = (y₂ - y₁) / (x₂ - x₁)) (hx₃ : x₃ = ℓ ^ 2 - x₁ - x₂) (hy₃ : y₃ = (x₁ - x₃) * ℓ - y₁) :
    affineAdd a (some (x₁, y₁)) (some (x₂, y₂)) = ⟨some (x₃, y₃), ⟨1, 1, 1⟩⟩ := by
  subst hℓ hx₃ hy₃
  simp only [affineAdd, hx, ↓reduceIte]
  rfl

/-! ### The chord and tangent formulas on a short Weierstrass curve -/

section ShortNF

variable {W : WeierstrassCurve F} [W.IsShortNF]

omit [DecidableEq F] in
/-- Over a field, on a curve in short normal form, `negY x y = -y` for all `x` and `y`. -/
private theorem negY_of_isShortNF (x y : F) : W.toAffine.negY x y = -y := by
  simp [negY]

/-- Over a field with decidable equality, on a curve in short normal form, let `(x₁, y₁)` and
`(x₂, y₂)` be nonsingular points that are not negatives of each other
(`¬(x₁ = x₂ ∧ y₁ = negY x₂ y₂)`), with `slope x₁ x₂ y₁ y₂ = ℓ`, and let `x₃ = ℓ ^ 2 - x₁ - x₂` and
`y₃ = (x₁ - x₃) * ℓ - y₁`. Then `(x₃, y₃)` is nonsingular and `(x₁, y₁) + (x₂, y₂) = (x₃, y₃)`. -/
private theorem some_add_some_of_slope_eq {x₁ y₁ x₂ y₂ ℓ x₃ y₃ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) (hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = ℓ)
    (hx₃ : x₃ = ℓ ^ 2 - x₁ - x₂) (hy₃ : y₃ = (x₁ - x₃) * ℓ - y₁) :
    ∃ h₃ : W.toAffine.Nonsingular x₃ y₃,
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ := by
  have hX : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hslope, hx₃, addX, W.a₁_of_isShortNF, W.a₂_of_isShortNF]
    ring
  have hY : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [addY, hX, negAddY, hX, hslope, negY_of_isShortNF, hy₃]
    ring
  rw [← hX, ← hY]
  exact ⟨nonsingular_add h₁ h₂ hxy, Point.add_some hxy⟩

-- The chord: for `x₁ ≠ x₂`, `(x₁, y₁) + (x₂, y₂) = (x₃, y₃)` with `ℓ = (y₂ - y₁) / (x₂ - x₁)`,
-- `x₃ = ℓ ^ 2 - x₁ - x₂` and `y₃ = (x₁ - x₃) * ℓ - y₁`.
private theorem some_add_some_of_X_ne {x₁ y₁ x₂ y₂ ℓ x₃ y₃ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) (hℓ : ℓ = (y₂ - y₁) / (x₂ - x₁))
    (hx₃ : x₃ = ℓ ^ 2 - x₁ - x₂) (hy₃ : y₃ = (x₁ - x₃) * ℓ - y₁) :
    ∃ h₃ : W.toAffine.Nonsingular x₃ y₃,
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ := by
  have hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [slope_of_X_ne hx, hℓ, ← neg_sub y₂, ← neg_sub x₂, neg_div_neg_eq]
  exact some_add_some_of_slope_eq h₁ h₂ (fun h ↦ hx h.1) hslope hx₃ hy₃

-- The tangent: for `2 * y ≠ 0`, `(x, y) + (x, y) = (x', y')` with `ℓ = (3 * x ^ 2 + a₄) / (2 * y)`,
-- `x' = ℓ ^ 2 - 2 * x` and `y' = (x - x') * ℓ - y`.
private theorem some_add_self_of_two_mul_ne {x y ℓ x' y' : F} (h : W.toAffine.Nonsingular x y)
    (hy : 2 * y ≠ 0) (hℓ : ℓ = (3 * x ^ 2 + W.a₄) / (2 * y)) (hx' : x' = ℓ ^ 2 - 2 * x)
    (hy' : y' = (x - x') * ℓ - y) :
    ∃ h' : W.toAffine.Nonsingular x' y',
      Point.some x y h + Point.some x y h = Point.some x' y' h' := by
  have hneg : y ≠ W.toAffine.negY x y := by
    rw [negY_of_isShortNF]
    intro hc
    exact hy (by linear_combination hc)
  have hslope : W.toAffine.slope x x y y = ℓ := by
    rw [slope_of_Y_ne rfl hneg, hℓ, negY_of_isShortNF, W.a₁_of_isShortNF, W.a₂_of_isShortNF]
    congr 1 <;> ring
  exact some_add_some_of_slope_eq h h (fun hc ↦ hneg hc.2) hslope (by rw [hx']; ring) hy'

-- For a point `(x, y)`, `(x, y) + (x, y) = 0` exactly when `2 * y = 0`.
private theorem some_add_self_eq_zero_iff {x y : F} (h : W.toAffine.Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ 2 * y = 0 := by
  have hneg : y = W.toAffine.negY x y ↔ 2 * y = 0 := by
    rw [negY_of_isShortNF]
    constructor <;> intro hc <;> linear_combination hc
  refine ⟨fun hP ↦ ?_, fun hy ↦ Point.add_self_of_Y_eq (hneg.mpr hy)⟩
  by_contra hy
  rw [Point.add_self_of_Y_ne fun hc ↦ hy (hneg.mp hc)] at hP
  exact Point.some_ne_zero _ hP

-- `affineDouble` computes the coordinates of `2P` for every point `P`.
theorem affineDouble_coords (P : W.toAffine.Point) :
    (affineDouble W.a₄ (coords P)).ret = coords (2 • P) := by
  rw [two_nsmul]
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hy : 2 * y = 0
    · rw [(some_add_self_eq_zero_iff h).mpr hy]
      simp only [coords, affineDouble, hy, ↓reduceIte]
      rfl
    · obtain ⟨h', hP⟩ := some_add_self_of_two_mul_ne h hy rfl rfl rfl
      rw [hP]
      exact congrArg TimeM.ret (affineDouble_some hy rfl rfl rfl)

-- `affineAdd` computes the coordinates of `P + Q` for all points `P` and `Q`.
theorem affineAdd_coords (P Q : W.toAffine.Point) :
    (affineAdd W.a₄ (coords P) (coords Q)).ret = coords (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · by_cases hx : x₁ = x₂
    · subst hx
      by_cases hy : y₁ = -y₂
      · have hneg : y₁ = W.toAffine.negY x₁ y₂ := by rwa [negY_of_isShortNF]
        rw [Point.add_of_Y_eq rfl hneg]
        simp only [coords, affineAdd, hy, ↓reduceIte]
        rfl
      · have hneg : y₁ ≠ W.toAffine.negY x₁ y₂ := by rwa [negY_of_isShortNF]
        obtain rfl := Y_eq_of_Y_ne h₁.1 h₂.1 rfl hneg
        have h2 : affineAdd W.a₄ (coords (Point.some x₁ y₁ h₁)) (coords (Point.some x₁ y₁ h₂)) =
            affineDouble W.a₄ (coords (Point.some x₁ y₁ h₁)) := by
          simp only [coords, affineAdd, hy, ↓reduceIte]
        rw [h2, affineDouble_coords, two_nsmul]
    · obtain ⟨h₃, hPQ⟩ := some_add_some_of_X_ne h₁ h₂ hx rfl rfl rfl
      rw [hPQ]
      exact congrArg TimeM.ret (affineAdd_some_of_ne hx rfl rfl rfl)

-- `doubleThenAdd` computes the coordinates of `2P + Q` for all points `P` and `Q`.
theorem doubleThenAdd_coords (P Q : W.toAffine.Point) :
    (doubleThenAdd W.a₄ (coords P) (coords Q)).ret = coords (2 • P + Q) := by
  change (affineAdd W.a₄ (affineDouble W.a₄ (coords P)).ret (coords Q)).ret = _
  rw [affineDouble_coords, affineAdd_coords]

end ShortNF

/-! ### The main statement -/

/-- **Computing $2P+Q$ without the $y$-coordinate of $P+Q$.** Let $F$ be a field of characteristic
other than $2$ and $3$, let $W$ be an elliptic curve over $F$ in short Weierstrass form
$y^2 = x^3 + ax + b$ (`W.IsShortNF`; $a$ and $b$ are `W.a₄` and `W.a₆`), and let
$P = (x_1, y_1)$ and $Q = (x_2, y_2)$ be points of $W$, given by solutions of its equation
(`WeierstrassCurve.Affine.Point.mk`), with $x_1 \ne x_2$. Put
$\lambda_1 = (y_2 - y_1)/(x_2 - x_1)$, $x_3 = \lambda_1^2 - x_1 - x_2$ and
$y_3 = (x_1 - x_3)\lambda_1 - y_1$ (`ℓ₁`, `x₃` and `y₃`). Then:

1. $(x_3, y_3)$ is a point of $W$, and $P + Q = (x_3, y_3)$;
2. if $x_3 \ne x_1$, then, with $\lambda_2 = (y_3 - y_1)/(x_3 - x_1)$,
   $x_4 = \lambda_2^2 - x_1 - x_3$ and $y_4 = (x_1 - x_4)\lambda_2 - y_1$ (`ℓ₂`, `x₄` and `y₄`),
   $\lambda_2 = -\lambda_1 - 2y_1/(x_3 - x_1)$, $(P + Q) + P = 2P + Q$, $(x_4, y_4)$ is a point of
   $W$ and $2P + Q = (x_4, y_4)$, and `doubleAdd x₁ y₁ x₂ y₂`, which computes $\lambda_1$, $x_3$,
   $\lambda_2$ as $-\lambda_1 - 2y_1/(x_3 - x_1)$, $x_4$ and $y_4$ but not $y_3$, returns
   $(x_4, y_4)$ with one multiplication, two squarings and two divisions;
3. if $2P \ne 0$, $2P \ne Q$ and $2P \ne -Q$, so that doubling $P$ with `affineDouble` takes its
   tangent branch and adding $Q$ to $2P$ with `affineAdd` takes its chord branch, then $2P + Q$ is a
   point $(x_5, y_5)$ of $W$, and `doubleThenAdd`, `affineDouble` followed by `affineAdd`, applied
   to $a$ and the coordinates of $P$ and $Q$, returns $(x_5, y_5)$ with two multiplications, three
   squarings and two divisions.

Costs are those of Cslib's cost monad `TimeM` with `FieldOpCount` records: each field
multiplication, squaring or division counts once, and additions, subtractions, negations,
multiplications by the constants $2$ and $3$, and comparisons are free. The hypothesis on the
characteristic is not needed: the formulas hold over every field.

Source: K. Eisenträger, K. Lauter and P. L. Montgomery, "Fast elliptic curve arithmetic and improved
Weil pairing evaluation", CT-RSA 2003, LNCS 2612, numbering from arXiv:math/0208038v2: Section 3.1
(the formulas, for $x_1 \ne x_2$ and $x_3 \ne x_1$, on curves $y^2 = x^3 + ax + b$ over a finite
field $\mathbb{F}_q$ with $\gcd(q, 6) = 1$), and Sections 2 and 3 with Table 1 (the operation
counts, not counting multiplications by $2$ or $3$). -/
theorem two_nsmul_add_of_X_ne (_hchar : ringChar F ≠ 2 ∧ ringChar F ≠ 3)
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    let P := Point.mk h₁
    let Q := Point.mk h₂
    let ℓ₁ := (y₂ - y₁) / (x₂ - x₁)
    let x₃ := ℓ₁ ^ 2 - x₁ - x₂
    let y₃ := (x₁ - x₃) * ℓ₁ - y₁
    (∃ h₃ : W.toAffine.Equation x₃ y₃, P + Q = Point.mk h₃) ∧
    (x₃ ≠ x₁ →
      let ℓ₂ := (y₃ - y₁) / (x₃ - x₁)
      let x₄ := ℓ₂ ^ 2 - x₁ - x₃
      let y₄ := (x₁ - x₄) * ℓ₂ - y₁
      ℓ₂ = -ℓ₁ - 2 * y₁ / (x₃ - x₁) ∧ P + Q + P = 2 • P + Q ∧
        (∃ h₄ : W.toAffine.Equation x₄ y₄, 2 • P + Q = Point.mk h₄) ∧
        doubleAdd x₁ y₁ x₂ y₂ = ⟨(x₄, y₄), { mul := 1, sq := 2, div := 2 }⟩) ∧
    (2 • P ≠ 0 → 2 • P ≠ Q → 2 • P ≠ -Q →
      ∃ (x₅ y₅ : F) (h₅ : W.toAffine.Equation x₅ y₅), 2 • P + Q = Point.mk h₅ ∧
        doubleThenAdd W.a₄ (some (x₁, y₁)) (some (x₂, y₂)) =
          ⟨some (x₅, y₅), { mul := 2, sq := 3, div := 2 }⟩) := by
  intro P Q ℓ₁ x₃ y₃
  have hn₁ : W.toAffine.Nonsingular x₁ y₁ := equation_iff_nonsingular.mp h₁
  have hn₂ : W.toAffine.Nonsingular x₂ y₂ := equation_iff_nonsingular.mp h₂
  have hP : P = Point.some x₁ y₁ hn₁ := rfl
  have hQ : Q = Point.some x₂ y₂ hn₂ := rfl
  obtain ⟨h₃, hPQ⟩ := some_add_some_of_X_ne hn₁ hn₂ hx (ℓ := ℓ₁) (x₃ := x₃) (y₃ := y₃) rfl rfl rfl
  refine ⟨⟨h₃.1, by rw [hP, hQ, hPQ]; rfl⟩, fun hx₃ ↦ ?_, fun hP0 hPQ' hPQ'' ↦ ?_⟩
  · intro ℓ₂ x₄ y₄
    have hne : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr hx₃
    have hℓ₂ : ℓ₂ = -ℓ₁ - 2 * y₁ / (x₃ - x₁) := by
      simp only [ℓ₂, y₃]
      field_simp
      ring
    obtain ⟨h₄, hP4⟩ := some_add_some_of_X_ne hn₁ h₃ hx₃.symm (ℓ := ℓ₂) (x₃ := x₄) (y₃ := y₄)
      rfl rfl rfl
    refine ⟨hℓ₂, by abel, ⟨h₄.1, ?_⟩, doubleAdd_eq rfl rfl hℓ₂ rfl rfl⟩
    rw [two_nsmul, add_assoc, hP, hQ, hPQ, hP4]
    rfl
  · have hy : 2 * y₁ ≠ 0 := by
      intro hy
      apply hP0
      rw [hP, two_nsmul]
      exact (some_add_self_eq_zero_iff hn₁).mpr hy
    obtain ⟨hd, hPP⟩ := some_add_self_of_two_mul_ne hn₁ hy rfl rfl rfl
    have h2P : 2 • P = Point.some _ _ hd := by
      rw [hP, two_nsmul, hPP]
    have hxd : ((3 * x₁ ^ 2 + W.a₄) / (2 * y₁)) ^ 2 - 2 * x₁ ≠ x₂ := by
      intro hc
      rcases (Point.X_eq_iff (h₁ := hd) (h₂ := hn₂)).mp hc with hc | hc
      · exact hPQ' (by rw [h2P, hc, hQ])
      · exact hPQ'' (by rw [h2P, hc, hQ])
    obtain ⟨hs, hsum⟩ := some_add_some_of_X_ne hd hn₂ hxd rfl rfl rfl
    refine ⟨_, _, hs.1, by rw [h2P, hQ, hsum]; rfl, ?_⟩
    change (⟨(affineAdd W.a₄ (affineDouble W.a₄ (some (x₁, y₁))).ret (some (x₂, y₂))).ret,
      (affineDouble W.a₄ (some (x₁, y₁))).time +
        (affineAdd W.a₄ (affineDouble W.a₄ (some (x₁, y₁))).ret (some (x₂, y₂))).time⟩ :
          TimeM FieldOpCount (Option (F × F))) = _
    rw [affineDouble_some hy rfl rfl rfl]
    simp only
    rw [affineAdd_some_of_ne hxd rfl rfl rfl]
    rfl

end Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd
