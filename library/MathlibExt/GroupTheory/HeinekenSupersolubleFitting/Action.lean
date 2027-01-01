/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Coordinates

/-!
# The cyclic action and the semidirect product
-/

@[expose] public section

namespace HeinekenWitness

/-- The additive group of residues modulo five, written multiplicatively. -/
abbrev Q := Multiplicative (ZMod 5)

private instance instDecidableForallQ (p : Q → Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  inferInstanceAs (Decidable (∀ i : ZMod 5, p (Multiplicative.ofAdd i)))

/-- The power of three modulo 121 associated to an element of `Q`. -/
def weight (k : Q) : R := 3 ^ k.toAdd.val
/-- The reduction of the weight to the field of eleven elements. -/
def s (k : Q) : F := red (weight k)

/-- The identity operator has long-coordinate weight one. -/
@[simp] theorem weight_one : weight 1 = 1 := rfl
/-- The identity operator has short-coordinate weight one. -/
@[simp] theorem s_one : s 1 = 1 := rfl
/-- The long-coordinate weight is multiplicative on `Q`. -/
theorem weight_mul (k l : Q) : weight (k * l) = weight k * weight l := by revert k l; decide
/-- The reduced weight is multiplicative on `Q`. -/
theorem s_mul (k l : Q) : s (k * l) = s k * s l := by simp only [s, weight_mul, map_mul]
/-- Every reduced weight has fifth power one. -/
theorem period (k : Q) : s k ^ 5 = 1 := by revert k; decide
/-- The embedding of the central line intertwines the reduced and long-coordinate weights. -/
theorem weight_central (k : Q) (v : F) : weight k * central v = central (s k * v) := by
  revert k v; decide

/-- Apply the diagonal weights to the coordinates of the eleven-group. -/
def scale (k : Q) (x : P) : P := ⟨s k ^ 3 * x.b, s k ^ 4 * x.d, x.e, weight k * x.t⟩

/-- The identity of `Q` fixes every coordinate tuple. -/
theorem scale_one (x : P) : scale 1 x = x := by ext <;> simp [scale]
/-- Scaling successively agrees with scaling by the product in `Q`. -/
theorem scale_comp (k l : Q) (x : P) : scale (k * l) x = scale k (scale l x) := by
  ext <;> simp [scale, weight_mul, s_mul, mul_pow, mul_assoc]

/-- Scaling respects the nonabelian multiplication on `P`. -/
theorem scale_product (k : Q) (x y : P) : scale k (x * y) = scale k x * scale k y := by
  change scale k (product x y) = product (scale k x) (scale k y)
  have hr : red (weight k * y.t) = s k * red y.t := red.map_mul _ _
  ext
  · dsimp [scale, product]; ring
  · dsimp [scale, product]; rw [hr]; ring
  · dsimp [scale, product]; rw [hr]
    linear_combination -(2 * red y.t * x.d + red y.t ^ 2 * x.b) * period k
  · dsimp [scale, product, bump]
    rw [mul_add, mul_add, weight_central, add_right_inj, hr]
    apply congrArg central
    linear_combination -(3 * red y.t ^ 2 * x.d + red y.t ^ 3 * x.b) * s k * period k

/-- The cyclic group of order five acts on `P` by the coordinate scalings. -/
def action : Q →* MulAut P where
  toFun k :=
    { toFun := scale k, invFun := scale k⁻¹
      left_inv := fun x => by rw [← scale_comp, inv_mul_cancel, scale_one]
      right_inv := fun x => by rw [← scale_comp, mul_inv_cancel, scale_one]
      map_mul' := scale_product k }
  map_one' := MulEquiv.ext scale_one
  map_mul' k l := MulEquiv.ext (scale_comp k l)

/-- The semidirect product of the coordinate group `P` by `Q` for the scaling action. -/
abbrev H := P ⋊[action] Q

/-- The inclusion of the normal eleven-subgroup into the semidirect product. -/
abbrev embedP : P →* H := SemidirectProduct.inl

/-- The semidirect product has order `5 * 11 ^ 5`. -/
theorem card_H : Nat.card H = 5 * 11 ^ 5 := by
  rw [SemidirectProduct.card, card_P]
  have hq : Nat.card Q = 5 := by change Nat.card (ZMod 5) = 5; simp
  rw [hq]; decide

end HeinekenWitness
