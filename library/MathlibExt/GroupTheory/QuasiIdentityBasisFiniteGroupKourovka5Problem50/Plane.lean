/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Alternating
public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Heisenberg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Determinant coordinates for the group of order twenty-seven

Over the field of three elements a change of central coordinate converts the alternating
determinant product into the upper triangular matrix product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist

local notation "𝔽" => ZMod 3

/-- **Determinant twist.** The alternating map on the coordinate plane is
$((x,y),(u,v))\mapsto xv-yu$. -/
def plane : Twist (𝔽 × 𝔽) 𝔽 where
  op := LinearMap.mk₂ 𝔽 (fun x y : 𝔽 × 𝔽 => x.1 * y.2 - x.2 * y.1)
    (by intros; dsimp; ring) (by intros; dsimp; ring)
    (by intros; dsimp; ring) (by intros; dsimp; ring)
  alt x := by change x.1 * x.2 - x.2 * x.1 = 0; ring

/-- **Heisenberg coordinates.** The map $(x,y,z)\mapsto(x,y,-z-xy)$ identifies the determinant
twist over the field of three elements with the ordinary Heisenberg group of order $27$. -/
def planeEquiv : plane.Space ≃* Heis 1 where
  toFun p := ⟨fun _ => p.top.1, fun _ => p.top.2, -p.bot - p.top.1 * p.top.2⟩
  invFun a := ⟨(a.x 0, a.y 0), -a.z - a.x 0 * a.y 0⟩
  left_inv := by rintro ⟨⟨x,y⟩,z⟩; simp
  right_inv := by
    rintro ⟨x, y, z⟩
    change Heis.mk (fun _ => x 0) (fun _ => y 0) (-(-z - x 0 * y 0) - x 0 * y 0) =
      Heis.mk x y z
    congr 1
    · exact funext fun i => congrArg x (Subsingleton.elim 0 i)
    · exact funext fun i => congrArg y (Subsingleton.elim 0 i)
    · simp
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, z⟩ := a
    obtain ⟨⟨u, v⟩, w⟩ := b
    change Heis.mk _ _ (-(z + w + (x * v - y * u)) - (x + u) * (y + v)) =
      Heis.mk _ _ ((-z - x * y) + (-w - u * v) + ∑ _i : Fin 1, x * v)
    congr 1
    simp only [Fin.sum_univ_one]
    have h : (3 : 𝔽) = 0 := by decide
    linear_combination -(x * v) * h

/-- **Central linear characters.** An additive coordinate with values in the base field gives
a homomorphism to the center of the plane group. -/
def centralChar {K : Type} [Group K] (a : K →* Multiplicative 𝔽) : K →* plane.Space where
  toFun v := ⟨0, (a v).toAdd⟩
  map_one' := by change Space.mk 0 (a 1).toAdd = Space.mk 0 0; simp
  map_mul' x y := by
    change Space.mk 0 (a (x * y)).toAdd = Space.mk (0 + 0) (_ + _ + plane.op 0 0)
    simp

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist
