/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.DerivedProducts
public import MathlibExt.GroupTheory.CyclicPairDerived.CommutatorScalar
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Removing two-torsion in the action ring

Suppose that in a quadratic action two kills the square of each
commutator difference. Quotienting the ring by the elements killed
by two makes these differences square-zero. Repeating the operation
kills alternating products of length three. Pulling back the trivial
action of the fourth derived subgroup through both quotients gives
annihilation of its differences by four.
-/

open scoped commutatorElement IsMulCommutative

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G : Type*} [Group G] {R : Type*} [Ring R]

private def errors (R : Type*) [Ring R] : Ideal R where
  carrier := {x | (2 : ℤ) • x = (0 : R)}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change (2 : ℤ) • (x + y) = 0
    rw [smul_add, show (2 : ℤ) • x = 0 from hx, show (2 : ℤ) • y = 0 from hy, add_zero]
  smul_mem' a x hx := by
    change (2 : ℤ) • (a * x) = 0
    rw [← mul_smul_comm, show (2 : ℤ) • x = 0 from hx, mul_zero]

private instance errorsTwoSided : (errors R).IsTwoSided where
  mul_mem_of_left {x} a hx := by
    change (2 : ℤ) • (x * a) = 0
    rw [← smul_mul_assoc, show (2 : ℤ) • x = 0 from hx, zero_mul]

private abbrev reduce (ρ : G →* R) : G →* R ⧸ errors R :=
  (Ideal.Quotient.mk (errors R)).toMonoidHom.comp ρ

private theorem reduce_diff (ρ : G →* R) (x : G) :
    diff (reduce ρ) x = Ideal.Quotient.mk (errors R) (diff ρ x) := by
  rw [diff, diff, map_sub, map_one]
  rfl

private theorem reduce_twice {ρ : G →* R} (q : Quadratic ρ) (z : SquareZero ρ) :
    Reduced (reduce ρ) where
  quadratic := q.map _
  square x hx := by
    rw [reduce_diff, ← map_mul, z x hx, map_zero]
  triple x hx y hy := by
    rw [reduce_diff, reduce_diff, ← map_mul, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (twice_triple q z hx hy)

/-- If twice the square of every commutator difference in a quadratic
action vanishes, then four annihilates the difference of each element
of the fourth derived subgroup. -/
public theorem Quadratic.fourth {ρ : G →* R} (q : Quadratic ρ)
    (hz : ∀ x ∈ commutatorSet G, (2 : ℤ) • (diff ρ x * diff ρ x) = 0)
    {g : G} (hg : g ∈ Subgroup.derivedSeries G 4) :
    (4 : ℤ) • diff ρ g = 0 := by
  have z : SquareZero (reduce ρ) := by
    intro x hx
    rw [reduce_diff, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz x hx)
  have q' : Quadratic (reduce ρ) := q.map _
  have he : diff (reduce (reduce ρ)) g = 0 :=
    sub_eq_zero.mpr ((reduce_twice q' z).fourth hg)
  rw [reduce_diff, Ideal.Quotient.eq_zero_iff_mem] at he
  change (2 : ℤ) • diff (reduce ρ) g = 0 at he
  rw [reduce_diff, ← map_zsmul, Ideal.Quotient.eq_zero_iff_mem] at he
  rw [show (4 : ℤ) = 2 * 2 by decide, mul_smul]
  exact he

/-- For a group satisfying `PairPowers` and a finite normal abelian
subgroup, four annihilates each difference of the fourth derived
subgroup acting by conjugation, by `Quadratic.fourth`. -/
public theorem four_diff (h : PairPowers G) (H : Subgroup G) [H.Normal]
    [IsMulCommutative H] [Finite H] {g : G} (hg : g ∈ Subgroup.derivedSeries G 4) :
    (4 : ℤ) • diff (action H) g = 0 := by
  refine Quadratic.fourth (action_scalar h H) ?_ hg
  rintro _ ⟨x, y, rfl⟩
  exact twice_square H h x y

end MathlibExt.GroupTheory.CyclicPairDerived
