/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.DigitSwap
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.FieldSimp

/-!
# Integer and rational grid coordinates

Use integer pairs for the lattice and their complex images for rigid motions.
Multiplication by a nonzero grid point has index equal to its squared length.
Positive integer denominators give the field of rational grid coordinates.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

/-- The complex point with the given two integer coordinates. -/
@[expose] public def grid : (ℤ × ℤ) →+ ℂ where
  toFun z := z.1 + z.2 * Complex.I
  map_zero' := by simp
  map_add' := by intro a b; simp; ring

/-- The complex embedding of integer pairs is injective. -/
public theorem grid_injective : Function.Injective grid := by
  intro a b h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  apply Prod.ext
  · simpa [grid] using hr
  · simpa [grid] using hi

/-- The complex squared norm of a grid point is its integer squared length. -/
public theorem normSq_grid (x : ℤ × ℤ) : Complex.normSq (grid x) = (sqLen x : ℝ) := by
  simp [Complex.normSq_apply, grid, sqLen, sq]

/-- Complex conjugation negates the second grid coordinate. -/
public theorem conj_grid (x : ℤ × ℤ) : cj (grid x) = grid (x.1, -x.2) := by
  simp [grid]

/-- The integer linear map for multiplication by a grid point. -/
@[expose] public def gridMul (x : ℤ × ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  Matrix.toLin (.finTwoProd ℤ) (.finTwoProd ℤ) !![x.1, -x.2; x.2, x.1]

/-- The complex embedding takes `gridMul` to multiplication. -/
public theorem grid_mul (x y : ℤ × ℤ) : grid (gridMul x y) = grid x * grid y := by
  rw [gridMul, Matrix.toLin_finTwoProd_apply]
  apply Complex.ext <;> simp [grid] <;> ring

/-- For a nonzero complex grid point, the index of its multiples in the integer
grid is its squared length, by `Submodule.natAbs_det_equiv`. -/
public theorem grid_index {x : ℤ × ℤ} (hx : grid x ≠ 0) :
    Nat.card ((ℤ × ℤ) ⧸ LinearMap.range (gridMul x)) = (sqLen x).natAbs := by
  have hi : Function.Injective (gridMul x) := by
    intro u v h
    have he := congrArg grid h
    rw [grid_mul, grid_mul] at he
    exact grid_injective (mul_left_cancel₀ hx he)
  have he := Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (gridMul x) hi)
  have hd : LinearMap.det (gridMul x) = sqLen x := by
    rw [gridMul, LinearMap.det_toLin, Matrix.det_fin_two]
    simp [sqLen]
    ring
  exact he.symm.trans (congrArg Int.natAbs hd)

/-- The subfield of complex numbers expressible as an integer grid point
divided by a positive integer. -/
@[expose] public def rationalGrid : Subfield ℂ where
  carrier := {x | ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ × ℤ, (m : ℂ) * x = grid a}
  zero_mem' := ⟨1, by decide, 0, by simp⟩
  one_mem' := ⟨1, by decide, (1, 0), by simp [grid]⟩
  neg_mem' := by
    rintro x ⟨m, hm, a, ha⟩
    exact ⟨m, hm, -a, by rw [map_neg, mul_neg, ha]⟩
  add_mem' := by
    rintro x y ⟨m, hm, a, ha⟩ ⟨n, hn, b, hb⟩
    refine ⟨m * n, by positivity, n • a + m • b, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← ha, ← hb, Nat.cast_mul]
    ring
  mul_mem' := by
    rintro x y ⟨m, hm, a, ha⟩ ⟨n, hn, b, hb⟩
    refine ⟨m * n, by positivity, gridMul a b, ?_⟩
    rw [grid_mul, ← ha, ← hb, Nat.cast_mul]
    ring
  inv_mem' := by
    rintro x ⟨m, hm, a, ha⟩
    by_cases hx : x = 0
    · exact ⟨1, by decide, 0, by simp [hx]⟩
    have hn : 0 < sqLen a := by
      have hnz : grid a ≠ 0 := by
        rw [← ha]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hx
      have hp := Complex.normSq_pos.mpr hnz
      rw [normSq_grid] at hp
      exact_mod_cast hp
    refine ⟨(sqLen a).toNat, by omega, m • (a.1, -a.2), ?_⟩
    rw [map_nsmul, nsmul_eq_mul, ← conj_grid, ← div_eq_mul_inv, div_eq_iff hx]
    have he := Complex.mul_conj (grid a)
    rw [normSq_grid, Complex.ofReal_intCast] at he
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, ← he, ← ha]
    ring

/-- Every integer grid point has rational coordinates. -/
public lemma grid_mem (z : ℤ × ℤ) : grid z ∈ rationalGrid :=
  ⟨1, by decide, z, by simp⟩

/-- A translated and complex-scaled copy of the integer grid. -/
@[expose] public def lattice (v u : ℂ) : Set ℂ := Set.range fun z => v + u * grid z

/-- A translated and complex-scaled copy of the field of rational grid coordinates. -/
@[expose] public def plane (v u : ℂ) : Set ℂ :=
  {x | ∃ z ∈ rationalGrid, v + u * z = x}

/-- Every point of a lattice belongs to its rational plane. -/
public theorem lattice_subset_plane (v u : ℂ) : lattice v u ⊆ plane v u := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, grid_mem z, rfl⟩

end MathlibExt.Geometry.Steinhaus
