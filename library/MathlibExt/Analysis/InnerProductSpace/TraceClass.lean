/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Trace-class operators on a complex Hilbert space

`HilbertBasis.traceMass` sums the positive diagonal of the operator modulus `CFC.abs A`,
the positive square root of `A.adjoint * A`. The sum lives in `ℝ≥0∞`, so an infinite
mass cannot be confused with zero. `ContinuousLinearMap.IsTraceClass` asks for a basis
with finite mass. Neither countability nor a nonempty basis is required.

The complex `HilbertBasis.basisTrace` takes a proof of absolute convergence. With Lean's
inner product linear in the second argument its summand is `⟪b i, A (b i)⟫_ℂ`.
This construction takes the basis as an argument; it does not assert basis independence.

Source: J. Peterson, *Notes on von Neumann algebras* (April 5, 2013), §2.1.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type v}

/-- The unordered extended nonnegative sum of the diagonal of the positive operator `|A|`
with respect to `b`. -/
noncomputable def HilbertBasis.traceMass (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (inner ℂ ((CFC.abs A) (b i)) (b i)).re

/-- A bounded operator is trace class if its modulus has finite diagonal sum for some
Hilbert basis. Indices in the universe of `H` suffice: any basis can be indexed by its range. -/
def ContinuousLinearMap.IsTraceClass (A : H →L[ℂ] H) : Prop :=
  ∃ (κ : Type u) (b : HilbertBasis κ ℂ H), b.traceMass A < ∞

/-- The complex diagonal sum in `b`, defined on the domain of absolute convergence. -/
noncomputable def HilbertBasis.basisTrace (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (_ : Summable fun i => ‖inner ℂ (b i) (A (b i))‖) : ℂ :=
  ∑' i, inner ℂ (b i) (A (b i))

/-- A finite-mass basis witnesses trace class even if its index type lives in another universe.
Reindexing by the set of basis vectors leaves the terms of the sum unchanged. -/
theorem HilbertBasis.isTraceClass_of_traceMass_lt_top (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (h : b.traceMass A < ∞) : A.IsTraceClass := by
  let e := Equiv.ofInjective b b.orthonormal.linearIndependent.injective
  have hs : Set.range (b ∘ e.symm) = Set.range b := e.symm.surjective.range_comp b
  let c := HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) (by rw [hs, b.dense_span])
  refine ⟨Set.range b, c, ?_⟩
  simpa only [traceMass, c, HilbertBasis.coe_mk, Function.comp_apply,
    e.symm.tsum_eq (fun i => ENNReal.ofReal (inner ℂ ((CFC.abs A) (b i)) (b i)).re)] using h

@[simp] theorem HilbertBasis.traceMass_zero (b : HilbertBasis ι ℂ H) : b.traceMass 0 = 0 := by
  simp [traceMass]

/-- If a positive operator is diagonal in `b`, its mass is the extended sum of its eigenvalues. -/
theorem HilbertBasis.traceMass_of_nonneg_diagonal (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : 0 ≤ A) (r : ι → ℝ) (h : ∀ i, A (b i) = (r i : ℂ) • b i) :
    b.traceMass A = ∑' i, ENNReal.ofReal (r i) := by
  rw [traceMass, CFC.abs_of_nonneg A hA]
  apply tsum_congr
  intro i
  rw [h i, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

/-- On an infinite Hilbert basis the identity has infinite mass: each vector contributes one. -/
@[simp] theorem HilbertBasis.traceMass_one_of_infinite [Infinite ι] (b : HilbertBasis ι ℂ H) :
    b.traceMass 1 = ∞ := by
  simp [traceMass, inner_self_eq_norm_sq_to_K, b.orthonormal.1]

@[simp] theorem ContinuousLinearMap.isTraceClass_zero : (0 : H →L[ℂ] H).IsTraceClass := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  exact b.isTraceClass_of_traceMass_lt_top (by simp)

/-- Every bounded operator on a finite-dimensional complex Hilbert space is trace class. -/
theorem ContinuousLinearMap.isTraceClass_of_finiteDimensional [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) : A.IsTraceClass := by
  apply (stdOrthonormalBasis ℂ H).toHilbertBasis.isTraceClass_of_traceMass_lt_top
  simp [HilbertBasis.traceMass, tsum_fintype, ENNReal.sum_lt_top]

/-- The identity is trace class exactly in finite dimension, including dimension zero. -/
theorem ContinuousLinearMap.isTraceClass_one_iff :
    (1 : H →L[ℂ] H).IsTraceClass ↔ FiniteDimensional ℂ H := by
  refine ⟨?_, fun _ => isTraceClass_of_finiteDimensional 1⟩
  rintro ⟨κ, b, h⟩
  rcases finite_or_infinite κ with hκ | hκ
  · let _ := Fintype.ofFinite κ
    exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  · simp at h

section BasisTrace
omit [CompleteSpace H]

/-- For an absolutely summable diagonal, the finite partial sums converge to the basis trace. -/
theorem HilbertBasis.hasSum_basisTrace (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (h : Summable fun i => ‖inner ℂ (b i) (A (b i))‖) :
    HasSum (fun i => inner ℂ (b i) (A (b i))) (b.basisTrace A h) :=
  h.of_norm.hasSum

/-- On a finite Hilbert basis the complex diagonal sum agrees with the algebraic trace. -/
theorem HilbertBasis.basisTrace_eq_trace [Finite ι] (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    b.basisTrace A .of_finite = LinearMap.trace ℂ H A.toLinearMap := by
  let _ := Fintype.ofFinite ι
  simpa [basisTrace, tsum_fintype] using
    (LinearMap.trace_eq_sum_inner A.toLinearMap b.toOrthonormalBasis).symm

open InnerProductSpace ContinuousLinearMap

/-- The absolute values of the diagonal entries of a rank-one operator are summable in any basis. -/
theorem HilbertBasis.summable_norm_diagonal_rankOne (b : HilbertBasis ι ℂ H) (x y : H) :
    Summable fun i => ‖inner ℂ (b i) (rankOne ℂ x y (b i))‖ := by
  simpa only [inner_right_rankOne_apply, mul_comm] using (b.summable_inner_mul_inner y x).norm

/-- The basis trace of the operator `z ↦ ⟪y, z⟫_ℂ • x` is `⟪y, x⟫_ℂ`. -/
theorem HilbertBasis.basisTrace_rankOne (b : HilbertBasis ι ℂ H) (x y : H) :
    b.basisTrace (rankOne ℂ x y) (b.summable_norm_diagonal_rankOne x y) = inner ℂ y x := by
  simpa only [basisTrace, inner_right_rankOne_apply, mul_comm] using b.tsum_inner_mul_inner y x

end BasisTrace

open InnerProductSpace ContinuousLinearMap

private theorem abs_rankOne (x y : H) :
    CFC.abs (rankOne ℂ x y) = (‖x‖ / ‖y‖) • rankOne ℂ y y := by
  by_cases hy : y = 0
  · simp [hy]
  have hnorm := norm_ne_zero_iff.mpr hy
  have hp : 0 ≤ rankOne ℂ y y := nonneg_iff_isPositive.mpr (isPositive_rankOne_self y)
  rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) (smul_nonneg (by positivity) hp),
    star_eq_adjoint, adjoint_rankOne, smul_mul_smul_comm, mul_def, mul_def,
    rankOne_comp_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow]
  change _ • ((↑(‖y‖ ^ 2) : ℂ) • _) = (↑(‖x‖ ^ 2) : ℂ) • _
  rw [Complex.coe_smul, Complex.coe_smul, smul_smul]
  congr 1
  field_simp

/-- The mass of a rank-one operator in any Hilbert basis is the product of the vector norms. -/
theorem HilbertBasis.traceMass_rankOne (b : HilbertBasis ι ℂ H) (x y : H) :
    b.traceMass (rankOne ℂ x y) = ENNReal.ofReal (‖x‖ * ‖y‖) := by
  let r := ‖x‖ / ‖y‖
  have hr : r * ‖y‖ ^ 2 = ‖x‖ * ‖y‖ := by
    by_cases h : y = 0
    · simp [r, h]
    · dsimp [r]
      field_simp [norm_ne_zero_iff.mpr h]
  have hd (i : ι) : (inner ℂ ((CFC.abs (rankOne ℂ x y)) (b i)) (b i)).re =
      r * (inner ℂ y (b i) * inner ℂ (b i) y).re := by
    rw [abs_rankOne, _root_.smul_apply, ← Complex.coe_smul, inner_smul_left,
      inner_left_rankOne_apply, mul_comm (inner ℂ (b i) y), Complex.conj_ofReal]
    simp [r, Complex.mul_re]
  have hs := ((b.hasSum_inner_mul_inner y y).mapL Complex.reCLM).mul_left r
  have hreal : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  let f := fun i => (inner ℂ ((CFC.abs (rankOne ℂ x y)) (b i)) (b i)).re
  have hsum : HasSum f (‖x‖ * ‖y‖) := by
    simpa only [f, hd, Complex.reCLM_apply, hreal, hr] using hs
  have hn (i) : 0 ≤ f i :=
    (nonneg_iff_isPositive.mp (CFC.abs_nonneg (rankOne ℂ x y))).re_inner_nonneg_left (b i)
  exact (ENNReal.ofReal_tsum_of_nonneg hn hsum.summable).symm.trans
    (congrArg ENNReal.ofReal hsum.tsum_eq)

/-- Every rank-one operator is trace class, even on a nonseparable Hilbert space. -/
theorem InnerProductSpace.isTraceClass_rankOne (x y : H) : (rankOne ℂ x y).IsTraceClass := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  apply b.isTraceClass_of_traceMass_lt_top
  rw [b.traceMass_rankOne]
  exact ENNReal.ofReal_lt_top
