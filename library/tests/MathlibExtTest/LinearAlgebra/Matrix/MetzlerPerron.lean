/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for the Perron root of an irreducible Metzler matrix

The `1 × 1` zero matrix is support-irreducible, and shifting it by `1` gives an irreducible
nonnegative matrix. The generator `W = !![-1, 1; 1, -1]` of the two-state chain is an irreducible
Metzler matrix with Perron root `0` and Perron vectors `u = v = (1, 1)`: its Perron root is a
simple root of the characteristic polynomial, every other eigenvalue has negative real part, the
deflated matrix is Hurwitz, and the solution `x(t) = ((1 + e^{-2t}) / 2, (1 - e^{-2t}) / 2)` of
`x' = W x` from `(1, 0)` tends to `((u ⬝ᵥ x(0)) / (u ⬝ᵥ v)) v = (1/2, 1/2)`, its composition to
`v / 2`, and `log (x₀(t) + x₁(t)) / t` to `0`.
-/

open Filter Topology
open scoped Matrix
open MetaMathlibExt.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerron

-- One index: support irreducibility holds through paths of length zero, and the shift by `1`
-- is irreducible in Mathlib's sense, which asks for paths of positive length.
example : IsSupportIrreducible (0 : Matrix (Fin 1) (Fin 1) ℝ) := fun i j => by
  obtain rfl := Subsingleton.elim i j
  exact .refl

example : ((0 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1).IsIrreducible :=
  IsSupportIrreducible.isIrreducible_add_smul_one
    (fun i j => by obtain rfl := Subsingleton.elim i j; exact .refl)
    (fun _ _ _ => le_rfl) (fun _ => by norm_num)

/-- The generator of the symmetric two-state chain. -/
abbrev W : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

theorem hW : ∀ i j, i ≠ j → 0 ≤ W i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem hirr : IsSupportIrreducible W := by
  intro i j
  by_cases h : i = j
  · subst h
    exact .refl
  · refine Relation.ReflTransGen.single ⟨h, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all

theorem hpos : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

theorem hWv : W *ᵥ ![1, 1] = (0 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem huW : ![1, 1] ᵥ* W = (0 : ℝ) • ![1, 1] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- The Perron root `0` is a simple root of the characteristic polynomial `X (X + 2)`.
example : W.charpoly.rootMultiplicity 0 = 1 :=
  hirr.rootMultiplicity_charpoly_eq_one hW hpos hpos hWv huW

-- Every complex eigenvalue other than the Perron root `0` has negative real part.
example : ∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ ≠ ((0 : ℝ) : ℂ) → μ.re < 0 :=
  fun _ hμ hne => hirr.re_lt_of_mem_spectrum hW hpos huW hμ hne

-- `0` and `-2` are the eigenvalues.
example : ((0 : ℝ) : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) :=
  mem_spectrum_of_mulVec_eq_smul (fun h => by simpa using congrFun h 0) hWv

example : (-2 : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp
  norm_num

example : (W - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
    ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1])⁻¹ • Matrix.vecMulVec ![1, 1] ![1, 1]).IsHurwitz :=
  hirr.isHurwitz_sub hW hpos hpos hWv huW

/-- The solution from `(1, 0)`. -/
noncomputable abbrev x (t : ℝ) : Fin 2 → ℝ :=
  ![(1 + Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2]

theorem hx (t : ℝ) : HasDerivAt x (W *ᵥ x t) t := by
  have he : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hWx : W *ᵥ x t = ![-Real.exp (-2 * t), Real.exp (-2 * t)] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hWx, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [div_eq_mul_inv] using (he.const_add 1).div_const 2
  · simpa [div_eq_mul_inv] using (he.const_sub 1).div_const 2

example : Tendsto (fun t => Real.exp (-(0 * t)) • x t) atTop
    (𝓝 ((((![1, 1] : Fin 2 → ℝ) ⬝ᵥ x 0) / ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1])) •
      (![1, 1] : Fin 2 → ℝ))) :=
  hirr.tendsto_exp_neg_mul_smul hW hpos hpos hWv huW fun t _ => hx t

-- The weights: `(u ⬝ᵥ x(0)) / (u ⬝ᵥ v) = 1/2`.
example : ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ x 0) / ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1]) = 1 / 2 := by
  norm_num [dotProduct, Fin.sum_univ_two]

theorem hx0 : ∀ i, 0 ≤ x 0 i := by
  intro i
  fin_cases i <;> norm_num

theorem hx0' : x 0 ≠ 0 := fun h => by
  have := congrFun h 0
  norm_num at this

example : Tendsto (fun t => (∑ i, x t i)⁻¹ • x t) atTop
    (𝓝 ((∑ i, (![1, 1] : Fin 2 → ℝ) i)⁻¹ • ![1, 1])) :=
  hirr.tendsto_normalize hW hpos hWv (fun t _ => hx t) hx0 hx0'

example : Tendsto (fun t => Real.log (∑ i, x t i) / t) atTop (𝓝 0) :=
  hirr.tendsto_log_sum_div hW hpos hWv (fun t _ => hx t) hx0 hx0'

/-- A right and a left eigenvector with nonzero dot product share their eigenvalue: `(0, 1)` is a
left eigenvector of `!![1, 1; 0, 2]` for `2`, so any eigenvalue of the right eigenvector `(1, 1)`
is `2`. -/
example {s : ℝ}
    (h : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] = s • ![1, 1]) : s = 2 :=
  eigenvalue_eq_of_dotProduct_ne_zero (u := ![0, 1]) (by simp [dotProduct]) h
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct])

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerron
