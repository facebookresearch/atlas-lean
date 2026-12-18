/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SupportSystemEncoding
public import MathlibExt.GameTheory.ShortRationalNash
import Mathlib.Tactic

/-!
# Tests for the linear encoding of support systems

* A degenerate game `A = B = [[1, 1], [0, 0]]`: a real solution with unequal supports gives a
  rational one; the integer system has the stated size; a support containing the bottom row has
  no nonnegative real solution of the integer system (negative control).
* Short witnesses: for the degenerate game, `exists_short_rat_isBimatrixNash` bounds each weight's
  numerator and denominator by `58564` bits each. For the signed game, `exists_short_supportSystem`
  bounds the bit lengths of the absolute numerators of both payoff levels.
* A signed zero-sum game with fractional entries: its equilibrium has a negative column level,
  so the encoding uses the negative part `v⁻`; the integer system is solved by the encoding and
  decodes back to the same witness.
-/

open MathlibExt.GameTheory MathlibExt.GameTheory.SupportEnumeration
open MathlibExt.GameTheory.SupportSystemEncoding
open scoped Matrix

namespace MathlibExtTest.GameTheory.SupportSystemEncoding

/-! ### A degenerate game -/

/-- `A = B = [[1, 1], [0, 0]]`: the top row earns `1` and the bottom row `0` against every
column. -/
abbrev degenerate : ExplicitBimatrix where
  rows := 2
  cols := 2
  rows_pos := by norm_num
  cols_pos := by norm_num
  rowPayoff := ![![1, 1], ![0, 0]]
  colPayoff := ![![1, 1], ![0, 0]]

/-- The size of the degenerate game, by evaluation. -/
example : degenerate.size = 26 := by decide +kernel

/-- All payoffs are integers, so the common denominator is `1`. -/
example : commonDen degenerate = 1 := by decide +kernel

/-- The integer system of the degenerate game has `10` equations and `12` variables, within the
general bounds `4 * 26 + 2` and `4 * 26 + 4`. -/
example : Fintype.card (Row (Fin degenerate.rows) (Fin degenerate.cols)) = 10 ∧
    Fintype.card (Col (Fin degenerate.rows) (Fin degenerate.cols)) = 12 :=
  ⟨card_row degenerate, card_col degenerate⟩

/-- A real solution with unequal supports `({top}, univ)` and an irrational column mixture: top
against `(1/√2, 1 - 1/√2)`. -/
theorem degenerate_real_solution :
    SupportSystem (realMatrix degenerate.rowPayoff) (realMatrix degenerate.colPayoff) {0}
      Finset.univ ![1, 0] ![1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2] 1 1 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hs]; exact Real.one_lt_sqrt_two.le
  have h1' : (Real.sqrt 2)⁻¹ ≤ 1 := by simpa using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [realMatrix, degenerate, Fin.sum_univ_two, Fin.forall_fin_two]
  linarith

/-- The real-to-rational bridge gives a rational solution for the same outer supports. -/
example : ∃ (x : Fin 2 → ℚ) (y : Fin 2 → ℚ) (u v : ℚ),
    SupportSystem degenerate.rowPayoff degenerate.colPayoff {0} Finset.univ x y u v :=
  exists_rat_supportSystem_of_real degenerate_real_solution

/-- The encoding of the real solution solves the integer system over `ℝ`. -/
example : (intMatrix degenerate {0} Finset.univ).map (Int.cast : ℤ → ℝ) *ᵥ
    encode (fun i j => (degenerate.rowPayoff i j : ℝ)) (fun i j => (degenerate.colPayoff i j : ℝ))
      ![1, 0] ![1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2] 1 1 =
    fun r => (intRhs degenerate r : ℝ) :=
  (intMatrix_mulVec_encode degenerate_real_solution).2

/-- **Negative control.** With the bottom row in the row support, the support system has no real
solution: that row earns `0` while the top row earns `1`. -/
theorem degenerate_bottom_infeasible (J : Finset (Fin 2)) (x y : Fin 2 → ℝ) (u v : ℝ) :
    ¬ SupportSystem (fun i j => (degenerate.rowPayoff i j : ℝ))
      (fun i j => (degenerate.colPayoff i j : ℝ)) Finset.univ J x y u v := by
  rintro ⟨-, -, -, -, hy1, -, hAu, hAle, -, -⟩
  have h1 := hAu 1 (Finset.mem_univ _)
  have h0 := hAu 0 (Finset.mem_univ _)
  simp [degenerate, Fin.sum_univ_two] at h1 h0 hy1
  linarith

/-- Hence the integer system with the bottom row in the row support has no nonnegative real
solution. -/
example (J : Finset (Fin 2)) :
    ¬ ∃ z : Col (Fin 2) (Fin 2) → ℝ, 0 ≤ z ∧
      (intMatrix degenerate Finset.univ J).map (Int.cast : ℤ → ℝ) *ᵥ z =
        fun r => (intRhs degenerate r : ℝ) := by
  rintro ⟨z, hz, h⟩
  exact degenerate_bottom_infeasible J _ _ _ _ (supportSystem_decode_int hz h)

/-! ### A signed game with fractional entries -/

/-- The zero-sum game `A = [[-1/2, 3], [2, -5/3]]`, `B = -A`. -/
abbrev signed : ExplicitBimatrix where
  rows := 2
  cols := 2
  rows_pos := by norm_num
  cols_pos := by norm_num
  rowPayoff := ![![-1 / 2, 3], ![2, -5 / 3]]
  colPayoff := ![![1 / 2, -3], ![-2, 5 / 3]]

/-- The common denominator is `2 * 2 * 3 * 3 = 36`. -/
example : commonDen signed = 36 := by decide +kernel

/-- Every coefficient of the integer system of `signed` is at most `2 ^ signed.size`. -/
example (I : Finset (Fin 2)) (J : Finset (Fin 2)) r c :
    |intMatrix signed I J r c| ≤ 2 ^ signed.size :=
  abs_intMatrix_le signed I J r c

/-- The fully mixed equilibrium `x = (22/43, 21/43)`, `y = (28/43, 15/43)` with levels
`u = 31/43` and the negative column level `v = -31/43`, checked by kernel evaluation. -/
theorem signed_supportSystem :
    SupportSystem signed.rowPayoff signed.colPayoff Finset.univ Finset.univ
      ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43) := by
  decide +kernel

/-- The rational encoding solves the integer system, with `v⁺ = 0` and `v⁻ = 31/43`, and decodes
back to the same witness. -/
example :
    (intMatrix signed Finset.univ Finset.univ).map (Int.cast : ℤ → ℚ) *ᵥ
        encode (fun i j => (signed.rowPayoff i j : ℚ)) (fun i j => (signed.colPayoff i j : ℚ))
          ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43) =
        (fun r => (intRhs signed r : ℚ)) ∧
      encode (fun i j => (signed.rowPayoff i j : ℚ)) (fun i j => (signed.colPayoff i j : ℚ))
          ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43)
          (.inr (.inr (.inl .vNeg))) = 31 / 43 ∧
      encode (fun i j => (signed.rowPayoff i j : ℚ)) (fun i j => (signed.colPayoff i j : ℚ))
          ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43)
          (.inr (.inr (.inl .vPos))) = 0 ∧
      decodeV (encode (fun i j => (signed.rowPayoff i j : ℚ))
          (fun i j => (signed.colPayoff i j : ℚ))
          ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43)) = -31 / 43 := by
  have h : SupportSystem (fun i j => (signed.rowPayoff i j : ℚ))
      (fun i j => (signed.colPayoff i j : ℚ)) Finset.univ Finset.univ
      ![22 / 43, 21 / 43] ![28 / 43, 15 / 43] (31 / 43) (-31 / 43) := by
    exact signed_supportSystem
  refine ⟨(intMatrix_mulVec_encode h).2, ?_, ?_, decode_encode.2.2.2⟩ <;>
    norm_num [encode]

/-- For `31/43 - 0`, the absolute numerator uses at most `13` bits and the denominator uses at
most `12` bits, by the difference bound with `k = 6`. -/
example : ((31 / 43 : ℚ) - 0).num.natAbs.size ≤ 2 * 6 + 1 ∧ ((31 / 43 : ℚ) - 0).den.size ≤ 2 * 6 :=
  size_sub_le (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Short rational equilibria of the two games -/

/-- The degenerate game has a Nash equilibrium with rational weights. In lowest terms, each
weight's numerator and denominator use at most `(9 * 26 + 8) ^ 2 = 58564` bits each. -/
example : ∃ (x y : Fin 2 → ℚ) (σ τ : Convexity.StdSimplex ℝ (Fin 2)),
    (⇑σ.weights = fun i => (x i : ℝ)) ∧ (⇑τ.weights = fun j => (y j : ℝ)) ∧
    LemkeHowsonWanted.IsBimatrixNash degenerate.realRowPayoff degenerate.realColPayoff σ τ ∧
    (∀ i, (x i).num.natAbs.size ≤ 58564 ∧ (x i).den.size ≤ 58564) ∧
    (∀ j, (y j).num.natAbs.size ≤ 58564 ∧ (y j).den.size ≤ 58564) := by
  obtain ⟨x, y, -, -, σ, τ, hσ, hτ, hN, -, -, hx, hy, -⟩ :=
    exists_short_rat_isBimatrixNash degenerate
  have hs : (9 * degenerate.size + 8) ^ 2 = 58564 := by decide +kernel
  rw [hs] at hx hy
  exact ⟨x, y, σ, τ, hσ, hτ, hN, hx, hy⟩

/-- For the signed game with full outer supports, the cast of `signed_supportSystem` supplies a
real solution. The rational solution given by `exists_short_supportSystem` has an absolute
numerator of at most `2 * (9 * signed.size + 8) ^ 2 + 1` bits for each payoff level. -/
example : ∃ (x' y' : Fin 2 → ℚ) (u' v' : ℚ),
    SupportSystem signed.rowPayoff signed.colPayoff Finset.univ Finset.univ x' y' u' v' ∧
    u'.num.natAbs.size ≤ 2 * (9 * signed.size + 8) ^ 2 + 1 ∧
    v'.num.natAbs.size ≤ 2 * (9 * signed.size + 8) ^ 2 + 1 := by
  obtain ⟨x', y', u', v', h, -, -, hu, hv, -⟩ :=
    exists_short_supportSystem signed _ _ signed_supportSystem.ratCast
  exact ⟨x', y', u', v', h, hu.1, hv.1⟩

end MathlibExtTest.GameTheory.SupportSystemEncoding
