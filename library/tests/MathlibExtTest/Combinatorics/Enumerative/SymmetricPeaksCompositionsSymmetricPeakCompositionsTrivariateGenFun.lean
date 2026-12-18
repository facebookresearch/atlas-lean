/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Tests for `MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun`
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun

open MetaMathlibExt PowerSeries

/-- The coefficient of `xⁿ` on the left: the trivariate weight sum over compositions of `n`. -/
private noncomputable def lhsCoeff (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
    MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
      MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks)

/-- The coefficient of `xⁿ` on the right-hand side. -/
private noncomputable def rhsCoeff (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
    PowerSeries.X ^ a * PowerSeries.C (MvPolynomial.X (0 : Fin 3)) *
      PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X (0 : Fin 3) ^ 2) *
        PowerSeries.X ^ (2 * a + 1) *
        PowerSeries.mk fun j =>
          MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (j + 1) - 1) 1) 1)

/-- The theorem, restated for the abbreviations. -/
private theorem inst (n : ℕ) : lhsCoeff n = rhsCoeff n :=
  symmetricPeak_compositions_trivariate_genFun n

/-- At `n = 0` only the empty composition contributes. -/
private theorem lhsCoeff_zero : lhsCoeff 0 = 1 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk]
  have h : ∀ c : Composition 0, (MvPolynomial.X (0 : Fin 3) ^ c.length *
      MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
        MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks : MvPolynomial (Fin 3) ℤ) = 1 := by
    intro c
    have hb : c.blocks = [] := (Composition.blocks_eq_nil c).mpr rfl
    have hlen : c.length = 0 := by simp [← Composition.blocks_length, hb]
    rw [hb, hlen]
    simp [symmetricPeakCount, symmetricPeakHeightSum]
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  simp [Finset.sum_const, Finset.card_univ, composition_card]

/-- Evaluating at `y = q = h = 1` counts compositions; there are eight of `4`. -/
private theorem eval_lhsCoeff_four :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (lhsCoeff 4) = 8 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 4,
      MvPolynomial.eval (fun _ => (1 : ℤ)) (MvPolynomial.X (0 : Fin 3) ^ c.length *
        MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
          MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks) = 1 := by
    intro c
    simp
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  decide

/-- The evaluation point `y = 1, q = 0, h = 1`, selecting peak-free compositions. -/
private def peakFreePt : Fin 3 → ℤ := fun i => if i = 1 then 0 else 1

/-- The eight compositions of `4`, explicitly. -/
private def c4 : Composition 4 := ⟨[4], by decide, by decide⟩

private def c31 : Composition 4 := ⟨[3, 1], by decide, by decide⟩

private def c13 : Composition 4 := ⟨[1, 3], by decide, by decide⟩

private def c22 : Composition 4 := ⟨[2, 2], by decide, by decide⟩

private def c211 : Composition 4 := ⟨[2, 1, 1], by decide, by decide⟩

private def c121 : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩

private def c112 : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩

private def c1111 : Composition 4 := ⟨[1, 1, 1, 1], by decide, by decide⟩

/-- The eight compositions of `4` as a finset. -/
private def comps4 : Finset (Composition 4) := {c4, c31, c13, c22, c211, c121, c112, c1111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps4 : Finset.univ = comps4 := by
  have hcard : comps4.card = 8 := by decide
  have hcard' : Fintype.card (Composition 4) = 8 := by rw [composition_card]; decide
  have h : comps4.card = Fintype.card (Composition 4) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps4 h).symm

/-- At `y = 1, q = 0, h = 1` the coefficient counts peak-free compositions; seven of `4`
are peak-free (`1 2 1` is the only one with a symmetric peak). -/
private theorem eval_peakFree_lhsCoeff_four :
    MvPolynomial.eval peakFreePt (lhsCoeff 4) = 7 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 4, MvPolynomial.eval peakFreePt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
        MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks) =
      (if symmetricPeakCount c.blocks = 0 then (1 : ℤ) else 0) := by
    intro c
    have f0 : peakFreePt 0 = 1 := by decide
    have f1 : peakFreePt 1 = 0 := by decide
    have f2 : peakFreePt 2 = 1 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2]
    by_cases hsp : symmetricPeakCount c.blocks = 0 <;> simp [hsp]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps4]
  decide

/-- The evaluation point `y = 1, q = 1, h = 2`, keeping the height variable visible. -/
private def heightPt : Fin 3 → ℤ := fun i => if i = 2 then 2 else 1

/-- The sixteen compositions of `5`, explicitly. -/
private def c5 : Composition 5 := ⟨[5], by decide, by decide⟩

private def c41 : Composition 5 := ⟨[4, 1], by decide, by decide⟩

private def c32 : Composition 5 := ⟨[3, 2], by decide, by decide⟩

private def c311 : Composition 5 := ⟨[3, 1, 1], by decide, by decide⟩

private def c23 : Composition 5 := ⟨[2, 3], by decide, by decide⟩

private def c221 : Composition 5 := ⟨[2, 2, 1], by decide, by decide⟩

private def c212 : Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩

private def c2111 : Composition 5 := ⟨[2, 1, 1, 1], by decide, by decide⟩

private def c14 : Composition 5 := ⟨[1, 4], by decide, by decide⟩

private def c131 : Composition 5 := ⟨[1, 3, 1], by decide, by decide⟩

private def c122 : Composition 5 := ⟨[1, 2, 2], by decide, by decide⟩

private def c1211 : Composition 5 := ⟨[1, 2, 1, 1], by decide, by decide⟩

private def c113 : Composition 5 := ⟨[1, 1, 3], by decide, by decide⟩

private def c1121 : Composition 5 := ⟨[1, 1, 2, 1], by decide, by decide⟩

private def c1112 : Composition 5 := ⟨[1, 1, 1, 2], by decide, by decide⟩

private def c11111 : Composition 5 := ⟨[1, 1, 1, 1, 1], by decide, by decide⟩

/-- The sixteen compositions of `5` as a finset. -/
private def comps5 : Finset (Composition 5) :=
  {c5, c41, c32, c311, c23, c221, c212, c2111, c14, c131, c122, c1211, c113, c1121, c1112,
    c11111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps5 : Finset.univ = comps5 := by
  have hcard : comps5.card = 16 := by decide
  have hcard' : Fintype.card (Composition 5) = 16 := by rw [composition_card]; decide
  have h : comps5.card = Fintype.card (Composition 5) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps5 h).symm

/-- At `y = 1, q = 1, h = 2` the coefficient sums `2 ^ hsp` over the compositions of `5`:
`1 3 1` contributes `4`, `1 2 1 1` and `1 1 2 1` contribute `2` each, and the other
thirteen contribute `1` each, for a total of `21`. -/
private theorem eval_height_lhsCoeff_five :
    MvPolynomial.eval heightPt (lhsCoeff 5) = 21 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 5, MvPolynomial.eval heightPt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
        MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks) =
      2 ^ symmetricPeakHeightSum c.blocks := by
    intro c
    have f0 : heightPt 0 = 1 := by decide
    have f1 : heightPt 1 = 1 := by decide
    have f2 : heightPt 2 = 2 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2, one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps5]
  decide

/-- The evaluation point `y = 2, q = h = 1`, keeping the length variable visible. -/
private def lengthPt : Fin 3 → ℤ := fun i => if i = 0 then 2 else 1

/-- The four compositions of `3`, explicitly. -/
private def c3 : Composition 3 := ⟨[3], by decide, by decide⟩

private def c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩

private def c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩

private def c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩

/-- The four compositions of `3` as a finset. -/
private def comps3 : Finset (Composition 3) := {c3, c21, c12, c111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps3 : Finset.univ = comps3 := by
  have hcard : comps3.card = 4 := by decide
  have hcard' : Fintype.card (Composition 3) = 4 := by rw [composition_card]; decide
  have h : comps3.card = Fintype.card (Composition 3) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps3 h).symm

/-- At `y = 2, q = h = 1` the coefficient sums `2 ^ length` over the compositions of `3`:
the lengths `1`, `2`, `2` and `3` contribute `2 + 4 + 4 + 8`, for a total of `18`. -/
private theorem eval_length_lhsCoeff_three :
    MvPolynomial.eval lengthPt (lhsCoeff 3) = 18 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 3, MvPolynomial.eval lengthPt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
        MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks) =
      2 ^ c.length := by
    intro c
    have f0 : lengthPt 0 = 2 := by decide
    have f1 : lengthPt 1 = 1 := by decide
    have f2 : lengthPt 2 = 1 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2, one_pow, mul_one]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps3]
  decide

-- The `n = 0` instance: only the empty composition contributes.
example : rhsCoeff 0 = 1 := by
  rw [← inst 0]
  exact lhsCoeff_zero

-- Evaluating the `n = 4` instance at `y = q = h = 1` counts the eight compositions of `4`.
example : MvPolynomial.eval (fun _ => (1 : ℤ)) (rhsCoeff 4) = 8 := by
  rw [← inst 4]
  exact eval_lhsCoeff_four

-- Evaluating the `n = 4` instance at `y = 1, q = 0, h = 1` counts peak-free compositions.
example : MvPolynomial.eval peakFreePt (rhsCoeff 4) = 7 := by
  rw [← inst 4]
  exact eval_peakFree_lhsCoeff_four

-- Evaluating the `n = 5` instance at `y = q = 1, h = 2` sums `2 ^ hsp`, for a total of `21`.
example : MvPolynomial.eval heightPt (rhsCoeff 5) = 21 := by
  rw [← inst 5]
  exact eval_height_lhsCoeff_five

-- Evaluating the `n = 3` instance at `y = 2, q = h = 1` sums `2 ^ length`, for `18`.
example : MvPolynomial.eval lengthPt (rhsCoeff 3) = 18 := by
  rw [← inst 3]
  exact eval_length_lhsCoeff_three

end MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun
