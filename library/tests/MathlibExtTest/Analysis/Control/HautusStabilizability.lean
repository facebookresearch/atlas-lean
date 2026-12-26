/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.HautusStabilizability

@[expose] public section

open Matrix MathlibExt.Analysis.Control

namespace MathlibExtTest.Analysis.Control.HautusStabilizability

/-- `A = diag(1, -1)`: an unstable mode `1` and a stable mode `-1`. -/
def diagA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- An input that drives only the stable mode of `diagA`. -/
def stableB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- An output that sees only the stable mode of `diagA`. -/
def stableC : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- The unstable mode of `diagA` is not reached by `stableB`: the first row of `[I - A, B]`
vanishes, so `rank [I - A, B] ≠ 2`. -/
theorem rank_fromCols_ne_two :
    (fromCols ((1 : ℂ) • 1 - diagA.map (algebraMap ℝ ℂ))
      (stableB.map (algebraMap ℝ ℂ))).rank ≠ 2 := by
  intro h
  have hli : LinearIndependent ℂ (fromCols ((1 : ℂ) • 1 - diagA.map (algebraMap ℝ ℂ))
      (stableB.map (algebraMap ℝ ℂ))).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← rank_eq_finrank_span_row, h,
      Fintype.card_fin]
  apply hli.ne_zero 0
  ext j
  rcases j with j | j <;> fin_cases j <;> simp [diagA, stableB]

/-- The unstable mode of `diagA` is not seen by `stableC`: the first column of `[I - A; C]`
vanishes, so `rank [I - A; C] ≠ 2`. -/
theorem rank_fromRows_ne_two :
    (fromRows ((1 : ℂ) • 1 - diagA.map (algebraMap ℝ ℂ))
      (stableC.map (algebraMap ℝ ℂ))).rank ≠ 2 := by
  intro h
  have hli : LinearIndependent ℂ (fromRows ((1 : ℂ) • 1 - diagA.map (algebraMap ℝ ℂ))
      (stableC.map (algebraMap ℝ ℂ))).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_col, h,
      Fintype.card_fin]
  apply hli.ne_zero 0
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [diagA, stableC]

/-- The mode `1` of `diagA`, which `stableB` does not reach, is an eigenvalue of every closed loop
`A + B F`. -/
example (F : Matrix (Fin 1) (Fin 2) ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((diagA + stableB * F).map (algebraMap ℝ ℂ)) := by
  by_contra h
  exact rank_fromCols_ne_two (rank_fromCols_eq_of_notMem_spectrum_add_mul h)

/-- Dually, the mode `1` of `diagA`, which `stableC` does not see, is an eigenvalue of every
`A + L C`. -/
example (L : Matrix (Fin 2) (Fin 1) ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((diagA + L * stableC).map (algebraMap ℝ ℂ)) := by
  by_contra h
  exact rank_fromRows_ne_two (rank_fromRows_eq_of_notMem_spectrum_add_mul h)

/-- No feedback through `stableB` makes `diagA + B F` Hurwitz. -/
example : ¬ ∃ F : Matrix (Fin 1) (Fin 2) ℝ, (diagA + stableB * F).IsHurwitz := fun ⟨_, hF⟩ =>
  rank_fromCols_ne_two (rank_fromCols_eq_of_isHurwitz_add_mul hF (by simp))

/-- No output injection through `stableC` makes `diagA + L C` Hurwitz. -/
example : ¬ ∃ L : Matrix (Fin 2) (Fin 1) ℝ, (diagA + L * stableC).IsHurwitz := fun ⟨_, hL⟩ =>
  rank_fromRows_ne_two (rank_fromRows_eq_of_isHurwitz_add_mul hL (by simp))

/-- With no input (`m = 0`), the unstable scalar system `ẋ = x` has `[I - A, B] = [0]` at `λ = 1`,
of rank `0 < 1`, so no feedback makes `A + B F` Hurwitz. -/
example : ¬ ∃ F : Matrix (Fin 0) (Fin 1) ℝ,
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (0 : Matrix (Fin 1) (Fin 0) ℝ) * F).IsHurwitz := by
  rintro ⟨F, hF⟩
  have h := rank_fromCols_eq_of_isHurwitz_add_mul hF (μ := 1) (by simp)
  have h0 : fromCols ((1 : ℂ) • 1 - (1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ))
      ((0 : Matrix (Fin 1) (Fin 0) ℝ).map (algebraMap ℝ ℂ)) = 0 := by
    ext i j
    rcases j with j | j
    · fin_cases i; fin_cases j; simp
    · exact j.elim0
  rw [h0, rank_zero] at h
  exact zero_ne_one h

end MathlibExtTest.Analysis.Control.HautusStabilizability
