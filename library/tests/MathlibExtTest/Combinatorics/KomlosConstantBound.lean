/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KomlosConstantBound

open scoped ENNReal
open KomlosDiscrepancyWanted MatrixDiscrepancy

namespace MathlibExtTest.Combinatorics.KomlosConstantBound

/-- Constant bound on the Komlós constant implies finiteness. -/
example : komlosConstant < ⊤ :=
  komlosConstant_le_1201.trans_lt ENNReal.ofReal_lt_top

/-- Rectangular `m × n` signing bound exercised on a non-square `2 × 3` admissible matrix. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ) (hA : ColumnAdmissible A) :
    ∃ s : Fin 3 → Fin 2, ‖A.mulVec (fun j => signValue (s j))‖ ≤ 1201 :=
  komlos_signing_1201 A hA

/-- Edge cases `m = 0` and `n = 0` are covered by the rectangular bound. -/
example (A : Matrix (Fin 0) (Fin 4) ℝ) (hA : ColumnAdmissible A) :
    ∃ s : Fin 4 → Fin 2, ‖A.mulVec (fun j => signValue (s j))‖ ≤ 1201 :=
  komlos_signing_1201 A hA

example (A : Matrix (Fin 3) (Fin 0) ℝ) (hA : ColumnAdmissible A) :
    ∃ s : Fin 0 → Fin 2, ‖A.mulVec (fun j => signValue (s j))‖ ≤ 1201 :=
  komlos_signing_1201 A hA

/-- Uniform rectangular vector bound holds. -/
example : UniformRectangularBound :=
  uniformRectangularBound_holds

/-- In every sufficiently large dimension (`n ≥ N`), each admissible square matrix has a single
signing satisfying the quarter-logarithmic bound in every row. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ p N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
    ∀ A : Matrix (Fin n) (Fin n) ℝ, ColumnAdmissible A → ∃ s : Fin n → Fin 2, ∀ i,
      ENNReal.ofReal |A.mulVec (fun j => signValue (s j)) i| ≤ ENNReal.ofReal
        (c * (Real.log n) ^ (1 / 4 : ℝ) * (Real.log (Real.log n)) ^ p) := by
  obtain ⟨c, hc, p, N, hN, h⟩ := bansalJiang2025QuarterLogUpperBound_holds
  refine ⟨c, hc, p, N, hN, fun n hn A hA => ?_⟩
  obtain ⟨s, hs⟩ := (discrepancy_le_iff A _).mp ((dimensionConstant_le_iff n _).mp (h n hn) A hA)
  refine ⟨s, fun i => (ENNReal.ofReal_le_ofReal ?_).trans hs⟩
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A.mulVec (fun j => signValue (s j))) i

/-- Little-o square-root-log corollary specialized at `ε = 1/2`. -/
example : ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, ColumnAdmissible A →
      ∃ e : Fin n → Fin 2, ‖A.mulVec (fun j => signValue (e j))‖ < Real.sqrt (Real.log n) := by
  obtain ⟨N, hN, h⟩ := bansalJiang2025LittleSqrtLogUpperBound_holds (1 / 2) (by norm_num)
  refine ⟨N, hN, fun n hn A hA => ?_⟩
  have hd := (dimensionConstant_le_iff _ _).mp (h n hn) A hA
  obtain ⟨e, he⟩ := (discrepancy_le_iff _ _).mp hd
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs := Real.sqrt_pos.mpr (Real.log_pos hn')
  refine ⟨e, ?_⟩
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 / 2 *
    Real.sqrt (Real.log n))).mp he
  linarith

end MathlibExtTest.Combinatorics.KomlosConstantBound
