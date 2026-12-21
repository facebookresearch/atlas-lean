/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NoisyKaczmarzTightFrames
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Matrix.NoisyKaczmarzTests

open Filter
open scoped Topology

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

-- With coordinate rows each selected component is reset to the corresponding noise value.
example (n : ℕ) [NeZero n] (e w : Fin n → ℝ) (k : ℕ) :
    let ρ := 1 - 1 / (n : ℝ)
    noisyKaczmarzError (1 : Mat n n) w k e = ρ ^ k * (e ⬝ᵥ e) + (1 - ρ ^ k) * (w ⬝ᵥ w) := by
  have hr (i : Fin n) : (1 : Mat n n) i ≠ 0 := by
    intro h; have := congrFun h i; simp at this
  simpa using (noisyKaczmarzError_tight (1 : Mat n n) hr (c := 1) (by norm_num)
    (by simp) w e).1 k

-- Rows of lengths 1 and 2 give different contraction rates in the two coordinate directions.
private def unequal : Mat 2 2 := !![1, 0; 0, 2]

example (w : Fin 2 → ℝ) : ¬∃ ρ β : ℝ, ∀ k e, noisyKaczmarzError unequal w (k + 1) e =
    ρ * noisyKaczmarzError unequal w k e + β := by
  rintro ⟨ρ, β, h⟩
  have hr (i : Fin 2) : unequal i ≠ 0 := by
    intro z; have := congrFun z i; fin_cases i <;> norm_num [unequal] at this
  obtain ⟨c, _, hc, _, _⟩ := (noisyKaczmarzError_affine_iff unequal hr w ρ β).mp h
  have a := congrArg (fun M : Mat 2 2 => M 0 0) hc
  have b := congrArg (fun M : Mat 2 2 => M 1 1) hc
  norm_num [unequal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at a b; linarith

-- The three unit Mercedes rows sum to zero; identical nonzero noise is therefore inconsistent.
private noncomputable def mercedes : Mat 3 2 :=
  !![1, 0; -(1 / 2), Real.sqrt 3 / 2; -(1 / 2), -(Real.sqrt 3 / 2)]

private theorem mercedes_rows (i : Fin 3) : mercedes i ≠ 0 := by
  intro h; have := congrFun h 0; fin_cases i <;> norm_num [mercedes] at this

private theorem mercedes_gram : mercedesᵀ * mercedes = (3 / 2 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [mercedes, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]

example : ¬∃ x, mercedes *ᵥ x = (fun _ => 1 : Fin 3 → ℝ) := by
  rintro ⟨x, h⟩
  have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
  norm_num [mercedes, mulVec, dotProduct, Fin.sum_univ_two] at a b c; linarith

example : let M := fun k => noisyKaczmarzError mercedes (fun _ => 1) k 0
    M 1 = 1 ∧ M 2 = 3 / 2 ∧ Tendsto M atTop (𝓝 2) := by
  obtain ⟨h, hl⟩ := noisyKaczmarzError_tight mercedes mercedes_rows (by norm_num : 0 < (3 / 2 : ℝ))
    mercedes_gram (fun _ => 1) 0
  have h1 := h 1; have h2 := h 2
  norm_num [dotProduct, Fin.sum_univ_three] at h1 h2 hl
  exact ⟨h1, h2, hl⟩

end Matrix.NoisyKaczmarzTests
