/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.LongTimeLimit
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the long-time limit of the forward equation

The chain on `{0, 1, 2}` leaves `0` for `1` at rate `1` and for `2` at rate `3`, and `1` and `2`
are absorbing, so it is reducible with two closed classes.

* The limit of the forward equation from the point mass at `0` is `(0, 1/4, 3/4)`, computed from
  the algebraic description of the limiting projection alone.
* The limit from an initial vector on the absorbing states is that vector, although the
  stationary vectors form a plane.
* The limit from a positive initial vector is not positive at the transient state `0`, and it is
  positive at the absorbing state `1`.
-/

open Filter Matrix ProbabilityTheory Set
open scoped Topology

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.LongTimeLimit

/-- The rates of the chain. -/
def Q : Matrix (Fin 3) (Fin 3) ℝ := !![-4, 1, 3; 0, 0, 0; 0, 0, 0]

theorem isRateMatrix_Q : IsRateMatrix Q := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [Q]
  · fin_cases i <;> norm_num [Q, Fin.sum_univ_three]

theorem vecMul_Q (v : Fin 3 → ℝ) : v ᵥ* Q = v 0 • ![-4, 1, 3] := by
  ext j
  fin_cases j <;> simp [Q, vecMul, dotProduct, Fin.sum_univ_three]

example (p : ℝ → Fin 3 → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : p 0 = ![1, 0, 0]) :
    Tendsto p atTop (𝓝 ![0, 1 / 4, 3 / 4]) := by
  obtain ⟨T, -, hfix, hrange, hT⟩ := isRateMatrix_Q.exists_limit_projection
  have h := hT p hp
  have h1 : T ![-4, 1, 3] = 0 := by simpa [vecMul_Q] using hrange ![1, 0, 0]
  have h2 : T ![0, 1, 3] = ![0, 1, 3] := hfix _ (by simp [vecMul_Q])
  have h3 : (![1, 0, 0] : Fin 3 → ℝ) =
      (1 / 4 : ℝ) • ![0, 1, 3] - (1 / 4 : ℝ) • ![-4, 1, 3] := by
    ext j
    fin_cases j <;> norm_num
  have h4 : T ![1, 0, 0] = ![0, 1 / 4, 3 / 4] := by
    rw [h3, map_sub, map_smul, map_smul, h1, h2]
    ext j
    fin_cases j <;> norm_num
  rwa [h0, h4] at h

example (p : ℝ → Fin 3 → ℝ) (a b : ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : p 0 = ![0, a, b]) :
    Tendsto p atTop (𝓝 ![0, a, b]) := by
  obtain ⟨T, -, hfix, -, hT⟩ := isRateMatrix_Q.exists_limit_projection
  have h := hT p hp
  rwa [h0, hfix _ (by simp [vecMul_Q])] at h

-- The absorbing state `1` reaches no other state.
theorem eq_one_of_reachable {j : Fin 3}
    (h : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) 1 j) : j = 1 :=
  (Relation.reflTransGen_iff_eq fun k hk => by fin_cases k <;> norm_num [Q] at hk).1 h

example (p : ℝ → Fin 3 → ℝ) (π : Fin 3 → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : ∀ i, 0 < p 0 i)
    (hlim : Tendsto p atTop (𝓝 π)) : ¬ 0 < π 0 ∧ 0 < π 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (isRateMatrix_Q.pos_iff_of_tendsto hp h0 hlim).1 h 1
      (.single ⟨by decide, by norm_num [Q]⟩)
    exact absurd (eq_one_of_reachable h1) (by decide)
  · refine (isRateMatrix_Q.pos_iff_of_tendsto hp h0 hlim).2 fun j hj => ?_
    rw [eq_one_of_reachable hj]

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.LongTimeLimit
