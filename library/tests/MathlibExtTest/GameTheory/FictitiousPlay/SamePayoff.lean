/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.SamePayoff
import MathlibExt.GameTheory.PotentialGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for fictitious play when both players receive the same payoff

* No round: the empirical frequencies are `0`.
* The coordination game: the Nash gap is `0` at the pair of uniform laws and `2` at a pair of
  different pure actions; after two rounds of the alternating run the column player's belief about
  the rows is uniform; the bound on the weighted gaps with payoffs in `[0, 1]` is `3` for every
  horizon.
* An exact potential in the sense of `MathlibExt.GameTheory.PotentialGame.IsExactPotential`, for
  two players with two actions each and costs the negatives of the payoffs, gives the two
  conditions of the potential theorem, hence its conclusion.
-/

open Finset Filter Topology Convexity MathlibExt.GameTheory.FictitiousPlay
  MathlibExt.GameTheory.IdentityCoordination MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExtTest.GameTheory.FictitiousPlay.SamePayoff

/-- With no round, every empirical frequency is $0$. -/
theorem frequency_zero (act : ℕ → Fin 2) (i : Fin 2) : frequency act 0 i = 0 := by
  simp [frequency]

/-- In the coordination game the Nash gap of the pair of uniform laws is $0$. -/
theorem nashGap_uniform :
    nashGap (payoff (A := Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) = 0 := by
  have h : ∀ i : Fin 2, ∑ j, payoff i j * (1 / 2 : ℝ) = 1 / 2 := by
    intro i
    fin_cases i <;> simp [payoff]
  have h' : ∀ j : Fin 2, ∑ i, (1 / 2 : ℝ) * payoff i j = 1 / 2 := by
    intro j
    fin_cases j <;> simp [payoff]
  have h1 : univ.sup' univ_nonempty (fun i : Fin 2 => ∑ j, payoff i j * (1 / 2 : ℝ)) =
      1 / 2 := by
    simp only [h]
    exact sup'_const _ _
  have h2 : univ.sup' univ_nonempty (fun j : Fin 2 => ∑ i, (1 / 2 : ℝ) * payoff i j) =
      1 / 2 := by
    simp only [h']
    exact sup'_const _ _
  rw [nashGap, h1, h2]
  simp [payoff]
  norm_num

/-- In the coordination game the Nash gap of the pure pair (row $0$, column $1$) is $2$: each
player gains $1$ by switching. -/
theorem nashGap_miscoordination :
    nashGap (payoff (A := Fin 2)) (fun i => if i = 0 then (1 : ℝ) else 0)
      (fun j => if j = 1 then (1 : ℝ) else 0) = 2 := by
  have h1 : univ.sup' univ_nonempty (fun i : Fin 2 => ∑ j, payoff i j *
      (if j = 1 then (1 : ℝ) else 0)) = 1 := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
    · fin_cases i <;> simp [payoff]
    · exact le_trans (by simp [payoff]) (le_sup' _ (mem_univ 1))
  have h2 : univ.sup' univ_nonempty (fun j : Fin 2 => ∑ i, (if i = 0 then (1 : ℝ) else 0) *
      payoff i j) = 1 := by
    refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j <;> simp [payoff]
    · exact le_trans (by simp [payoff]) (le_sup' _ (mem_univ 0))
  rw [nashGap, h1, h2]
  simp [payoff]
  norm_num

/-- After two rounds of the alternating run, the column player's belief about the rows is
uniform: each row was played once and has prior weight $1/2$. -/
theorem belief_alternatingRun_two (i : Fin 2) :
    belief alternatingRun.priorCol alternatingRun.massCol alternatingRun.row 2 i = 1 / 2 := by
  have hc : #{s ∈ range 2 | alternatingRun.row s = i} = 1 := by
    fin_cases i <;> decide
  simp only [belief, hc]
  change (1 * (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)).weights i + ((1 : ℕ) : ℝ)) /
    (1 + ((2 : ℕ) : ℝ)) = 1 / 2
  rw [StdSimplex.weights_barycenter_apply]
  norm_num

/-- The bound on the weighted Nash gaps of the beliefs, for the alternating run and payoffs in
$[0, 1]$: at most $3$ for every horizon. -/
theorem sum_bound_alternatingRun (n : ℕ) :
    ∑ t ∈ range n, min (alternatingRun.massCol + t) (alternatingRun.massRow + t) *
        nashGap payoff (belief alternatingRun.priorCol alternatingRun.massCol
          alternatingRun.row t) (belief alternatingRun.priorRow alternatingRun.massRow
          alternatingRun.col t) /
        ((alternatingRun.massCol + (t + 1)) * (alternatingRun.massRow + (t + 1))) ≤ 3 := by
  have h := sum_nashGap_belief_le alternatingRun (a := 0) (b := 1)
    (fun i j => by unfold payoff; split_ifs <;> norm_num) n
  linarith

/-- An exact potential for two players with two actions each, with costs the negatives of the
payoffs and the negative of $\Phi$ as potential, gives the two conditions of the potential
theorem. -/
theorem conditions_of_isExactPotential (A B Φ : Bool → Bool → ℝ)
    (h : MathlibExt.GameTheory.PotentialGame.IsExactPotential (S := fun _ : Fin 2 => Bool)
      (fun k s => if k = 0 then -A (s 0) (s 1) else -B (s 0) (s 1))
      (fun s => -Φ (s 0) (s 1))) :
    (∀ i i' j, A i j - A i' j = Φ i j - Φ i' j) ∧
      ∀ i j j', B i j - B i j' = Φ i j - Φ i j' := by
  constructor
  · intro i i' j
    have := h ![i', j] 0 i
    simp only [↓reduceIte, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by
      decide), Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith
  · intro i j j'
    have := h ![i, j'] 1 j
    simp only [one_ne_zero, ↓reduceIte, Function.update_self, Function.update_of_ne
      (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    linarith

/-- For two players with two actions each and an exact potential, with costs the negatives of the
payoffs, every limit point of the pair of empirical frequencies of a run of fictitious play is a
Nash equilibrium. -/
theorem isBimatrixNash_of_isExactPotential (A B Φ : Bool → Bool → ℝ)
    (h : MathlibExt.GameTheory.PotentialGame.IsExactPotential (S := fun _ : Fin 2 => Bool)
      (fun k s => if k = 0 then -A (s 0) (s 1) else -B (s 0) (s 1))
      (fun s => -Φ (s 0) (s 1))) (r : Run A B) (x y : StdSimplex ℝ Bool)
    (hxy : ∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |frequency r.row t i - x.weights i| < ε) ∧
      ∀ j, |frequency r.col t j - y.weights j| < ε) :
    IsBimatrixNash A B x y :=
  (tendsto_nashGap_frequency_of_potential (conditions_of_isExactPotential A B Φ h).1
    (conditions_of_isExactPotential A B Φ h).2 r).2 x y hxy

end MathlibExtTest.GameTheory.FictitiousPlay.SamePayoff
