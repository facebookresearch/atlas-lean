/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ImportanceWeightSecondMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.ImportanceWeightSecondMoment` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.ImportanceWeightSecondMoment

open Finset Filter Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.ImportanceWeightSecondMoment
open scoped ENNReal

-- The uniform policy on two actions and the policy that always plays the first action.
private noncomputable def unif {S : Type} : StochasticPolicy S (Fin 2) :=
  mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => 0) (ofDet fun _ => 1)

private theorem unif_prob {S : Type} (s : S) (a : Fin 2) :
    (unif : StochasticPolicy S _).prob s a = 1 / 2 := by
  fin_cases a <;> norm_num [unif, mix_prob, ofDet_prob]

private theorem unif_pos {S : Type} (s : S) (a : Fin 2) :
    0 < (unif : StochasticPolicy S _).prob s a := by
  rw [unif_prob]; norm_num

-- The uniform policy covers every policy.
private theorem unif_cov {S : Type} (π : StochasticPolicy S (Fin 2)) (s : S) (a : Fin 2)
    (h : (unif : StochasticPolicy S _).prob s a = 0) : π.prob s a = 0 :=
  absurd h (unif_pos s a).ne'

/-! ### One state and two actions -/

private def M1 : MDP Unit (Fin 2) ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

private theorem M1_stochastic : M1.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M1]⟩

private noncomputable def first : StochasticPolicy Unit (Fin 2) := ofDet fun _ => 0

private theorem C1 (s s' : Unit) : secondMomentMatrix M1 first unif s s' = 2 := by
  norm_num [secondMomentMatrix, Fin.sum_univ_two, first, ofDet_prob, unif_prob, M1]

-- The powers of a matrix indexed by one point.
private theorem pow_unit (C : Matrix Unit Unit ℝ) (H : ℕ) : (C ^ H) () () = C () () ^ H := by
  induction H with
  | zero => simp
  | succ H ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih, pow_succ]

-- Test section: always playing the first action against uniform data, the squared weight has mean
-- `2 ^ H`, and the rate is `λ = 2`.
example (H : ℕ) (s : Unit) : secondMoment M1 M1_stochastic first unif H s = 2 ^ H := by
  rw [(secondMoment_eq M1_stochastic (unif_cov _) H s).2.1, Fintype.sum_unique,
    show s = () from rfl, show (default : Unit) = () from rfl, pow_unit, C1]

example : spectralRadius ℂ ((secondMomentMatrix M1 first unif).map (algebraMap ℝ ℂ)) = 2 := by
  obtain ⟨-, -, -, hlo, hhi, -⟩ := secondMoment_rate (π := first) M1_stochastic
    (unif_cov _)
  have hc : stepMoment first unif = fun _ => 2 := funext fun s => by
    norm_num [stepMoment, Fin.sum_univ_two, first, ofDet_prob, unif_prob]
  simp only [hc, inf'_const, sup'_const] at hlo hhi
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact le_antisymm hhi hlo

/-! ### Two states, one of them absorbing -/

-- From state `0`, the first action moves to either state with probability `1 / 2` and the second
-- moves to state `1`; state `1` is absorbing.
private noncomputable def P2 : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![1 / 2, 1 / 2], ![0, 1]], ![![0, 1], ![0, 1]]]

private noncomputable def M2 : MDP (Fin 2) (Fin 2) ℝ := ⟨fun _ _ => 0, P2⟩

private theorem M2_stochastic : M2.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩ <;> fin_cases s <;> fin_cases a <;>
    (try fin_cases s') <;> norm_num [M2, P2, Fin.sum_univ_two]

-- The target policy plays the first action in state `0` and agrees with the data in state `1`.
private noncomputable def π2 : StochasticPolicy (Fin 2) (Fin 2) :=
  fun s => if s = 0 then ofDet (fun _ => (0 : Fin 2)) s else unif s

private theorem π2_prob (s a : Fin 2) : π2.prob s a = ![![1, 0], ![1 / 2, 1 / 2]] s a := by
  have h0 : ∀ a, π2.prob 0 a = (ofDet fun _ : Fin 2 => (0 : Fin 2)).prob 0 a := fun a => by
    simp only [StochasticPolicy.prob, π2, ite_true]
  have h1 : ∀ a, π2.prob 1 a = (unif : StochasticPolicy (Fin 2) (Fin 2)).prob 1 a := fun a => by
    simp only [StochasticPolicy.prob, π2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  fin_cases s <;> fin_cases a <;> simp [h0, h1, ofDet_prob, unif_prob]

private theorem C2 : secondMomentMatrix M2 π2 unif = !![1, 1; 0, 1] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    norm_num [secondMomentMatrix, Fin.sum_univ_two, π2_prob, unif_prob, M2, P2]

private theorem C2_pow (H : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ H = !![1, (H : ℝ); 0, 1] := by
  induction H with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ H ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem secondMoment_M2 (H : ℕ) (s : Fin 2) :
    secondMoment M2 M2_stochastic π2 unif H s = ![1 + (H : ℝ), 1] s := by
  rw [(secondMoment_eq (π := π2) M2_stochastic (unif_cov _) H s).2.1, C2, C2_pow]
  fin_cases s <;> simp [Fin.sum_univ_two]

-- Test section: from the absorbing state the second moment stays `1`; from the other state it is
-- `1 + H`, so it is unbounded although it grows only linearly.
example (H : ℕ) : secondMoment M2 M2_stochastic π2 unif H 1 = 1 ∧
    secondMoment M2 M2_stochastic π2 unif H 0 = 1 + H :=
  ⟨secondMoment_M2 H 1, secondMoment_M2 H 0⟩

-- Test section: there the rate is `λ = 1`, so a rate `1` does not make the second moment bounded.
example : spectralRadius ℂ ((secondMomentMatrix M2 π2 unif).map (algebraMap ℝ ℂ)) = 1 := by
  obtain ⟨-, -, hm1, hlo, hhi, hpow, -⟩ := secondMoment_rate (π := π2) M2_stochastic
    (unif_cov _)
  set ρ := spectralRadius ℂ ((secondMomentMatrix M2 π2 unif).map (algebraMap ℝ ℂ))
  have hmom : ∀ H : ℕ, (univ.sup' univ_nonempty fun s =>
      secondMoment M2 M2_stochastic π2 unif H s) = 1 + H := fun H => by
    simp only [secondMoment_M2]
    refine le_antisymm (sup'_le _ _ fun s _ => ?_) (le_sup' (fun s => ![1 + (H : ℝ), 1] s)
      (mem_univ 0))
    fin_cases s <;> simp
  have hρ1 : 1 ≤ ρ := le_trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm1)
    hlo
  refine le_antisymm (not_lt.1 fun hlt => ?_) hρ1
  have hρtop : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hμ : 1 < ρ.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hρtop).2 hlt
  have hle : ∀ H : ℕ, ρ.toReal ^ H ≤ 1 + H := fun H => by
    have h := hpow H
    rw [hmom, ← ENNReal.ofReal_toReal hρtop, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  obtain ⟨H, hH, h1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 1 hμ).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1)).exists
  have hpos : 0 < ρ.toReal ^ H := pow_pos (by linarith) H
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast h1
  rw [pow_one, div_lt_iff₀ hpos] at hH
  linarith [hle H]

end CSLibExtTest.Algorithms.Lean.MDP.ImportanceWeightSecondMoment
