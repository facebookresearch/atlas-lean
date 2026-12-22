/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.EvidenceGamePeaks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the peaks of mixtures in evidence games

A game with two types, of values $0$ and $1$, prior $1/2$ each, no message but the whole truth, and
quadratic loss $h_t(x) = -(x - w_t)^2$, so that the peak of a probability vector $q$ is
$q_0 \cdot 0 + q_1 \cdot 1 = q_1$.

* The peaks of the types are $0$ and $1$. The mixture of the two point masses with weights $1/2$
  has peak $1/2$, which the first item places between $0$ and $1$.
* Every peak lies in $[0, 1]$, and the rewards $-1$ and $2$ are strictly worse for the principal
  than $0$ and $1$, for both types.
* The peak along the segment from one point mass to the other is continuous, by the third item;
  here it is the identity.
-/

namespace DomainsTest.Economics.MechanismDesign.EvidenceGamePeaks

open Finset Domains.Economics.MechanismDesign.EvidenceGames
  MathlibExt.Probability.FiniteDist MathlibExt.Analysis.Calculus.SinglePeaked

/-! ### The game -/

-- The values of the two types.
private noncomputable def w : Fin 2 → ℝ := ![0, 1]

-- Under a probability vector, the average quadratic loss is a downward parabola with vertex at the
-- second entry.
private theorem loss_eq (q : Fin 2 → ℝ) (hq : ∑ t, q t = 1) :
    (fun y => ∑ t, q t * -(y - w t) ^ 2) = fun y => -(y - q 1) ^ 2 + (q 1 ^ 2 - q 1) := by
  funext y
  rw [Fin.sum_univ_two] at hq ⊢
  have h0 : q 0 = 1 - q 1 := by linarith
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, h0]
  ring

-- The derivative of the average quadratic loss under a probability vector.
private theorem hasDerivAt_loss (q : Fin 2 → ℝ) (hq : ∑ t, q t = 1) (x : ℝ) :
    HasDerivAt (fun y => ∑ t, q t * -(y - w t) ^ 2) (-(2 * (x - q 1))) x := by
  rw [loss_eq q hq]
  have h := (((hasDerivAt_id x).sub_const (q 1)).pow 2).neg.add_const (q 1 ^ 2 - q 1)
  convert h using 1 <;> simp

private theorem isSinglePeaked_loss (q : Fin 2 → ℝ) (hq : ∑ t, q t = 1) :
    IsSinglePeaked fun x => ∑ t, q t * -(x - w t) ^ 2 := by
  refine ⟨fun x => (hasDerivAt_loss q hq x).differentiableAt, q 1, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_loss q hq _).deriv]
    ring
  · intro x hx
    rw [(hasDerivAt_loss q hq x).deriv]
    linarith
  · intro x hx
    rw [(hasDerivAt_loss q hq x).deriv]
    linarith

-- Two types, each sending only the whole truth, with quadratic loss.
private noncomputable def game : EvidenceGame (Fin 2) where
  prior := ![1 / 2, 1 / 2]
  prior_pos := by
    intro t
    fin_cases t <;> norm_num
  sum_prior := by
    rw [Fin.sum_univ_two]
    norm_num
  messages t := {t}
  mem_messages_self t := mem_singleton_self t
  mem_messages_trans hs hr := by
    rw [mem_singleton] at hs hr ⊢
    rw [hr, hs]
  payoff t x := -(x - w t) ^ 2
  isSinglePeaked_mix q hq := isSinglePeaked_loss q hq.2

-- The peak of a probability vector is its second entry.
private theorem value_game {q : Fin 2 → ℝ} (hq : ∑ t, q t = 1) : game.value q = q 1 :=
  peak_eq_of_deriv_eq_zero (isSinglePeaked_loss q hq) (by
    rw [(hasDerivAt_loss q hq _).deriv]
    ring)

private theorem typeValue_game (t : Fin 2) : game.typeValue t = w t := by
  rw [EvidenceGame.typeValue, value_game (by simp)]
  fin_cases t <;> simp [w]

private theorem iInf_typeValue : (⨅ t, game.typeValue t) = 0 := by
  simp_rw [typeValue_game]
  refine le_antisymm (ciInf_le (f := w) (Set.finite_range w).bddBelow (0 : Fin 2))
    (le_ciInf fun t => ?_)
  fin_cases t <;> simp [w]

private theorem iSup_typeValue : (⨆ t, game.typeValue t) = 1 := by
  simp_rw [typeValue_game]
  refine le_antisymm (ciSup_le fun t => ?_)
    (le_ciSup (f := w) (Set.finite_range w).bddAbove (1 : Fin 2))
  fin_cases t <;> simp [w]

/-! ### The first item -/

-- The point masses on the two types, with weights `1/2` each.
private noncomputable def qs : Fin 2 → Fin 2 → ℝ := ![Pi.single 0 1, Pi.single 1 1]

private noncomputable def lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem isDist_qs (i : Fin 2) : IsDist (qs i) := by
  fin_cases i
  · exact ⟨fun t => by fin_cases t <;> simp [qs], by simp [qs]⟩
  · exact ⟨fun t => by fin_cases t <;> simp [qs], by simp [qs]⟩

/-- The mixture of the two point masses has peak $1/2$, between the peaks $0$ and $1$ of the types,
which bound it by the first item. -/
example : (⨅ i, game.value (qs i)) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ ⨆ i, game.value (qs i) := by
  have hmix : game.value (fun t => ∑ i, lam i * qs i t) = 1 / 2 := by
    rw [value_game]
    · simp [lam, qs, Fin.sum_univ_two]
    · simp [lam, qs, Fin.sum_univ_two]
      norm_num
  have h := (game.value_mix_between_and_continuousOn).1 2 lam qs
    (fun i => by fin_cases i <;> simp [lam]) (by simp [lam, Fin.sum_univ_two]; norm_num) isDist_qs
  rw [hmix] at h
  exact h

/-! ### The second item -/

/-- Every peak lies in $[0, 1]$. -/
example (q : Fin 2 → ℝ) (hq : IsDist q) : 0 ≤ game.value q ∧ game.value q ≤ 1 := by
  have h := (game.value_mix_between_and_continuousOn).2.1 q hq
  rw [iInf_typeValue, iSup_typeValue] at h
  exact h

/-- The reward $-1$ is strictly worse than $0$ for both types. -/
example (t : Fin 2) : game.payoff t (-1) < game.payoff t 0 := by
  have h := (game.value_mix_between_and_continuousOn).2.2.1 t (-1)
  rw [iInf_typeValue] at h
  exact h (by norm_num)

/-- The reward $2$ is strictly worse than $1$ for both types. -/
example (t : Fin 2) : game.payoff t 2 < game.payoff t 1 := by
  have h := (game.value_mix_between_and_continuousOn).2.2.2.1 t 2
  rw [iSup_typeValue] at h
  exact h (by norm_num)

/-! ### The third item -/

-- The segment from the point mass on type `0` to the point mass on type `1`.
private noncomputable def seg (s : ℝ) : Fin 2 → ℝ := ![1 - s, s]

private theorem isDist_seg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsDist (seg s) := by
  refine ⟨fun t => ?_, by simp [seg, Fin.sum_univ_two]⟩
  fin_cases t <;> simp [seg] <;> linarith [hs.1, hs.2]

/-- The peak along the segment is continuous, by the third item. -/
theorem continuousOn_value_seg : ContinuousOn (fun s => game.value (seg s)) (Set.Icc 0 1) := by
  refine (game.value_mix_between_and_continuousOn).2.2.2.2.comp ?_ fun s hs => isDist_seg hs
  refine Continuous.continuousOn (continuous_pi fun t => ?_)
  fin_cases t
  · exact continuous_const.sub continuous_id
  · exact continuous_id

/-- Here the peak along the segment is the identity. -/
example (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : game.value (seg s) = s := by
  rw [value_game (isDist_seg hs).2]
  simp [seg]

end DomainsTest.Economics.MechanismDesign.EvidenceGamePeaks
