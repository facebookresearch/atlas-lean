/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ReversedReconstructedYule

@[expose] public section

open Phylogenetics.Reconstructed Real

private noncomputable def halfSample : Parameters :=
  ⟨2, 1, ⟨1 / 2, by norm_num⟩, by norm_num, by norm_num⟩

-- Incomplete sampling can yield an exactly linear clock: ψλ = λ − μ, even though μ ≠ 0.
example (t : ℝ) : halfSample.clock t = t := by
  change log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * t) - 1)) = t
  norm_num

-- A death threshold reached exactly at an event time is no longer counted as surviving.
example (z : Fin 1 → ℝ) (h : z 0 = 1) : reconstructed halfSample z 1 = 0 := by
  rw [(time_rescaling halfSample z (by norm_num : (0 : ℝ) ≤ 1)).1]
  change {i : Fin 1 | log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * 1) - 1)) < z i}.ncard = 0
  have hz : ∀ i, z i = 1 := fun i => Subsingleton.elim i 0 ▸ h
  simp only [hz]
  norm_num

private noncomputable def quarterSample : Parameters :=
  ⟨2, 1, ⟨1 / 4, by norm_num⟩, by norm_num, by norm_num⟩

-- For a genuinely nonlinear clock, two Yule waits of log 2 give event times log 3 and log 7,
-- not log 3 and log 9: the second calendar wait depends on the first event time.
example : nextEvent quarterSample 0 (log 2) = log 3 ∧
    nextEvent quarterSample (log 3) (log 2) = log 7 := by
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  norm_num [nextEvent, Parameters.inverseClock, Parameters.clock, Parameters.survivalDenominator,
    Parameters.growth, Parameters.sampledBirth, quarterSample, max_eq_right h₂, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2), exp_log (by norm_num : (0 : ℝ) < 3)]

-- The conditional survival factors use two distinct merger partners; the stem is not a merger.
example : pendantUnmerged 2 4 = 1 / 6 ∧ pendantUnmerged 1 4 = 0 := by
  norm_num [pendantUnmerged, Nat.choose]

-- The same calendar waiting interval (log 2) has different conditional survival at two epochs.
example : (ProbabilityTheory.expMeasure 1).real {e | log 2 < nextEvent quarterSample 0 e} = 2/3 ∧
    (ProbabilityTheory.expMeasure 1).real
      {e | log 4 < nextEvent quarterSample (log 2) e} = 3/5 := by
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₄ : log 2 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  have tail {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (ProbabilityTheory.expMeasure 1).real {e | t < nextEvent quarterSample s e} =
        quarterSample.survivalDenominator s / quarterSample.survivalDenominator t := by
    have h := nextEvent_survival quarterSample (j := 1) (by decide) hs hst
    rw [quarterSample.integral_rate hs hst] at h
    simp only [Nat.cast_one, one_mul, neg_sub, exp_sub] at h
    have hd (x : ℝ) (hx : 0 ≤ x) : 0 < quarterSample.survivalDenominator x := by
      have h := one_le_exp hx
      norm_num [Parameters.survivalDenominator, Parameters.growth, Parameters.sampledBirth,
        quarterSample]
      linarith
    simpa only [Parameters.clock, exp_log (hd s hs), exp_log (hd t (hs.trans hst))] using h
  rw [tail le_rfl h₂, tail h₂ h₄]
  norm_num [Parameters.survivalDenominator, Parameters.growth, Parameters.sampledBirth,
    quarterSample, exp_log (by norm_num : (0 : ℝ) < 2), exp_log (by norm_num : (0 : ℝ) < 4)]

open MathlibExt.Biology.PopulationGenetics.Coalescent (RankedHistory LineagePair splitHistory)

-- Swapping the two outside labels sends the first merger {0,1} to {2,1}; which individual
-- is still on its pendant edge changes on this history, even though its distribution does not.
example (tail : RankedHistory 2) :
    let pair : LineagePair 3 := ⟨{0, 1}, by decide⟩
    let h := (splitHistory 1).symm (pair, tail)
    0 ∈ ((splitHistory 1 h).1).val ∧
      0 ∉ ((splitHistory 1 (relabelHistory 3 (Equiv.swap 0 2) h)).1).val := by
  dsimp only
  rw [relabelHistory]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change (0 : Fin 3) ∈ ({0, 1} : Finset _) ∧
    (0 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)).map (Equiv.swap 0 2).toEmbedding
  decide
