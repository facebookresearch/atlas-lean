/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hedge with an adaptive learning rate

AdaHedge runs Hedge with a learning rate set by its own past mixability gaps, the differences
between its loss and the mix loss in each round. It needs neither the horizon nor the range of the
losses.

* `regret_le_adaHedge`: its regret is at most twice its cumulative mixability gap, which is at most
  `√(log n ∑ₜ sₜ²) + 2 S` for the ranges `sₜ` of the losses and a bound `S` on them.
* `weights_affine_adaHedge`: its weights do not change when all losses are multiplied by a positive
  constant and shifted by a number in each round.

## References

* [S. de Rooij, T. van Erven, P. D. Grünwald and W. M. Koolen, *Follow the Leader If You Can,
  Hedge If You Must*, Journal of Machine Learning Research 15, 1281–1316, 2014][derooij2014follow]
  (read: Sections 2 and 4).
-/

@[expose] public section

namespace Cslib.MachineLearning.AdaptiveHedge

open Finset Real

variable {n : ℕ} [NeZero n]

/-! ### The algorithm -/

-- The cumulative loss of expert `k` before round `t`.
@[nolint docBlame]
noncomputable def cumLoss (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (k : Fin n) : ℝ :=
  ∑ s ∈ range t, ℓ s k

-- The smallest cumulative loss before round `t`.
@[nolint docBlame]
noncomputable def bestLoss (ℓ : ℕ → Fin n → ℝ) (t : ℕ) : ℝ :=
  univ.inf' univ_nonempty (cumLoss ℓ t)

-- The range of the losses of round `t`.
@[nolint docBlame]
noncomputable def lossRange (ℓ : ℕ → Fin n → ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty (ℓ t) - univ.inf' univ_nonempty (ℓ t)

-- The weights of round `t` for the cumulative gap `D`: uniform on the leaders if `D = 0`, and the
-- exponential weights with learning rate `log n / D` otherwise.
@[nolint docBlame]
noncomputable def weights (ℓ : ℕ → Fin n → ℝ) (D : ℝ) (t : ℕ) (k : Fin n) : ℝ :=
  if D = 0 then
    (if cumLoss ℓ t k = bestLoss ℓ t then 1 else 0) /
      (univ.filter fun j => cumLoss ℓ t j = bestLoss ℓ t).card
  else
    exp (-(log n / D) * cumLoss ℓ t k) / ∑ j, exp (-(log n / D) * cumLoss ℓ t j)

-- The loss of the weights of round `t`.
@[nolint docBlame]
noncomputable def hedgeLoss (ℓ : ℕ → Fin n → ℝ) (D : ℝ) (t : ℕ) : ℝ :=
  ∑ k, weights ℓ D t k * ℓ t k

-- The mix loss of round `t`.
@[nolint docBlame]
noncomputable def mixLoss (ℓ : ℕ → Fin n → ℝ) (D : ℝ) (t : ℕ) : ℝ :=
  if D = 0 then bestLoss ℓ (t + 1) - bestLoss ℓ t
  else -(D / log n) * log (∑ k, weights ℓ D t k * exp (-(log n / D) * ℓ t k))

-- The cumulative mixability gap before round `t`.
@[nolint docBlame]
noncomputable def cumGap (ℓ : ℕ → Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => cumGap ℓ t + (hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t)

/-! ### Weighted averages -/

-- A weighted average lies above the smallest value.
private theorem inf'_le_sum_mul {w x : Fin n → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    univ.inf' univ_nonempty x ≤ ∑ k, w k * x k :=
  calc univ.inf' univ_nonempty x = ∑ k, w k * univ.inf' univ_nonempty x := by
        rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ k)) (hw0 k)

-- A weighted average lies below the largest value.
private theorem sum_mul_le_sup' {w x : Fin n → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ k, w k * x k ≤ univ.sup' univ_nonempty x :=
  calc ∑ k, w k * x k ≤ ∑ k, w k * univ.sup' univ_nonempty x :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ k)) (hw0 k)
    _ = _ := by rw [← sum_mul, hw1, one_mul]

omit [NeZero n] in
-- One more round in the cumulative losses.
private theorem cumLoss_succ (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (k : Fin n) :
    cumLoss ℓ (t + 1) k = cumLoss ℓ t k + ℓ t k := by
  simp [cumLoss, sum_range_succ]

-- The best cumulative loss grows by at least the smallest loss of the round.
private theorem bestLoss_add_le (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    bestLoss ℓ t + univ.inf' univ_nonempty (ℓ t) ≤ bestLoss ℓ (t + 1) :=
  le_inf' _ _ fun k _ => by
    rw [cumLoss_succ]
    exact add_le_add (inf'_le _ (mem_univ k)) (inf'_le _ (mem_univ k))

/-! ### Follow the leader -/

-- The weights on the leaders are a probability vector that vanishes off the leaders.
private theorem weights_zero (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    (∀ k, 0 ≤ weights ℓ 0 t k) ∧ (∑ k, weights ℓ 0 t k = 1) ∧
      ∀ k, weights ℓ 0 t k ≠ 0 → cumLoss ℓ t k = bestLoss ℓ t := by
  classical
  obtain ⟨k₀, -, hk₀⟩ := exists_mem_eq_inf' univ_nonempty (cumLoss ℓ t)
  have hN : 0 < ((univ.filter fun j => cumLoss ℓ t j = bestLoss ℓ t).card : ℝ) := by
    exact_mod_cast card_pos.2 ⟨k₀, by simp [bestLoss, hk₀]⟩
  refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
  · simp only [weights, ↓reduceIte]
    positivity
  · simp only [weights, ↓reduceIte]
    rw [← sum_div, sum_boole, div_self hN.ne']
  · by_contra h
    simp [weights, h] at hk

-- Follow the leader: the mixability gap lies between `0` and the range of the losses.
private theorem gap_zero (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    0 ≤ hedgeLoss ℓ 0 t - mixLoss ℓ 0 t ∧ hedgeLoss ℓ 0 t - mixLoss ℓ 0 t ≤ lossRange ℓ t := by
  obtain ⟨hw0, hw1, hwl⟩ := weights_zero ℓ t
  have hmix : mixLoss ℓ 0 t = bestLoss ℓ (t + 1) - bestLoss ℓ t := by simp [mixLoss]
  refine ⟨?_, ?_⟩
  · -- Every leader loses at least the increase of the best cumulative loss.
    have h : ∑ k, weights ℓ 0 t k * mixLoss ℓ 0 t ≤ hedgeLoss ℓ 0 t := by
      refine sum_le_sum fun k _ => ?_
      by_cases hk : weights ℓ 0 t k = 0
      · rw [hk, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
        have h1 := inf'_le (cumLoss ℓ (t + 1)) (mem_univ k)
        rw [cumLoss_succ, hwl k hk] at h1
        rw [hmix]
        change bestLoss ℓ (t + 1) - bestLoss ℓ t ≤ ℓ t k
        have h2 : bestLoss ℓ (t + 1) ≤ bestLoss ℓ t + ℓ t k := h1
        linarith
    rw [← sum_mul, hw1, one_mul] at h
    linarith
  · have h1 := sum_mul_le_sup' (x := ℓ t) hw0 hw1
    have h2 := bestLoss_add_le ℓ t
    simp only [hedgeLoss, lossRange]
    rw [hmix]
    linarith

/-! ### Exponential weights -/

-- The exponential weights are positive and sum to `1`.
private theorem weights_pos (ℓ : ℕ → Fin n → ℝ) {D : ℝ} (hD : D ≠ 0) (t : ℕ) :
    (∀ k, 0 < weights ℓ D t k) ∧ ∑ k, weights ℓ D t k = 1 := by
  have hZ : 0 < ∑ j : Fin n, exp (-(log n / D) * cumLoss ℓ t j) :=
    sum_pos (fun j _ => exp_pos _) univ_nonempty
  refine ⟨fun k => ?_, ?_⟩
  · simp only [weights, hD, ↓reduceIte]
    positivity
  · simp only [weights, hD, ↓reduceIte]
    rw [← sum_div, div_self hZ.ne']

-- Exponential weights: the mixability gap lies between `0` and the range of the losses, and below
-- `η s² / 8` for the learning rate `η` and the range `s` (Hoeffding's lemma).
private theorem gap_pos (ℓ : ℕ → Fin n → ℝ) {D : ℝ} (hD : 0 < D) (hn : 0 < log n) (t : ℕ) :
    0 ≤ hedgeLoss ℓ D t - mixLoss ℓ D t ∧ hedgeLoss ℓ D t - mixLoss ℓ D t ≤ lossRange ℓ t ∧
      hedgeLoss ℓ D t - mixLoss ℓ D t ≤ log n / D * lossRange ℓ t ^ 2 / 8 := by
  obtain ⟨hw0, hw1⟩ := weights_pos ℓ hD.ne' t
  set η := log n / D with hη
  have hηpos : 0 < η := div_pos hn hD
  set w := weights ℓ D t
  set h := hedgeLoss ℓ D t
  set a := univ.inf' univ_nonempty (ℓ t)
  set s := lossRange ℓ t
  set Z := ∑ k, w k * exp (-η * ℓ t k) with hZ
  have hZpos : 0 < Z := sum_pos (fun k _ => mul_pos (hw0 k) (exp_pos _)) univ_nonempty
  have hmix : mixLoss ℓ D t = -η⁻¹ * log Z := by
    simp only [mixLoss, hD.ne', ↓reduceIte, hη, inv_div]
    rfl
  -- Jensen's inequality: `log Z ≥ -η h`.
  have hJ : -η * h ≤ log Z := by
    have h1 := (convexOn_exp).map_sum_le (t := univ) (w := w) (p := fun k => -η * ℓ t k)
      (fun k _ => (hw0 k).le) hw1 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h1
    have h2 : ∑ k, w k * (-η * ℓ t k) = -η * h := by
      simp only [h, hedgeLoss, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h2] at h1
    exact (le_log_iff_exp_le hZpos).2 h1
  -- The smallest loss: `log Z ≤ -η a`.
  have hA : log Z ≤ -η * a := by
    rw [log_le_iff_le_exp hZpos]
    calc Z ≤ ∑ k, w k * exp (-η * a) := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
            have := inf'_le (ℓ t) (mem_univ k)
            nlinarith)) (hw0 k).le
      _ = exp (-η * a) := by rw [← sum_mul, hw1, one_mul]
  -- Hoeffding's lemma, from the bound for one round of Hedge with losses in `[0, 1]`.
  have hH : log Z ≤ -η * h + η ^ 2 * s ^ 2 / 8 := by
    rw [log_le_iff_le_exp hZpos]
    have hs0 : 0 ≤ s := by
      simp only [s, lossRange]
      linarith [inf'_le_sum_mul (x := ℓ t) (fun k => (hw0 k).le) hw1,
        sum_mul_le_sup' (x := ℓ t) (fun k => (hw0 k).le) hw1]
    rcases hs0.eq_or_lt with hs | hs
    · -- All losses are equal.
      have hconst : ∀ k, ℓ t k = a := fun k => le_antisymm (by
        have h1 := le_sup' (ℓ t) (mem_univ k)
        have h2 : univ.sup' univ_nonempty (ℓ t) - a = 0 := hs.symm
        linarith) (inf'_le _ (mem_univ k))
      have hh : h = a := by
        simp only [h, hedgeLoss, hconst, ← sum_mul]
        rw [show (∑ i, weights ℓ D t i) = 1 from hw1, one_mul]
      calc Z = exp (-η * a) := by simp only [Z, hconst, ← sum_mul, hw1, one_mul]
        _ ≤ _ := by rw [hh, ← hs]; simp
    · set ℓ' : Fin n → ℝ := fun k => (ℓ t k - a) / s
      have h01 : ∀ k, 0 ≤ ℓ' k ∧ ℓ' k ≤ 1 := fun k => by
        have h1 := inf'_le (ℓ t) (mem_univ k)
        have h2 := le_sup' (ℓ t) (mem_univ k)
        refine ⟨div_nonneg (by linarith) hs.le, (div_le_one hs).2 ?_⟩
        simp only [s, lossRange] at hs ⊢
        linarith
      have hmain := Cslib.MachineLearning.Hedge.total_update_le_hoeffding (η := η * s) (w := w)
        (ℓ := ℓ') hw0 (Nat.pos_of_ne_zero (NeZero.ne n)) (by positivity) (fun k => (h01 k).1)
        (fun k => (h01 k).2)
      have htot : Cslib.MachineLearning.Hedge.total w = 1 := hw1
      have hround : Cslib.MachineLearning.Hedge.roundLoss w ℓ' = (h - a) / s := by
        rw [Cslib.MachineLearning.Hedge.roundLoss, htot, div_one]
        calc ∑ k, w k * ℓ' k = (∑ k, (w k * ℓ t k - w k * a)) / s := by
              rw [sum_div]
              exact sum_congr rfl fun k _ => by simp only [ℓ']; ring
          _ = (h - a) / s := by
              rw [sum_sub_distrib, ← sum_mul, hw1, one_mul]
              rfl
      have hupd :
          Cslib.MachineLearning.Hedge.total (Cslib.MachineLearning.Hedge.update (η * s) w ℓ') =
            exp (η * a) * Z := by
        simp only [Cslib.MachineLearning.Hedge.total, Cslib.MachineLearning.Hedge.update, Z,
          mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have : -(η * s) * ℓ' k = η * a + -η * ℓ t k := by
          simp only [ℓ']
          field_simp
          ring
        rw [this, exp_add]
        ring
      rw [hupd, htot, one_mul, hround] at hmain
      have h3 : -(η * s) * ((h - a) / s) + (η * s) ^ 2 / 8 = η * a + (-η * h + η ^ 2 * s ^ 2 / 8) :=
        by field_simp; ring
      rw [h3, exp_add] at hmain
      exact le_of_mul_le_mul_left hmain (exp_pos _)
  have hgap : h - mixLoss ℓ D t = h + η⁻¹ * log Z := by rw [hmix]; ring
  have hηinv : 0 < η⁻¹ := inv_pos.2 hηpos
  refine ⟨?_, ?_, ?_⟩
  · rw [hgap]
    have : η⁻¹ * (-η * h) ≤ η⁻¹ * log Z := mul_le_mul_of_nonneg_left hJ hηinv.le
    rw [show η⁻¹ * (-η * h) = -h by field_simp] at this
    linarith
  · rw [hgap]
    have : η⁻¹ * log Z ≤ η⁻¹ * (-η * a) := mul_le_mul_of_nonneg_left hA hηinv.le
    rw [show η⁻¹ * (-η * a) = -a by field_simp] at this
    have h1 := sum_mul_le_sup' (x := ℓ t) (fun k => (hw0 k).le) hw1
    simp only [s, lossRange]
    change h + η⁻¹ * log Z ≤ _
    have : h ≤ univ.sup' univ_nonempty (ℓ t) := h1
    linarith
  · rw [hgap]
    have : η⁻¹ * log Z ≤ η⁻¹ * (-η * h + η ^ 2 * s ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left hH hηinv.le
    rw [show η⁻¹ * (-η * h + η ^ 2 * s ^ 2 / 8) = -h + η * s ^ 2 / 8 by field_simp] at this
    linarith

/-! ### The potential -/

-- The potential: the best cumulative loss for the gap `0`, and the mix loss of the whole past for
-- the learning rate `log n / D` otherwise.
private noncomputable def potential (ℓ : ℕ → Fin n → ℝ) (D : ℝ) (t : ℕ) : ℝ :=
  if D = 0 then bestLoss ℓ t
  else -(D / log n) * log ((∑ k, exp (-(log n / D) * cumLoss ℓ t k)) / n)

-- The mix loss of a round is the increase of the potential.
private theorem mixLoss_eq (ℓ : ℕ → Fin n → ℝ) (D : ℝ) (t : ℕ) :
    mixLoss ℓ D t = potential ℓ D (t + 1) - potential ℓ D t := by
  by_cases hD : D = 0
  · simp [mixLoss, potential, hD]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hA : 0 < ∑ k, exp (-(log n / D) * cumLoss ℓ t k) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have hA' : 0 < ∑ k, exp (-(log n / D) * cumLoss ℓ (t + 1) k) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have hZ : ∑ k, weights ℓ D t k * exp (-(log n / D) * ℓ t k) =
        (∑ k, exp (-(log n / D) * cumLoss ℓ (t + 1) k)) /
          ∑ k, exp (-(log n / D) * cumLoss ℓ t k) := by
      simp only [weights, hD, ↓reduceIte, div_mul_eq_mul_div, ← sum_div]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [cumLoss_succ, mul_add, exp_add]
    simp only [mixLoss, potential, hD, ↓reduceIte]
    rw [hZ, log_div hA'.ne' hA.ne', log_div hA'.ne' hn0.ne', log_div hA.ne' hn0.ne']
    ring

-- The potential vanishes before the first round.
private theorem potential_zero (ℓ : ℕ → Fin n → ℝ) (D : ℝ) : potential ℓ D 0 = 0 := by
  have hc : cumLoss ℓ 0 = fun _ => 0 := funext fun k => by simp [cumLoss]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases hD : D = 0
  · simp [potential, hD, bestLoss, hc]
  · simp [potential, hD, hc, hn0]

-- For a positive gap, the potential lies between the best cumulative loss and that loss plus the
-- gap.
private theorem potential_mem (ℓ : ℕ → Fin n → ℝ) {D : ℝ} (hD : 0 < D) (hn : 0 < log n)
    (t : ℕ) : bestLoss ℓ t ≤ potential ℓ D t ∧ potential ℓ D t ≤ bestLoss ℓ t + D := by
  set η := log n / D with hη
  have hηpos : 0 < η := div_pos hn hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨k₀, -, hk₀⟩ := exists_mem_eq_inf' univ_nonempty (cumLoss ℓ t)
  set A := ∑ k, exp (-η * cumLoss ℓ t k)
  have hA : 0 < A := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hpot : potential ℓ D t = -η⁻¹ * log (A / n) := by
    simp only [potential, hD.ne', ↓reduceIte, hη, inv_div]
    rfl
  have hηinv : 0 < η⁻¹ := inv_pos.2 hηpos
  have hlow : exp (-η * bestLoss ℓ t) ≤ A := by
    rw [bestLoss, hk₀]
    exact single_le_sum (f := fun k => exp (-η * cumLoss ℓ t k)) (fun _ _ => (exp_pos _).le)
      (mem_univ k₀)
  have hup : A ≤ n * exp (-η * bestLoss ℓ t) := by
    calc A ≤ ∑ _k : Fin n, exp (-η * bestLoss ℓ t) := sum_le_sum fun k _ => exp_le_exp.2 (by
          have := inf'_le (cumLoss ℓ t) (mem_univ k)
          change -η * cumLoss ℓ t k ≤ -η * univ.inf' univ_nonempty (cumLoss ℓ t)
          nlinarith)
      _ = n * exp (-η * bestLoss ℓ t) := by simp
  refine ⟨?_, ?_⟩
  · have h1 : log (A / n) ≤ -η * bestLoss ℓ t := by
      rw [log_le_iff_le_exp (div_pos hA hn0), div_le_iff₀ hn0]
      linarith
    rw [hpot]
    have := mul_le_mul_of_nonneg_left h1 hηinv.le
    rw [show η⁻¹ * (-η * bestLoss ℓ t) = -bestLoss ℓ t by field_simp] at this
    linarith
  · have h1 : -η * bestLoss ℓ t - log n ≤ log (A / n) := by
      rw [log_div hA.ne' hn0.ne']
      have := log_le_log (exp_pos _) hlow
      rw [log_exp] at this
      linarith
    rw [hpot]
    have := mul_le_mul_of_nonneg_left h1 hηinv.le
    rw [show η⁻¹ * (-η * bestLoss ℓ t - log n) = -bestLoss ℓ t - D by
      rw [hη]; field_simp] at this
    linarith

-- The potential grows with the gap: the mix loss is nonincreasing in the learning rate.
private theorem potential_mono (ℓ : ℕ → Fin n → ℝ) {D D' : ℝ} (hD : 0 ≤ D) (hDD : D ≤ D')
    (hn : D' ≠ 0 → 0 < log n) (t : ℕ) : potential ℓ D t ≤ potential ℓ D' t := by
  rcases hD.eq_or_lt with rfl | hDpos
  · by_cases hD' : D' = 0
    · rw [hD']
    · have h := (potential_mem ℓ (lt_of_le_of_ne hDD (Ne.symm hD')) (hn hD') t).1
      simpa [potential] using h
  · have hD'pos : 0 < D' := hDpos.trans_le hDD
    have hlog := hn hD'pos.ne'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    set η := log n / D with hη
    set η' := log n / D' with hη'
    set p := D' / D with hp
    have hp1 : 1 ≤ p := (one_le_div hDpos).2 hDD
    have hηp : η' * p = η := by rw [hη, hη', hp]; field_simp
    set x : Fin n → ℝ := fun k => exp (-η' * cumLoss ℓ t k)
    have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (s := univ) (fun _ => (1 / n : ℝ)) x
      (fun _ _ => by positivity) (by simp [hn0.ne']) (fun k _ => (exp_pos _).le) hp1
    have hxp : ∀ k, x k ^ p = exp (-η * cumLoss ℓ t k) := fun k => by
      simp only [x]
      rw [← exp_mul, ← hηp]
      ring_nf
    simp only [hxp, ← mul_sum] at hpm
    set A := ∑ k, exp (-η * cumLoss ℓ t k)
    set A' := ∑ k, x k
    have hA' : 0 < A' := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have hA : 0 < A := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have hlogle : p * log (A' / n) ≤ log (A / n) := by
      rw [← log_rpow (div_pos hA' hn0)]
      refine log_le_log (rpow_pos_of_pos (div_pos hA' hn0) _) ?_
      rw [div_eq_inv_mul, div_eq_inv_mul, ← one_div]
      exact hpm
    have h1 : potential ℓ D t = -(D / log n) * log (A / n) := by
      simp only [potential, hDpos.ne', ↓reduceIte]
      rfl
    have h2 : potential ℓ D' t = -(D' / log n) * log (A' / n) := by
      simp only [potential, hD'pos.ne', ↓reduceIte]
      rfl
    rw [h1, h2]
    have h3 : D' / log n = D / log n * p := by rw [hp]; field_simp
    rw [h3]
    have := mul_le_mul_of_nonneg_left hlogle (div_pos hDpos hlog).le
    nlinarith

/-! ### The cumulative gap -/

-- With one expert, the cumulative gap stays `0`.
private theorem cumGap_eq_zero (ℓ : ℕ → Fin n → ℝ) (hn : n = 1) : ∀ t, cumGap ℓ t = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hr : lossRange ℓ t = 0 := by
      obtain ⟨k₁, -, h₁⟩ := exists_mem_eq_sup' univ_nonempty (ℓ t)
      obtain ⟨k₂, -, h₂⟩ := exists_mem_eq_inf' univ_nonempty (ℓ t)
      have : k₁ = k₂ := by subst hn; exact Subsingleton.elim _ _
      simp [lossRange, h₁, h₂, this]
    have h := gap_zero ℓ t
    rw [hr] at h
    simp only [cumGap, ih]
    linarith [h.1, h.2]

-- A positive cumulative gap needs at least two experts.
private theorem log_pos_of_cumGap_ne_zero (ℓ : ℕ → Fin n → ℝ) {t : ℕ} (h : cumGap ℓ t ≠ 0) :
    0 < log n := by
  have hn : n ≠ 1 := fun hn => h (cumGap_eq_zero ℓ hn t)
  have h2 : 2 ≤ n := by have := NeZero.ne n; omega
  exact log_pos (by exact_mod_cast h2)

-- The gaps of AdaHedge: the cumulative gap is nonnegative, and the gap of each round lies between
-- `0` and the range of the losses and below `η s² / 8` for a positive cumulative gap.
private theorem gap_adaHedge (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    0 ≤ cumGap ℓ t ∧
      0 ≤ hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ∧
      hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ≤ lossRange ℓ t ∧
      (cumGap ℓ t ≠ 0 → hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ≤
        log n / cumGap ℓ t * lossRange ℓ t ^ 2 / 8) := by
  have hstep : ∀ t, 0 ≤ cumGap ℓ t →
      0 ≤ hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ∧
      hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ≤ lossRange ℓ t ∧
      (cumGap ℓ t ≠ 0 → hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t ≤
        log n / cumGap ℓ t * lossRange ℓ t ^ 2 / 8) := fun t h0 => by
    by_cases hD : cumGap ℓ t = 0
    · rw [hD]
      exact ⟨(gap_zero ℓ t).1, (gap_zero ℓ t).2, fun h => absurd rfl h⟩
    · exact (fun h => ⟨h.1, h.2.1, fun _ => h.2.2⟩)
        (gap_pos ℓ (lt_of_le_of_ne h0 (Ne.symm hD)) (log_pos_of_cumGap_ne_zero ℓ hD) t)
  have hnn : ∀ t, 0 ≤ cumGap ℓ t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      change 0 ≤ cumGap ℓ t + (hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t)
      linarith [(hstep t ih).1]
  exact ⟨hnn t, hstep t (hnn t)⟩

/-! ### The regret bound -/

/-- **The regret of AdaHedge is at most twice its cumulative mixability gap.** Let $n \ge 1$ experts
suffer real losses $\ell_t(k)$ in rounds $t = 0, 1, \dots$, with cumulative losses $L_t(k) =
\sum_{u < t} \ell_u(k)$ before round $t$, smallest cumulative loss $L^*_t = \min_k L_t(k)$ and
ranges $s_t = \max_k \ell_t(k) - \min_k \ell_t(k)$. AdaHedge keeps the cumulative mixability gap
$\Delta_t$, with $\Delta_0 = 0$, and in round $t$:
* if $\Delta_t = 0$, it plays the uniform weights $w_t$ on the experts $k$ with
  $L_t(k) = L^*_t$, and its mix loss is $m_t = L^*_{t+1} - L^*_t$;
* if $\Delta_t > 0$, it sets $\eta_t = \log n / \Delta_t$, plays
  $w_t(k) = e^{-\eta_t L_t(k)} / \sum_j e^{-\eta_t L_t(j)}$, and its mix loss is
  $m_t = -\frac{1}{\eta_t} \log \sum_k w_t(k) e^{-\eta_t \ell_t(k)}$.

Its loss is $h_t = \sum_k w_t(k) \ell_t(k)$, its mixability gap is $\delta_t = h_t - m_t$, and
$\Delta_{t+1} = \Delta_t + \delta_t$. Then for every number $T$ of rounds, the regret
$R_T = \sum_{t < T} h_t - L^*_T$ satisfies:
1. $R_T \le 2 \Delta_T$;
2. $2 \Delta_T \le \sqrt{\log n \sum_{t < T} s_t^2} + 2 S$ for every $S \ge 0$ with $s_t \le S$
   for all $t < T$, for instance the largest range;
3. if all losses of the first $T$ rounds lie in $[0, 1]$, then $R_T \le \sqrt{T \log n} + 2$.

Source: [S. de Rooij, T. van Erven, P. D. Grünwald and W. M. Koolen, *Follow the Leader If You Can,
Hedge If You Must*, Journal of Machine Learning Research 15, 1281–1316, 2014][derooij2014follow]
(read: Sections 2 and 4), which defines AdaHedge in Section 2.2, equation (8), with rounds numbered
from $1$. Item 1 is its Lemma 3 (p. 1289), through its Lemma 2 on decreasing learning rates and its
Lemma 1 on the mix loss. Its Corollary 9 (p. 1294) gives $R_T \le \sqrt{\log n \sum_{t \le T} s_t^2}
+ S(\frac43 \log n + 2)$ through Bernstein's bound on the mixability gap. Derived here: item 2, by
the argument of the proofs of its Lemma 5 (equation (11), p. 1290) and of its Theorem 6 (p. 1291),
with Hoeffding's bound $\delta_t \le \eta_t s_t^2 / 8$ (its equation (6)) in place of its bound
(12), derived from Bernstein's bound (10), which gives the smaller second-order term $2 S$; and item
3. -/
theorem regret_le_adaHedge (ℓ : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ range T, hedgeLoss ℓ (cumGap ℓ t) t - bestLoss ℓ T ≤ 2 * cumGap ℓ T ∧
    (∀ S, 0 ≤ S → (∀ t < T, lossRange ℓ t ≤ S) →
      2 * cumGap ℓ T ≤ √(log n * ∑ t ∈ range T, lossRange ℓ t ^ 2) + 2 * S) ∧
    ((∀ t < T, ∀ k, 0 ≤ ℓ t k ∧ ℓ t k ≤ 1) →
      ∑ t ∈ range T, hedgeLoss ℓ (cumGap ℓ t) t - bestLoss ℓ T ≤ √(T * log n) + 2) := by
  set g : ℕ → ℝ := fun t => hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t with hg
  have hcum : ∀ t, cumGap ℓ (t + 1) = cumGap ℓ t + g t := fun t => rfl
  have hlog0 : 0 ≤ log n := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
  -- The regret is at most twice the cumulative gap.
  have hR : ∀ T, ∑ t ∈ range T, hedgeLoss ℓ (cumGap ℓ t) t - bestLoss ℓ T ≤
      2 * cumGap ℓ T := by
    intro T
    have hsumgap : ∀ T, ∑ t ∈ range T, g t = cumGap ℓ T := by
      intro T
      induction T with
      | zero => simp [cumGap]
      | succ T ih => rw [sum_range_succ, ih, hcum]
    have hmix : ∀ T, ∑ t ∈ range T, mixLoss ℓ (cumGap ℓ t) t ≤ potential ℓ (cumGap ℓ T) T := by
      intro T
      induction T with
      | zero => simp [potential_zero]
      | succ T ih =>
        rw [sum_range_succ, mixLoss_eq]
        have hmono := potential_mono ℓ (gap_adaHedge ℓ T).1
          (by rw [hcum]; linarith [(gap_adaHedge ℓ T).2.1])
          (fun h => log_pos_of_cumGap_ne_zero ℓ h) (T + 1)
        linarith
    have hpot : potential ℓ (cumGap ℓ T) T ≤ bestLoss ℓ T + cumGap ℓ T := by
      by_cases hD : cumGap ℓ T = 0
      · simp [potential, hD]
      · exact (potential_mem ℓ (lt_of_le_of_ne (gap_adaHedge ℓ T).1 (Ne.symm hD))
          (log_pos_of_cumGap_ne_zero ℓ hD) T).2
    have hsplit : ∑ t ∈ range T, hedgeLoss ℓ (cumGap ℓ t) t =
        ∑ t ∈ range T, mixLoss ℓ (cumGap ℓ t) t + ∑ t ∈ range T, g t := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by simp only [hg]; ring
    rw [hsplit, hsumgap]
    linarith [hmix T]
  -- The square of the cumulative gap.
  have hsq : ∀ S, 0 ≤ S → (∀ t < T, lossRange ℓ t ≤ S) → ∀ T', T' ≤ T →
      cumGap ℓ T' ^ 2 ≤ log n / 4 * ∑ t ∈ range T', lossRange ℓ t ^ 2 + S * cumGap ℓ T' := by
    intro S hS0 hS T' hT'
    induction T' with
    | zero => simp [cumGap]
    | succ T' ih =>
      have ih := ih (by omega)
      obtain ⟨hD0, hg0, hgs, hgη⟩ := gap_adaHedge ℓ T'
      have hsS := hS T' (by omega)
      have h1 : 2 * cumGap ℓ T' * g T' ≤ log n / 4 * lossRange ℓ T' ^ 2 := by
        by_cases hD : cumGap ℓ T' = 0
        · rw [hD]
          have : 0 ≤ log n / 4 * lossRange ℓ T' ^ 2 := by positivity
          linarith
        · have hDpos : 0 < cumGap ℓ T' := lt_of_le_of_ne hD0 (Ne.symm hD)
          have := mul_le_mul_of_nonneg_left (hgη hD) hDpos.le
          rw [show cumGap ℓ T' * (log n / cumGap ℓ T' * lossRange ℓ T' ^ 2 / 8) =
            log n * lossRange ℓ T' ^ 2 / 8 by field_simp] at this
          change 2 * cumGap ℓ T' * g T' ≤ _
          linarith
      have h2 : g T' ^ 2 ≤ S * g T' := by nlinarith
      rw [hcum, sum_range_succ]
      nlinarith
  have h2 : ∀ S, 0 ≤ S → (∀ t < T, lossRange ℓ t ≤ S) →
      2 * cumGap ℓ T ≤ √(log n * ∑ t ∈ range T, lossRange ℓ t ^ 2) + 2 * S := by
    intro S hS0 hS
    have hq := hsq S hS0 hS T le_rfl
    set x := cumGap ℓ T
    set a := log n * ∑ t ∈ range T, lossRange ℓ t ^ 2
    have hx0 : 0 ≤ x := (gap_adaHedge ℓ T).1
    by_cases hxS : x ≤ S
    · have := sqrt_nonneg a
      linarith
    · have hle : (2 * x - 2 * S) ^ 2 ≤ a := by nlinarith
      have := (le_sqrt (by linarith) (mul_nonneg hlog0 (sum_nonneg fun _ _ => sq_nonneg _))).2 hle
      linarith
  refine ⟨hR T, h2, fun h01 => ?_⟩
  have hr : ∀ t < T, 0 ≤ lossRange ℓ t ∧ lossRange ℓ t ≤ 1 := fun t ht => by
    obtain ⟨k₁, -, h₁⟩ := exists_mem_eq_sup' univ_nonempty (ℓ t)
    obtain ⟨k₂, -, h₂⟩ := exists_mem_eq_inf' univ_nonempty (ℓ t)
    have h3 := inf'_le (ℓ t) (mem_univ k₁)
    simp only [lossRange, h₁, h₂] at h3 ⊢
    constructor <;> linarith [h01 t ht k₁, h01 t ht k₂]
  have hsum : log n * ∑ t ∈ range T, lossRange ℓ t ^ 2 ≤ T * log n := by
    have : ∑ t ∈ range T, lossRange ℓ t ^ 2 ≤ T := by
      calc ∑ t ∈ range T, lossRange ℓ t ^ 2 ≤ ∑ _t ∈ range T, (1 : ℝ) :=
            sum_le_sum fun t ht => by
              have := hr t (mem_range.1 ht)
              nlinarith
        _ = T := by simp
    nlinarith
  have h3 := h2 1 zero_le_one fun t ht => (hr t ht).2
  have h4 := sqrt_le_sqrt hsum
  linarith [hR T]

/-! ### Invariance under affine changes of the losses -/

section Affine

variable (ℓ : ℕ → Fin n → ℝ) {c : ℝ} (hc : 0 < c) (b : ℕ → ℝ)

include hc

-- The cumulative losses after an affine change.
omit [NeZero n] hc in
private theorem cumLoss_affine (t : ℕ) (k : Fin n) :
    cumLoss (fun s k => c * ℓ s k + b s) t k = c * cumLoss ℓ t k + ∑ s ∈ range t, b s := by
  simp [cumLoss, sum_add_distrib, mul_sum]

-- The best cumulative loss after an affine change.
private theorem bestLoss_affine (t : ℕ) :
    bestLoss (fun s k => c * ℓ s k + b s) t = c * bestLoss ℓ t + ∑ s ∈ range t, b s := by
  obtain ⟨k₀, -, hk₀⟩ := exists_mem_eq_inf' univ_nonempty (cumLoss ℓ t)
  apply le_antisymm
  · calc bestLoss (fun s k => c * ℓ s k + b s) t
        ≤ cumLoss (fun s k => c * ℓ s k + b s) t k₀ := inf'_le _ (mem_univ k₀)
      _ = _ := by rw [cumLoss_affine, bestLoss, hk₀]
  · refine le_inf' _ _ fun k _ => ?_
    rw [cumLoss_affine]
    have := mul_le_mul_of_nonneg_left (inf'_le (cumLoss ℓ t) (mem_univ k)) hc.le
    change c * univ.inf' univ_nonempty (cumLoss ℓ t) + _ ≤ _
    linarith

-- The weights do not change.
private theorem weights_affine (D : ℝ) (t : ℕ) :
    weights (fun s k => c * ℓ s k + b s) (c * D) t = weights ℓ D t := by
  funext k
  by_cases hD : D = 0
  · have hlead : ∀ j, cumLoss (fun s k => c * ℓ s k + b s) t j =
        bestLoss (fun s k => c * ℓ s k + b s) t ↔ cumLoss ℓ t j = bestLoss ℓ t := fun j => by
      rw [cumLoss_affine, bestLoss_affine ℓ hc]
      constructor
      · intro h
        have : c * cumLoss ℓ t j = c * bestLoss ℓ t := by linarith
        exact mul_left_cancel₀ hc.ne' this
      · intro h
        rw [h]
    simp only [weights, hD, mul_zero, ↓reduceIte, hlead]
  · have hcD : c * D ≠ 0 := mul_ne_zero hc.ne' hD
    simp only [weights, hD, hcD, ↓reduceIte]
    have he : ∀ j, exp (-(log n / (c * D)) * cumLoss (fun s k => c * ℓ s k + b s) t j) =
        exp (-(log n / D) * cumLoss ℓ t j) * exp (-(log n / (c * D)) * ∑ s ∈ range t, b s) :=
      fun j => by
        rw [cumLoss_affine, ← exp_add]
        congr 1
        field_simp
        ring
    simp only [he, ← sum_mul]
    rw [mul_div_mul_right _ _ (exp_pos _).ne']

-- The loss of the weights changes like the losses.
private theorem hedgeLoss_affine (D : ℝ) (t : ℕ) (hD : D = 0 ∨ 0 < D) :
    hedgeLoss (fun s k => c * ℓ s k + b s) (c * D) t = c * hedgeLoss ℓ D t + b t := by
  have hw1 : ∑ k, weights ℓ D t k = 1 := by
    rcases hD with rfl | hD
    · exact (weights_zero ℓ t).2.1
    · exact (weights_pos ℓ hD.ne' t).2
  simp only [hedgeLoss, weights_affine ℓ hc, mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul,
    mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by ring

-- The mix loss changes like the losses.
private theorem mixLoss_affine (D : ℝ) (t : ℕ) (hD : D = 0 ∨ 0 < log n) :
    mixLoss (fun s k => c * ℓ s k + b s) (c * D) t = c * mixLoss ℓ D t + b t := by
  by_cases hD0 : D = 0
  · simp only [mixLoss, hD0, mul_zero, ↓reduceIte, bestLoss_affine ℓ hc, sum_range_succ]
    ring
  · have hn := hD.resolve_left hD0
    have hcD : c * D ≠ 0 := mul_ne_zero hc.ne' hD0
    simp only [mixLoss, hD0, hcD, ↓reduceIte, weights_affine ℓ hc]
    have he : ∀ k, exp (-(log n / (c * D)) * (c * ℓ t k + b t)) =
        exp (-(log n / D) * ℓ t k) * exp (-(log n / (c * D)) * b t) := fun k => by
      rw [← exp_add]
      congr 1
      field_simp
      ring
    have hZ : 0 < ∑ k, weights ℓ D t k * exp (-(log n / D) * ℓ t k) := by
      obtain ⟨hw0, -⟩ := weights_pos ℓ hD0 t
      exact sum_pos (fun k _ => mul_pos (hw0 k) (exp_pos _)) univ_nonempty
    simp only [he, ← mul_assoc, ← sum_mul]
    rw [log_mul hZ.ne' (exp_pos _).ne', log_exp]
    field_simp
    ring

omit hc in
/-- **The weights of AdaHedge are invariant under positive scaling and translation of the
losses.** Let $n \ge 1$ experts suffer real losses $\ell_t(k)$ in rounds $t = 0, 1, \dots$, and
run AdaHedge: with cumulative losses $L_t(k) = \sum_{u < t} \ell_u(k)$, $L^*_t = \min_k L_t(k)$
and the cumulative mixability gap $\Delta_t$, $\Delta_0 = 0$, round $t$ plays the uniform weights
on the experts with $L_t(k) = L^*_t$ if $\Delta_t = 0$, with mix loss $m_t = L^*_{t+1} - L^*_t$,
and otherwise $w_t(k) = e^{-\eta_t L_t(k)} / \sum_j e^{-\eta_t L_t(j)}$ for
$\eta_t = \log n / \Delta_t$, with mix loss
$m_t = -\frac{1}{\eta_t} \log \sum_k w_t(k) e^{-\eta_t \ell_t(k)}$; then
$\Delta_{t+1} = \Delta_t + \sum_k w_t(k) \ell_t(k) - m_t$. Let $c > 0$, let $b_t$ be real
numbers, and run AdaHedge on the losses $\ell'_t(k) = c\, \ell_t(k) + b_t$. Then in every round
$t$ it plays the same weights on both sequences of losses, and its cumulative mixability gap on
$\ell'$ is $c\, \Delta_t$.

Source: Theorem 17 (Section 4) of [S. de Rooij, T. van Erven, P. D. Grünwald and W. M. Koolen,
*Follow the Leader If You Can, Hedge If You Must*, Journal of Machine Learning Research 15,
1281–1316, 2014][derooij2014follow] (read: Sections 2 and 4), with the same induction on the
rounds. -/
theorem weights_affine_adaHedge (hc : 0 < c) (t : ℕ) :
    weights (fun s k => c * ℓ s k + b s) (cumGap (fun s k => c * ℓ s k + b s) t) t =
      weights ℓ (cumGap ℓ t) t ∧
    cumGap (fun s k => c * ℓ s k + b s) t = c * cumGap ℓ t := by
  have hgap : ∀ t, cumGap (fun s k => c * ℓ s k + b s) t = c * cumGap ℓ t := by
    intro t
    induction t with
    | zero => simp [cumGap]
    | succ t ih =>
      have hD0 := (gap_adaHedge ℓ t).1
      have hD : cumGap ℓ t = 0 ∨ 0 < cumGap ℓ t := hD0.eq_or_lt.imp Eq.symm id
      have hn : cumGap ℓ t = 0 ∨ 0 < log n := by
        by_cases h : cumGap ℓ t = 0
        · exact Or.inl h
        · exact Or.inr (log_pos_of_cumGap_ne_zero ℓ h)
      change cumGap (fun s k => c * ℓ s k + b s) t +
          (hedgeLoss (fun s k => c * ℓ s k + b s) (cumGap (fun s k => c * ℓ s k + b s) t) t -
            mixLoss (fun s k => c * ℓ s k + b s) (cumGap (fun s k => c * ℓ s k + b s) t) t) =
        c * (cumGap ℓ t + (hedgeLoss ℓ (cumGap ℓ t) t - mixLoss ℓ (cumGap ℓ t) t))
      rw [ih, hedgeLoss_affine ℓ hc b _ t hD, mixLoss_affine ℓ hc b _ t hn]
      ring
  exact ⟨by rw [hgap]; exact weights_affine ℓ hc b _ t, hgap t⟩

end Affine

end Cslib.MachineLearning.AdaptiveHedge
