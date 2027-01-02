/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Algebra.BigOperators.Field

/-!
# Hedge with delayed feedback, by interleaved copies

In prediction with expert advice with a delay `D`, the losses of round `s` become available only
at the start of round `s + D + 1`. Running `D + 1` copies of Hedge, the copy `r` playing in the
rounds `t ≡ r` modulo `D + 1` and updated only with the losses of its own rounds, gives a
forecaster that uses only the available losses (`delayedHedge`). Its regret is at most
`(D + 1) log n / η + η T / 8` against every expert, and at most `√((D + 1) T log n / 2)` for the
tuned rate (`delayedHedge_regret_le`). For `D = 0` the forecaster is Hedge.

## Implementation notes

* The rounds of a copy are listed in increasing order, so the copy `r` plays Hedge on the list of
  its rounds' losses. Its total loss is main's `algLoss` of that list, and the loss of the
  forecaster is the sum of the `D + 1` copies' losses, by induction on the horizon with
  `algLoss_append`.
* Each copy has losses in `[0, 1]`, so main's Hoeffding bound `algLoss_le_hoeffding` applies to it.
  Summing over the copies gives `(D + 1) log n / η` and, since the copies' lengths add up to `T`,
  `η T / 8`. The tuned rate is `hoeffdingBound_tuned` with `(D + 1) log n` in place of `log n`.
* A round `s < t` with `s ≡ t` modulo `D + 1` satisfies `s + D + 1 ≤ t`, which gives the causality.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real

variable {n : ℕ}

-- The forecaster with delay `D`: in round `t` it plays the normalized Hedge weights, with rate
-- `η` and unit initial weights, of the losses of the rounds `s < t` with `s ≡ t` modulo `D + 1`,
-- taken in increasing order.
@[nolint docBlame]
noncomputable def delayedHedge (η : ℝ) (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (j : Fin n) : ℝ :=
  let w := weights η (((List.range t).filter fun s => s % (D + 1) = t % (D + 1)).map ℓ)
    (fun _ => 1)
  w j / total w

-- The losses of the rounds `s < T` with `s ≡ r` modulo `D + 1`, in increasing order.
private noncomputable def classList (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T r : ℕ) :
    List (Fin n → ℝ) :=
  ((List.range T).filter fun s => s % (D + 1) = r).map ℓ

private theorem classList_zero (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (r : ℕ) : classList D ℓ 0 r = [] := by
  simp [classList]

private theorem classList_succ (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T r : ℕ) :
    classList D ℓ (T + 1) r =
      classList D ℓ T r ++ if T % (D + 1) = r then [ℓ T] else [] := by
  unfold classList
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : T % (D + 1) = r <;> simp [h]

-- The forecaster's loss is the sum of the losses of the `D + 1` Hedge copies.
private theorem sum_roundLoss_eq (η : ℝ) (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ range T, ∑ j, delayedHedge η D ℓ t j * ℓ t j =
      ∑ r ∈ range (D + 1), algLoss η (classList D ℓ T r) (fun _ => 1) := by
  induction T with
  | zero => simp [classList_zero, algLoss]
  | succ T ih =>
    rw [sum_range_succ, ih]
    simp_rw [classList_succ, algLoss_append]
    rw [sum_add_distrib]
    congr 1
    have hmem : T % (D + 1) ∈ range (D + 1) := mem_range.2 (Nat.mod_lt _ (Nat.succ_pos D))
    rw [sum_eq_single_of_mem _ hmem fun r _ hr => by simp [Ne.symm hr, algLoss]]
    simp only [ite_true, algLoss, add_zero, roundLoss, delayedHedge, classList]
    rw [sum_div]
    exact sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _

-- The loss of an expert is the sum of its losses on the rounds of the `D + 1` copies.
private theorem sum_loss_eq (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T : ℕ) (i : Fin n) :
    ∑ t ∈ range T, ℓ t i = ∑ r ∈ range (D + 1), expertLoss i (classList D ℓ T r) := by
  induction T with
  | zero => simp [classList_zero, expertLoss]
  | succ T ih =>
    rw [sum_range_succ, ih]
    simp_rw [classList_succ, expertLoss, List.map_append, List.sum_append]
    rw [sum_add_distrib]
    congr 1
    have hmem : T % (D + 1) ∈ range (D + 1) := mem_range.2 (Nat.mod_lt _ (Nat.succ_pos D))
    rw [sum_eq_single_of_mem _ hmem fun r _ hr => by simp [Ne.symm hr]]
    simp

-- The copies' numbers of rounds add up to the horizon.
private theorem sum_length_eq (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ r ∈ range (D + 1), ((classList D ℓ T r).length : ℝ) = T := by
  induction T with
  | zero => simp [classList_zero]
  | succ T ih =>
    simp_rw [classList_succ, List.length_append, Nat.cast_add]
    rw [sum_add_distrib, ih]
    have hmem : T % (D + 1) ∈ range (D + 1) := mem_range.2 (Nat.mod_lt _ (Nat.succ_pos D))
    rw [sum_eq_single_of_mem _ hmem fun r _ hr => by simp [Ne.symm hr]]
    simp

-- A round `s < t` with `s ≡ t` modulo `D + 1` satisfies `s + D + 1 ≤ t`.
private theorem add_le_of_mem {D t s : ℕ}
    (hs : s ∈ (List.range t).filter fun s => s % (D + 1) = t % (D + 1)) : s + D + 1 ≤ t := by
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
  obtain ⟨hst, hmod⟩ := hs
  have hdvd : D + 1 ∣ t - s := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Hedge with delayed feedback, by interleaved copies.** Let $n \ge 1$ experts receive loss
vectors $\ell_t \in \mathbb{R}^n$ in rounds $t = 0, 1, 2, \dots$, and let $D \ge 0$ be a delay.
For a learning rate $\eta$, the delayed forecaster plays in round $t$ the weights
$$p_t(j) = \frac{e^{-\eta L_t(j)}}{\sum_k e^{-\eta L_t(k)}}, \qquad
  L_t(j) = \sum_{s < t,\ s \equiv t \ (\mathrm{mod}\ D + 1)} \ell_s(j).$$
Equivalently, it runs $D + 1$ copies of Hedge with unit initial weights, the copy $r$ playing
in the rounds $t \equiv r$ modulo $D + 1$ and updated with the losses of those rounds only. Fix a
horizon $T$ and assume $\ell_t(j) \in [0, 1]$ for all $t < T$ and all experts $j$. Then:

1. for every $\eta$ and $t$, $p_t$ is a probability distribution on the experts;
2. for every $\eta$ and $t$, $p_t$ depends only on the losses of the rounds $s$ with
   $s + D + 1 \le t$: replacing the losses of the other rounds does not change $p_t$;
3. for every $\eta > 0$ and every expert $i$,
   $$\sum_{t < T} \sum_j p_t(j)\, \ell_t(j) \le \sum_{t < T} \ell_t(i) + \frac{(D + 1) \ln n}{\eta}
     + \frac{\eta T}{8};$$
4. if $n \ge 2$, $T \ge 1$ and $\eta = \sqrt{8 (D + 1) \ln n / T}$, then for every expert $i$,
   $$\sum_{t < T} \sum_j p_t(j)\, \ell_t(j) - \sum_{t < T} \ell_t(i) \le
     \sqrt{(D + 1)\, T \ln n / 2}.$$

Source: derived here, except that for $D = 0$ item 3 is N. Cesa-Bianchi and G. Lugosi, Prediction,
Learning, and Games, Cambridge University Press, 2006, Section 2.2, Theorem 2.2 (not read;
unverified). Background: M. J. Weinberger and E. Ordentlich, *On Delayed Prediction of Individual
Sequences*, IEEE Transactions on Information Theory, 2002 (not read; unverified). -/
theorem delayedHedge_regret_le [NeZero n] (D : ℕ) (ℓ : ℕ → Fin n → ℝ) (T : ℕ)
    (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (0 : ℝ) 1) :
    (∀ η t, (∀ j, 0 ≤ delayedHedge η D ℓ t j) ∧ ∑ j, delayedHedge η D ℓ t j = 1) ∧
      (∀ η t (ℓ' : ℕ → Fin n → ℝ), (∀ s, s + D + 1 ≤ t → ℓ' s = ℓ s) →
        delayedHedge η D ℓ' t = delayedHedge η D ℓ t) ∧
      (∀ η > 0, ∀ i, ∑ t ∈ range T, ∑ j, delayedHedge η D ℓ t j * ℓ t j ≤
        ∑ t ∈ range T, ℓ t i + (D + 1) * log n / η + η * T / 8) ∧
      (1 < n → 0 < T → ∀ i,
        ∑ t ∈ range T, ∑ j, delayedHedge (√(8 * (D + 1) * log n / T)) D ℓ t j * ℓ t j -
          ∑ t ∈ range T, ℓ t i ≤ √((D + 1) * T * log n / 2)) := by
  -- the bound for every positive rate
  have hbound : ∀ η > 0, ∀ i, ∑ t ∈ range T, ∑ j, delayedHedge η D ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + (D + 1) * log n / η + η * T / 8 := by
    intro η hη i
    have hb : ∀ r, Bounded (classList D ℓ T r) := by
      intro r v hv j
      simp only [classList, List.mem_map, List.mem_filter, List.mem_range] at hv
      obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hv
      exact hℓ s hs j
    rw [sum_roundLoss_eq, sum_loss_eq D ℓ T i, ← sum_length_eq D ℓ T]
    calc ∑ r ∈ range (D + 1), algLoss η (classList D ℓ T r) (fun _ => 1)
        ≤ ∑ r ∈ range (D + 1), (expertLoss i (classList D ℓ T r) + log n / η +
            η * (classList D ℓ T r).length / 8) :=
          sum_le_sum fun r _ => algLoss_le_hoeffding hη _ (hb r) i
      _ = ∑ r ∈ range (D + 1), expertLoss i (classList D ℓ T r) + (D + 1) * log n / η +
            η * (∑ r ∈ range (D + 1), ((classList D ℓ T r).length : ℝ)) / 8 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum,
            sum_div]
          push_cast
          ring
  refine ⟨fun η t => ?_, fun η t ℓ' hℓ' => ?_, hbound, fun hn hT i => ?_⟩
  · -- the weights are positive, so the normalized weights form a distribution
    set w := weights η (((List.range t).filter fun s => s % (D + 1) = t % (D + 1)).map ℓ)
      (fun _ => 1) with hw
    have hpos : ∀ j, 0 < w j := fun j => by rw [hw, weights_apply]; positivity
    have htot : 0 < total w :=
      sum_pos (fun j _ => hpos j) ⟨0, mem_univ _⟩
    refine ⟨fun j => div_nonneg (hpos j).le htot.le, ?_⟩
    change ∑ j, w j / total w = 1
    rw [← sum_div]
    exact div_self htot.ne'
  · -- only the rounds `s` with `s + D + 1 ≤ t` enter the weights
    have hmap : (((List.range t).filter fun s => s % (D + 1) = t % (D + 1)).map ℓ') =
        (((List.range t).filter fun s => s % (D + 1) = t % (D + 1)).map ℓ) :=
      List.map_congr_left fun s hs => hℓ' s (add_le_of_mem hs)
    funext j
    unfold delayedHedge
    rw [hmap]
  · -- the tuned rate
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hL : 0 < (D + 1) * log n :=
      mul_pos (by positivity) (log_pos (by exact_mod_cast hn : (1 : ℝ) < n))
    have hη : 0 < √(8 * (D + 1) * log n / T) :=
      sqrt_pos.2 (div_pos (by rw [mul_assoc]; exact mul_pos (by norm_num) hL) hTpos)
    have h := hbound _ hη i
    have htuned := hoeffdingBound_tuned hTpos hL
    unfold hoeffdingBound at htuned
    rw [show 8 * ((D + 1 : ℝ) * log n) = 8 * (D + 1) * log n by ring,
      show (T : ℝ) * ((D + 1) * log n) = (D + 1) * T * log n by ring] at htuned
    linarith

end Cslib.MachineLearning.Hedge
