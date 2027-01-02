/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeHoeffding

/-!
# Hedge: quantile regret

For losses in `[0, 1]`, Hedge (`CSLibExt.MachineLearning.Hedge`) started from unit weights with
learning rate `η > 0` pays, over `T` rounds, at most the average total loss of the experts of any
nonempty set `S` plus `log (n / |S|) / η + η T / 8` (`algLoss_le_avg_hoeffding`). For a single
expert this is the Hoeffding bound `algLoss_le_hoeffding`; a set of `|S|` experts replaces `log n`
by `log (n / |S|)`.

`algLoss_le_of_le_card_filter` is the quantile form: if at least `k ≥ 1` experts have total loss
at most `c`, the algorithm pays at most `c + log (n / k) / η + η T / 8`. With `k` an `ε` fraction
of the experts, the regret against the best `ε` fraction is at most `log (1 / ε) / η + η T / 8`.

## Implementation notes

The proof is that of `algLoss_le_hoeffding` with a different lower bound on the final total
weight: the experts of `S` carry at least `|S| exp (-η m)`, where `m` is their average loss, by
`e ^ y ≥ 1 + y` applied around `-η m` (a form of the convexity of `exp`).

## References

* K. Chaudhuri, Y. Freund and D. Hsu, *A Parameter-Free Hedging Algorithm*, Advances in Neural
  Information Processing Systems 22, 2009 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real

variable {n : ℕ}

/-- **Quantile regret of Hedge.** Let $\eta > 0$, and let $\ell_1, \dots, \ell_T$ be loss vectors
in $[0, 1]^n$ for $n$ experts. Run Hedge with learning rate $\eta$ from unit weights, that is
$w_1(j) = 1$ and $w_{t+1}(j) = w_t(j) e^{-\eta \ell_t(j)}$, let $L$ be its total loss, the sum
over the rounds of the weighted average $\sum_j w_t(j) \ell_t(j) / \sum_j w_t(j)$ of that round's
losses, and let $L_i = \sum_{t=1}^T \ell_t(i)$ be the total loss of expert $i$. Then for every
nonempty set $S$ of experts,
$$L \le \frac{1}{\lvert S \rvert} \sum_{i \in S} L_i + \frac{\log (n / \lvert S \rvert)}{\eta}
+ \frac{\eta T}{8},$$
where $\lvert S \rvert$ is the number of experts in $S$ and $\log$ is the natural logarithm: the
regret against the average loss of the experts of $S$ is at most
$\log(n / \lvert S \rvert)/\eta + \eta T/8$.

Source: derived here, except for the case of a single expert, which is N. Cesa-Bianchi and
G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, Section 2.2,
Theorem 2.2 (not read; unverified). Background: K. Chaudhuri, Y. Freund and D. Hsu, *A
Parameter-Free Hedging Algorithm*, Advances in Neural Information Processing Systems 22, 2009
(not read; unverified). -/
theorem algLoss_le_avg_hoeffding {η : ℝ} (hη : 0 < η) (ls : List (Fin n → ℝ)) (hb : Bounded ls)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    algLoss η ls (fun _ => 1) ≤
      (∑ i ∈ S, expertLoss i ls) / S.card + log (n / S.card) / η + η * ls.length / 8 := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hn : 0 < n := Fin.pos i₀
  have hk : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hup := total_weights_le_hoeffding hn hη.le ls (fun _ => 1) (fun _ => one_pos) hb
  have htot : total (fun _ : Fin n => (1 : ℝ)) = n := by simp [total]
  rw [htot] at hup
  set m := (∑ i ∈ S, expertLoss i ls) / S.card with hm
  -- The experts of `S` keep weight at least `|S| exp (-η m)`.
  have hlow : (S.card : ℝ) * exp (-η * m) ≤ total (weights η ls fun _ => 1) := by
    have hsub : ∑ i ∈ S, exp (-η * expertLoss i ls) ≤ total (weights η ls fun _ => 1) := by
      unfold total
      simp only [weights_apply, one_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ => (exp_pos _).le
    refine le_trans ?_ hsub
    have hstep : ∀ i ∈ S, exp (-η * m) * (1 + (-η * expertLoss i ls - -η * m)) ≤
        exp (-η * expertLoss i ls) := by
      intro i _
      have h := add_one_le_exp (-η * expertLoss i ls - -η * m)
      calc exp (-η * m) * (1 + (-η * expertLoss i ls - -η * m))
          ≤ exp (-η * m) * exp (-η * expertLoss i ls - -η * m) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = exp (-η * expertLoss i ls) := by rw [← exp_add]; ring_nf
    have hsumx : ∑ i ∈ S, -η * expertLoss i ls = S.card * (-η * m) := by
      rw [← Finset.mul_sum, hm]
      field_simp
    have hsum : ∑ i ∈ S, exp (-η * m) * (1 + (-η * expertLoss i ls - -η * m)) =
        S.card * exp (-η * m) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumx]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum hstep
  have h := log_le_log (by positivity) (hlow.trans hup)
  rw [log_mul hk.ne' (exp_pos _).ne', log_exp, log_mul hnpos.ne' (exp_pos _).ne', log_exp] at h
  have hT : η * (η * ls.length / 8) = ls.length * (η ^ 2 / 8) := by ring
  have key : η * algLoss η ls (fun _ => 1) ≤
      η * (m + log (n / S.card) / η + η * ls.length / 8) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne', hT, log_div hnpos.ne' hk.ne']
    linarith
  exact le_of_mul_le_mul_left key hη

-- The quantile form: if at least `k ≥ 1` experts have total loss at most `c`, Hedge pays at most
-- `c + log (n / k) / η + η T / 8`.
theorem algLoss_le_of_le_card_filter {η : ℝ} (hη : 0 < η) (ls : List (Fin n → ℝ))
    (hb : Bounded ls) (c : ℝ) {k : ℕ} (hk : 0 < k)
    (hcard : k ≤ (univ.filter fun i => expertLoss i ls ≤ c).card) :
    algLoss η ls (fun _ => 1) ≤ c + log (n / k) / η + η * ls.length / 8 := by
  set S := univ.filter fun i => expertLoss i ls ≤ c with hSdef
  have hSpos : 0 < S.card := hk.trans_le hcard
  have hS : S.Nonempty := Finset.card_pos.1 hSpos
  have hSr : (0 : ℝ) < S.card := Nat.cast_pos.2 hSpos
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hn : 0 < n := by
    obtain ⟨i, _⟩ := hS
    exact Fin.pos i
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := algLoss_le_avg_hoeffding hη ls hb S hS
  -- The experts of `S` have average loss at most `c`.
  have havg : (∑ i ∈ S, expertLoss i ls) / S.card ≤ c := by
    rw [div_le_iff₀ hSr]
    calc ∑ i ∈ S, expertLoss i ls ≤ ∑ _i ∈ S, c :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
      _ = c * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- A larger set gives a smaller logarithm.
  have hlog : log (n / S.card) ≤ log (n / k) := by
    refine log_le_log (div_pos hnr hSr) ?_
    exact div_le_div_of_nonneg_left hnr.le hkr (by exact_mod_cast hcard)
  have hlogη : log (n / S.card) / η ≤ log (n / k) / η := div_le_div_of_nonneg_right hlog hη.le
  linarith

end Cslib.MachineLearning.Hedge
