/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# The Fixed-Share prior on expert sequences, and the share rate for k switches

A forecaster that should follow the best expert of each period of time can mix exponential weights
over whole sequences of experts. Which prior on sequences makes this cheap, and what does it cost
per switch? The Fixed-Share prior keeps the previous expert with probability $1 - \alpha$ and
otherwise draws one uniformly; a sequence with $s$ switches then has mass
$\frac1N (\alpha/N)^s (1 - \alpha + \alpha/N)^{T-1-s}$, and for $k$ switches the best share rate is
$\alpha = k/(T - 1)$.

**Setting.** $N$ is a number of experts, numbered by $\mathrm{Fin}\,N$, and a sequence of
$T = n + 1$ experts is $a = (a_0, \dots, a_n)$; it switches at $t$ when $a_{t+1} \ne a_t$. For a
share rate $\alpha$ the transition from expert $i$ to expert $j$ has the weight
$P_\alpha(i, j) = (1 - \alpha) \mathbf{1}\{i = j\} + \alpha/N$.

* `transition`, `prior`, `switches`: $P_\alpha(i, j)$, the prior
  $\pi_\alpha(a) = \frac1N \prod_{t < n} P_\alpha(a_t, a_{t+1})$, and the number $s$ of switches.
* `sum_transition_left`, `sum_transition_right`, `transition_nonneg`, `prior_nonneg`, `sum_prior`:
  for $N \ge 1$ the rows and columns of $P_\alpha$ sum to $1$; for $0 \le \alpha \le 1$ the weights
  are nonnegative; and $\pi_\alpha$ sums to $1$ over the sequences.
* `prior_eq`, `prior_ge`: $\pi_\alpha(a) = \frac1N (\alpha/N)^s (1 - \alpha + \alpha/N)^{n-s}$, and
  for $0 \le \alpha \le 1$ this is at least $\frac1N (\alpha/N)^s (1 - \alpha)^{n-s}$.
* `penalty`, `penalty_rate_eq`, `penalty_rate_le`, `penalty_rate_le_log`: the penalty
  $C(\alpha) = ((k + 1) \log N + k \log(1/\alpha) + (T - 1 - k) \log(1/(1 - \alpha)))/\eta$ of $k$
  switches in $T$ rounds is least among $0 < \alpha < 1$ at $p = k/(T - 1)$ for $0 < k < T - 1$,
  where it equals $((k + 1) \log N + (T - 1) H(p))/\eta$, at most
  $((k + 1) \log N + k \log((T - 1)/k) + k)/\eta$.

**Reading.** With $N = 2$ experts and $3$ rounds, the prior with $\alpha = 1/2$ gives the sequence
$(0, 0, 1)$, with one switch, the mass $\frac12 \cdot \frac14 \cdot \frac34 = 3/32$; with $T = 11$
rounds and $k = 2$ switches the best share rate is $1/5$ (tests).

## References

* J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of experts*, Algorithmic
  Learning Theory (ALT 2017), PMLR 76.
* W. M. Koolen and S. de Rooij, *Universal codes from switching strategies*, IEEE Transactions on
  Information Theory 59 (2013).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.FixedSharePrior

open Finset Real

variable {N n : ℕ}

/-- **The Fixed-Share transition weights.** For $N$ experts and a share rate $\alpha$, the weight of
the move from expert $i$ to expert $j$ is
$P_\alpha(i, j) = (1 - \alpha) \mathbf{1}\{i = j\} + \alpha/N$: keep $i$ with probability
$1 - \alpha$, otherwise draw an expert uniformly, $i$ included.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76; W. M. Koolen and S. de Rooij, *Universal
codes from switching strategies*, IEEE Transactions on Information Theory 59 (2013). Introduced
here, as notation. -/
noncomputable def transition (N : ℕ) (α : ℝ) (i j : Fin N) : ℝ :=
  (1 - α) * (if i = j then 1 else 0) + α / N

/-- **The Fixed-Share Markov prior.** For $N$ experts and a share rate $\alpha$, a sequence
$a = (a_0, \dots, a_n)$ of $T = n + 1$ experts has the mass
$\pi_\alpha(a) = \frac1N \prod_{t < n} P_\alpha(a_t, a_{t+1})$: a uniform first expert, then the
transitions; for $T = 1$ the product is $1$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76; W. M. Koolen and S. de Rooij, *Universal
codes from switching strategies*, IEEE Transactions on Information Theory 59 (2013). Introduced
here, as notation. -/
noncomputable def prior (N : ℕ) (α : ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∏ t : Fin n, transition N α (a t.castSucc) (a t.succ)

/-- **The number of switches of a sequence of experts.** The number of $t < n$ with
$a_{t+1} \ne a_t$.

Source: introduced here, as notation. -/
def switches {n : ℕ} (a : Fin (n + 1) → Fin N) : ℕ :=
  #{t : Fin n | a t.castSucc ≠ a t.succ}

/-- **For N ≥ 1 experts, the Fixed-Share transition weights into each expert sum to 1.** For every
share rate $\alpha$ and expert $j$, $\sum_i P_\alpha(i, j) = 1$.

Source: derived here. -/
theorem sum_transition_left [NeZero N] (α : ℝ) (j : Fin N) :
    ∑ i, transition N α i j = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [transition, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **For N ≥ 1 experts, the Fixed-Share transition weights out of each expert sum to 1.** For every
share rate $\alpha$ and expert $i$, $\sum_j P_\alpha(i, j) = 1$.

Source: derived here. -/
theorem sum_transition_right [NeZero N] (α : ℝ) (i : Fin N) :
    ∑ j, transition N α i j = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [transition, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **For 0 ≤ α ≤ 1, the Fixed-Share transition weights are nonnegative.**

Source: derived here. -/
theorem transition_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i j : Fin N) :
    0 ≤ transition N α i j := by
  unfold transition
  have : 0 ≤ (1 - α) * (if i = j then (1 : ℝ) else 0) := by
    split_ifs <;> nlinarith
  have : 0 ≤ α / N := div_nonneg h0 (Nat.cast_nonneg N)
  linarith

/-- **For 0 ≤ α ≤ 1, the Fixed-Share prior of every sequence is nonnegative.**

Source: derived here. -/
theorem prior_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : Fin (n + 1) → Fin N) :
    0 ≤ prior N α a :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (prod_nonneg fun _ _ => transition_nonneg h0 h1 _ _)

-- Putting an expert in front multiplies the prior by one transition.
private lemma prior_cons (α : ℝ) (i : Fin N) (a : Fin (n + 1) → Fin N) :
    prior N α (Fin.cons i a : Fin (n + 2) → Fin N) = transition N α i (a 0) * prior N α a := by
  simp only [prior, Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ]
  have : ∀ t : Fin n, (Fin.cons i a : Fin (n + 2) → Fin N) (Fin.succ t).castSucc =
      a t.castSucc := fun t => by
    rw [← Fin.succ_castSucc, Fin.cons_succ]
  simp only [this]
  ring

/-- **For N ≥ 1 experts and every share rate, the Fixed-Share prior sums to 1 over the sequences of
every length.** For every $\alpha$ and $n$, $\sum_a \pi_\alpha(a) = 1$ over the sequences of $n + 1$
experts: putting an expert in front multiplies the prior by one transition, and the transitions into
each expert sum to $1$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76; W. M. Koolen and S. de Rooij, *Universal
codes from switching strategies*, IEEE Transactions on Information Theory 59 (2013). -/
theorem sum_prior [NeZero N] (α : ℝ) (n : ℕ) : ∑ a : Fin (n + 1) → Fin N, prior N α a = 1 := by
  induction n with
  | zero =>
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [prior, Fintype.card_fin, hN]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => Fin N).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv_apply, prior_cons, ← sum_mul, sum_transition_left, one_mul]
    exact ih

/-- **The Fixed-Share prior of a sequence with s switches is (1/N)(α/N)^s(1 − α + α/N)^(T−1−s).**
For every share rate $\alpha$ and every sequence $a$ of $T = n + 1$ experts with $s$ switches,
$\pi_\alpha(a) = \frac1N (\alpha/N)^s (1 - \alpha + \alpha/N)^{n-s}$: each switch is a transition of
weight $\alpha/N$, and each other step one of weight $1 - \alpha + \alpha/N$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76; W. M. Koolen and S. de Rooij, *Universal
codes from switching strategies*, IEEE Transactions on Information Theory 59 (2013). -/
theorem prior_eq (α : ℝ) (a : Fin (n + 1) → Fin N) :
    prior N α a = (N : ℝ)⁻¹ * (α / N) ^ switches a * (1 - α + α / N) ^ (n - switches a) := by
  unfold prior switches
  rw [mul_assoc]
  congr 1
  rw [← prod_filter_mul_prod_filter_not univ fun t : Fin n => a t.castSucc ≠ a t.succ]
  congr 1
  · rw [prod_congr rfl (g := fun _ => α / N) fun t ht => by
      have h := (mem_filter.1 ht).2
      simp only [transition, h, ↓reduceIte, mul_zero, zero_add], prod_const]
  · rw [prod_congr rfl (g := fun _ => 1 - α + α / N) fun t ht => by
      have h := not_not.1 (mem_filter.1 ht).2
      simp only [transition, h, ↓reduceIte, mul_one], prod_const]
    congr 1
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]

/-- **For 0 ≤ α ≤ 1, the Fixed-Share prior of a sequence with s switches is at least (1/N)(α/N)^s(1
− α)^(T−1−s).** This is the probability of redrawing exactly at the $s$ switches and drawing the
prescribed experts there.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76; W. M. Koolen and S. de Rooij, *Universal
codes from switching strategies*, IEEE Transactions on Information Theory 59 (2013). -/
theorem prior_ge {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : Fin (n + 1) → Fin N) :
    (N : ℝ)⁻¹ * (α / N) ^ switches a * (1 - α) ^ (n - switches a) ≤ prior N α a := by
  rw [prior_eq]
  have hαN : 0 ≤ α / N := div_nonneg h0 (Nat.cast_nonneg N)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) ?_
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (pow_nonneg hαN _)

/-! ### Tuning the share rate -/

/-- **The Fixed-Share penalty of k switches.** For $N$ experts, $T$ rounds, $k$ switches, a rate
$\eta$ and a share rate $\alpha$, the penalty is
$C(\alpha) = ((k + 1) \log N + k \log(1/\alpha) + (T - 1 - k) \log(1/(1 - \alpha)))/\eta$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76. Introduced here, as notation. -/
noncomputable def penalty (N T k : ℕ) (η α : ℝ) : ℝ :=
  ((k + 1) * log N + k * log (1 / α) + (T - 1 - k) * log (1 / (1 - α))) / η

-- Gibbs' inequality for two complementary probabilities: the cross entropy is at least the
-- entropy.
private lemma binEntropy_le_cross {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα0 : 0 < α)
    (hα1 : α < 1) :
    binEntropy p ≤ p * log (1 / α) + (1 - p) * log (1 / (1 - α)) := by
  have h1 := log_le_sub_one_of_pos (div_pos hα0 hp0)
  have h2 := log_le_sub_one_of_pos (div_pos (sub_pos.2 hα1) (sub_pos.2 hp1))
  rw [log_div hα0.ne' hp0.ne'] at h1
  rw [log_div (sub_pos.2 hα1).ne' (sub_pos.2 hp1).ne'] at h2
  have e1 : p * (α / p - 1) = α - p := by field_simp
  have e2 : (1 - p) * ((1 - α) / (1 - p) - 1) = p - α := by
    have : (1 - p) ≠ 0 := (sub_pos.2 hp1).ne'
    field_simp
    ring
  have hb : binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    ring
  rw [hb, one_div, one_div, log_inv, log_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 (sub_pos.2 hp1).le]

/-- **For 0 < k < T − 1, the Fixed-Share penalty at the share rate p = k/(T − 1) is ((k + 1) log N +
(T − 1)H(p))/η.** Here $H(p) = -p \log p - (1 - p) \log(1 - p)$ is the binary entropy in nats.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76. -/
theorem penalty_rate_eq {N T k : ℕ} (hk : 0 < k) (hkT : k < T - 1) (η : ℝ) :
    penalty N T k η (k / (T - 1)) = ((k + 1) * log N + (T - 1) * binEntropy (k / (T - 1))) / η := by
  have hT : (1 : ℝ) < T := by
    have : 2 ≤ T := by omega
    exact_mod_cast this
  have hT1 : (0 : ℝ) < T - 1 := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT' : (k : ℝ) < T - 1 := by
    have h := Nat.cast_lt (α := ℝ) |>.2 hkT
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  unfold penalty
  congr 1
  have hq : 1 - (k : ℝ) / (T - 1) = (T - 1 - k) / (T - 1) := by field_simp
  have hm : (0 : ℝ) < T - 1 - k := by linarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, hq, one_div, one_div,
    inv_div, inv_div, log_div hT1.ne' hk'.ne', log_div hT1.ne' hm.ne']
  simp only [log_div hk'.ne' hT1.ne', log_div hm.ne' hT1.ne']
  field_simp
  ring

/-- **For N ≥ 1, T ≥ 2, 0 < k < T − 1 and η > 0, the Fixed-Share penalty of k switches is least,
among the share rates in (0, 1), at k/(T − 1).** For every $0 < \alpha < 1$, $C(k/(T - 1)) \le C(\alpha)$, by Gibbs'
inequality $H(p) \le p \log(1/\alpha) + (1 - p) \log(1/(1 - \alpha))$. The statement does not use
$N \ge 1$, and $0 < k < T - 1$ gives $T \ge 3$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76. -/
theorem penalty_rate_le {N T k : ℕ} (hk : 0 < k) (hkT : k < T - 1) {η α : ℝ} (hη : 0 < η)
    (hα0 : 0 < α) (hα1 : α < 1) :
    penalty N T k η (k / (T - 1)) ≤ penalty N T k η α := by
  have hT : (1 : ℝ) < T := by
    have : 2 ≤ T := by omega
    exact_mod_cast this
  have hT1 : (0 : ℝ) < T - 1 := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT' : (k : ℝ) < T - 1 := by
    have h := Nat.cast_lt (α := ℝ) |>.2 hkT
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  set p : ℝ := k / (T - 1) with hp
  have hp0 : 0 < p := div_pos hk' hT1
  have hp1 : p < 1 := (div_lt_one hT1).2 hkT'
  have hG := binEntropy_le_cross hp0 hp1 hα0 hα1
  rw [penalty_rate_eq hk hkT η]
  unfold penalty
  refine div_le_div_of_nonneg_right ?_ hη.le
  have hk_eq : (k : ℝ) = (T - 1) * p := by rw [hp]; field_simp
  have hm_eq : (T : ℝ) - 1 - k = (T - 1) * (1 - p) := by rw [hp]; field_simp
  have key : ((T : ℝ) - 1) * binEntropy p ≤
      k * log (1 / α) + (T - 1 - k) * log (1 / (1 - α)) := by
    rw [hm_eq, hk_eq]
    nlinarith [mul_le_mul_of_nonneg_left hG hT1.le]
  linarith

/-- **For N ≥ 1, T ≥ 2, 0 < k < T − 1 and η > 0, the least Fixed-Share penalty of k switches is at
most ((k + 1) log N + k log((T − 1)/k) + k)/η.** At $p = k/(T - 1)$,
$(T - 1 - k) \log(1/(1 - p)) = (T - 1 - k) \log(1 + k/(T - 1 - k)) \le k$.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, Algorithmic Learning Theory (ALT 2017), PMLR 76. -/
theorem penalty_rate_le_log {N T k : ℕ} (hk : 0 < k) (hkT : k < T - 1) {η : ℝ} (hη : 0 < η) :
    penalty N T k η (k / (T - 1)) ≤ ((k + 1) * log N + k * log ((T - 1) / k) + k) / η := by
  have hT : (1 : ℝ) < T := by
    have : 2 ≤ T := by omega
    exact_mod_cast this
  have hT1 : (0 : ℝ) < T - 1 := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT' : (k : ℝ) < T - 1 := by
    have h := Nat.cast_lt (α := ℝ) |>.2 hkT
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  unfold penalty
  refine div_le_div_of_nonneg_right ?_ hη.le
  have hm : (0 : ℝ) < T - 1 - k := by linarith
  have h1 : log (1 / ((k : ℝ) / (T - 1))) = log ((T - 1) / k) := by rw [one_div_div]
  have h2 : 1 - (k : ℝ) / (T - 1) = (T - 1 - k) / (T - 1) := by field_simp
  -- `(T - 1 - k) log ((T - 1) / (T - 1 - k)) ≤ k`, from `log y ≤ y - 1`
  have h3 : log (1 / ((T - 1 - k) / (T - 1))) ≤ k / (T - 1 - k) := by
    rw [one_div_div]
    have := log_le_sub_one_of_pos (div_pos hT1 hm)
    have e : ((T : ℝ) - 1) / (T - 1 - k) - 1 = k / (T - 1 - k) := by field_simp; ring
    linarith
  rw [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at h4
  linarith

end CSLibExt.MachineLearning.FixedSharePrior
