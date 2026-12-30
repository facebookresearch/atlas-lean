/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.HedgeHoeffding
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Probability.Independence.Integration

/-!
# Hedge with rates `1/√t`, in the worst case and with random losses

Hedge (exponential weights) with the decreasing rates $\eta_t = 2 \sqrt{\log N / t}$ needs no
horizon and has regret at most $\sqrt{T \log N}$ against every sequence of losses in $[0, 1]$. If
the losses are random, independent from round to round, and one expert is better than every other
by at least $\Delta$ on average, the same algorithm, which knows nothing of this, has expected
regret at most $(6 \log N + 81) / \Delta$, whatever the horizon.

* `hedge_regret_le_sqrt`: the regret against every expert and every sequence of losses in
  $[0, 1]$ is at most $\sqrt{T \log N}$ after $T$ rounds.
* `hedge_stochastic_regret`: for independent loss vectors whose mean gaps to an expert $i_0$ do
  not depend on the round and are at least $\Delta > 0$, the expected regret against $i_0$ is at
  most $(6 \log N + 81) / \Delta$ for every horizon.

## Implementation notes

For the first bound, let $\Phi(\eta, L) = \frac1\eta \log \bigl(\frac1N \sum_i e^{-\eta L_i}\bigr)$.
Hoeffding's lemma for the average loss of a round (`Hedge.total_update_le_hoeffding`) gives
$r_t \le \Phi(\eta_t, L_t) - \Phi(\eta_t, L_{t+1}) + \eta_t / 8$, where $r_t$ is the loss of the
algorithm in round $t$ and $L_t$ the cumulative losses before it. By the power-mean inequality,
$\Phi(\eta, L)$ does not decrease with $\eta$; as the rates decrease, the sum telescopes to at most
$L_T(i_0) + \log N / \eta_T + \sum_t \eta_t / 8$, and
$\sum_{t \le T} 1 / \sqrt t \le 2 \sqrt T$ gives $\sqrt{T \log N}$.

For the second bound, the rounds before $t_0 = \lceil 32 \log N / \Delta^2 \rceil$ cost at most
$\sqrt{t_0 \log N} \le 6 \log N / \Delta$ by the first bound. In a later round the weights depend
only on the earlier losses, so the round costs $\sum_i g_i \mathbb E[v_t(i)]$ on average, with
$g_i$ the gap of expert $i$. The weight $v_t(i)$ is at most
$e^{-\eta_t (L_t(i) - L_t(i_0))}$, and by Hoeffding's inequality
$L_t(i) - L_t(i_0) < t g_i / 2$ with probability at most $e^{-t g_i^2 / 8}$; so
$\mathbb E[v_t(i)] \le e^{-t g_i^2 / 8} + e^{-g_i \sqrt{t \log N / 2}}$. The
bounds $x e^{-t x^2 / 16} \le 2 / \sqrt t$ and $x e^{-x b / 2} \le 2 / b$ remove the gaps $g_i$ in
favour of $\Delta$, and for $t \ge t_0$ the factor $N = e^{\log N}$ is absorbed by half of each
exponent. What is left is a geometric series, at most $17 / \Delta$, and a series in
$e^{-c \sqrt t} / \sqrt t$, which telescopes against $\frac2c e^{-c \sqrt t}$ and is at most
$32 / (\Delta \log N) \le 64 / \Delta$.

## Conventions

Rounds are counted from $0$ in Lean: round $t$ uses the losses of the rounds before it and the
rate $2 \sqrt{\log N / (t + 1)}$. The expected regret is the pseudo-regret against the expert
$i_0$ that is best on average. Losses lie in $[0, 1]$ for every outcome.

## References

* J. Mourtada and S. Gaïffas, *On the Optimality of the Hedge Algorithm in the Stochastic Regime*,
  Journal of Machine Learning Research 20, 2019 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.HedgeStochasticRegime

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Hedge

variable {N : ℕ}

-- The cumulative losses of the first `t` rounds.
@[nolint docBlame]
def cumLoss (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : ℝ := ∑ u ∈ range t, ℓ u i

-- The rate of round `t` (counted from `0`): `2 √(log N / (t + 1))`.
@[nolint docBlame]
noncomputable def rate (N t : ℕ) : ℝ := 2 * √(Real.log N / (t + 1))

-- The weights of round `t`: proportional to `exp (-η_t L_t(i))`.
@[nolint docBlame]
noncomputable def weight (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : ℝ :=
  Real.exp (-(rate N t * cumLoss ℓ t i)) / ∑ j, Real.exp (-(rate N t * cumLoss ℓ t j))

/-! ### The worst case -/

section WorstCase

/-- **Minus the soft minimum of a loss vector at a rate.** For $N$ experts, a rate $\eta$ and
losses $L \in \mathbb{R}^N$, minus the soft minimum is
$\frac1\eta \log \bigl(\frac1N \sum_i e^{-\eta L_i}\bigr)$, read as $0$ when $\eta = 0$.

Source: derived here. -/
noncomputable def softmin (N : ℕ) (η : ℝ) (L : Fin N → ℝ) : ℝ :=
  Real.log ((∑ i, Real.exp (-(η * L i))) / N) / η

/-- **For $N \ge 1$ experts and rates $0 < \eta' \le \eta$, minus the soft minimum at $\eta'$ is
at most minus the soft minimum at $\eta$.** For every loss vector $L \in \mathbb{R}^N$, with
$\Phi(\eta) = \frac1\eta \log \bigl(\frac1N \sum_i e^{-\eta L_i}\bigr)$, the power-mean
inequality gives $\Phi(\eta') \le \Phi(\eta)$.

Source: derived here. -/
lemma softmin_mono (hN : 0 < N) {η' η : ℝ} (hη' : 0 < η') (hle : η' ≤ η)
    (L : Fin N → ℝ) : softmin N η' L ≤ softmin N η L := by
  have hη : 0 < η := hη'.trans_le hle
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set p := η / η' with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hη']; linarith
  have hw : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (s := univ) (fun _ => 1 / (N : ℝ))
    (fun i => Real.exp (-(η' * L i))) (fun _ _ => by positivity) hw
    (fun i _ => (Real.exp_pos _).le) hp1
  have hz : ∀ i, Real.exp (-(η' * L i)) ^ p = Real.exp (-(η * L i)) := fun i => by
    rw [← Real.exp_mul, hp]
    congr 1
    field_simp
  simp only [hz, ← mul_sum] at hpm
  have hA : 0 < 1 / (N : ℝ) * ∑ i, Real.exp (-(η' * L i)) :=
    mul_pos (by positivity) (sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hA p) hpm
  rw [Real.log_rpow hA] at hlog
  simp only [softmin]
  rw [div_le_div_iff₀ hη' hη]
  have e1 : (∑ i, Real.exp (-(η' * L i))) / N = 1 / (N : ℝ) * ∑ i, Real.exp (-(η' * L i)) := by
    ring
  have e2 : (∑ i, Real.exp (-(η * L i))) / N = 1 / (N : ℝ) * ∑ i, Real.exp (-(η * L i)) := by
    ring
  rw [e1, e2]
  rw [hp] at hlog
  have := mul_le_mul_of_nonneg_left hlog hη'.le
  rw [← mul_assoc, mul_div_cancel₀ _ hη'.ne'] at this
  linarith

-- The cumulative losses after one more round.
private lemma cumLoss_succ (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    cumLoss ℓ (t + 1) i = cumLoss ℓ t i + ℓ t i := by
  simp [cumLoss, sum_range_succ]

-- One round: Hoeffding's lemma for the round's average loss.
private lemma round_le (hN : 0 < N) (ℓ : ℕ → Fin N → ℝ) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    (∑ i, Real.exp (-(η * cumLoss ℓ t i)) * ℓ t i) / ∑ i, Real.exp (-(η * cumLoss ℓ t i)) ≤
      softmin N η (cumLoss ℓ t) - softmin N η (cumLoss ℓ (t + 1)) + η / 8 := by
  set w : Fin N → ℝ := fun i => Real.exp (-(η * cumLoss ℓ t i)) with hw
  have hwpos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  have h := total_update_le_hoeffding hwpos hN hη.le (fun i => (hℓ t i).1) (fun i => (hℓ t i).2)
  have hupd : total (update η w (ℓ t)) = ∑ i, Real.exp (-(η * cumLoss ℓ (t + 1) i)) := by
    simp only [total, update, hw, cumLoss_succ, ← Real.exp_add]
    congr 1
    funext i
    congr 1
    ring
  have hS : 0 < total w := sum_pos (fun i _ => hwpos i) ⟨⟨0, hN⟩, mem_univ _⟩
  rw [hupd] at h
  have hS' : 0 < ∑ i, Real.exp (-(η * cumLoss ℓ (t + 1) i)) :=
    sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩
  have hlog := Real.log_le_log hS' h
  rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [softmin]
  rw [Real.log_div hS'.ne' hNr.ne', Real.log_div (by simpa [total] using hS.ne') hNr.ne']
  have hr : roundLoss w (ℓ t) =
      (∑ i, Real.exp (-(η * cumLoss ℓ t i)) * ℓ t i) / ∑ i, Real.exp (-(η * cumLoss ℓ t i)) :=
    rfl
  rw [← hr]
  simp only [total] at hlog
  rw [show ∑ i, w i = ∑ i, Real.exp (-(η * cumLoss ℓ t i)) from rfl] at hlog
  have key : η * roundLoss w (ℓ t) ≤ Real.log (∑ i, Real.exp (-(η * cumLoss ℓ t i))) -
      Real.log (∑ i, Real.exp (-(η * cumLoss ℓ (t + 1) i))) + η ^ 2 / 8 := by linarith
  set A := Real.log (∑ i, Real.exp (-(η * cumLoss ℓ t i)))
  set B := Real.log (∑ i, Real.exp (-(η * cumLoss ℓ (t + 1) i)))
  have e : (A - Real.log N) / η - (B - Real.log N) / η + η / 8 = (A - B + η ^ 2 / 8) / η := by
    field_simp
    ring
  rw [e, le_div_iff₀ hη]
  linarith

-- The rates are positive for at least two experts.
private lemma rate_pos (hN : 2 ≤ N) (t : ℕ) : 0 < rate N t := by
  have : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold rate
  positivity

-- The rates decrease.
private lemma rate_succ_le (N t : ℕ) : rate N (t + 1) ≤ rate N t := by
  unfold rate
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  refine div_le_div_of_nonneg_left (Real.log_natCast_nonneg N) (by positivity) ?_
  push_cast
  linarith

-- The algorithm's loss in round `t`, as the weighted average `Hedge.roundLoss`.
private lemma weight_mul_sum (ℓ : ℕ → Fin N → ℝ) (t : ℕ) :
    ∑ i, weight ℓ t i * ℓ t i = (∑ i, Real.exp (-(rate N t * cumLoss ℓ t i)) * ℓ t i) /
      ∑ i, Real.exp (-(rate N t * cumLoss ℓ t i)) := by
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [weight]
  ring

-- Telescoping the soft minima with decreasing rates.
private lemma telescope (hN : 2 ≤ N) (ℓ : ℕ → Fin N → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), (softmin N (rate N t) (cumLoss ℓ t) -
      softmin N (rate N t) (cumLoss ℓ (t + 1))) ≤
      softmin N (rate N 0) (cumLoss ℓ 0) - softmin N (rate N T) (cumLoss ℓ (T + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have := softmin_mono (by omega) (rate_pos hN (T + 1)) (rate_succ_le N T) (cumLoss ℓ (T + 1))
    linarith

-- `Σ_{t < T} 1 / √(t + 1) ≤ 2 √T`.
private lemma sum_inv_sqrt_le (T : ℕ) : ∑ t ∈ range T, 1 / √((t : ℝ) + 1) ≤ 2 * √(T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    push_cast
    have ha := Real.sqrt_nonneg (T : ℝ)
    have hb : 0 < √((T : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hab : √(T : ℝ) * √((T : ℝ) + 1) ≤ (2 * T + 1) / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hb2 : √((T : ℝ) + 1) ^ 2 = T + 1 := Real.sq_sqrt (by positivity)
    have : 1 / √((T : ℝ) + 1) ≤ 2 * √((T : ℝ) + 1) - 2 * √(T : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith
    linarith

/-- **For $N \ge 1$ experts and a rate $\eta > 0$, the soft minimum is at most every loss plus
$\log N / \eta$.** For every loss vector $L \in \mathbb{R}^N$ and every expert $i_0$,
$-\frac1\eta \log \bigl(\frac1N \sum_i e^{-\eta L_i}\bigr) \le L_{i_0} + \log N / \eta$.

Source: derived here. -/
lemma neg_softmin_le (hN : 0 < N) {η : ℝ} (hη : 0 < η) (L : Fin N → ℝ) (i₀ : Fin N) :
    -softmin N η L ≤ L i₀ + Real.log N / η := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : Real.exp (-(η * L i₀)) ≤ ∑ i, Real.exp (-(η * L i)) :=
    single_le_sum (f := fun i => Real.exp (-(η * L i))) (fun i _ => (Real.exp_pos _).le)
      (mem_univ i₀)
  have hlog : -(η * L i₀) - Real.log N ≤ Real.log ((∑ i, Real.exp (-(η * L i))) / N) := by
    rw [Real.log_div (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩).ne' hNr.ne']
    have := Real.log_le_log (Real.exp_pos _) hS
    rw [Real.log_exp] at this
    linarith
  simp only [softmin]
  rw [neg_le, neg_add']
  have e : -L i₀ - Real.log N / η = (-(η * L i₀) - Real.log N) / η := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hlog hη.le

end WorstCase

/-- **Hedge with the rates $2 \sqrt{\log N / t}$ has regret at most $\sqrt{T \log N}$.** Let
$N \ge 1$ and let $\ell_t(i) \in [0, 1]$ be the losses of $N$ experts in the rounds
$t = 1, 2, \dots$. In round $t$ the algorithm plays the weights
$$v_t(i) = \frac{e^{-\eta_t L_{t-1}(i)}}{\sum_{j} e^{-\eta_t L_{t-1}(j)}}, \qquad
L_{t-1}(i) = \sum_{s < t} \ell_s(i), \qquad \eta_t = 2 \sqrt{\frac{\log N}{t}}.$$
Then for every horizon $T \ge 0$ and every expert $i_0$,
$$\sum_{t=1}^{T} \Bigl(\sum_i v_t(i)\, \ell_t(i) - \ell_t(i_0)\Bigr) \le \sqrt{T \log N}.$$

Source: derived here. Background: J. Mourtada and S. Gaïffas, *On the Optimality of the Hedge
Algorithm in the Stochastic Regime*, Journal of Machine Learning Research 20, 2019 (not read;
unverified). -/
theorem hedge_regret_le_sqrt (ℓ : ℕ → Fin N → ℝ) (hℓ : ∀ t j, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1)
    (T : ℕ) (i₀ : Fin N) :
    ∑ t ∈ range T, (∑ j, weight ℓ t j * ℓ t j - ℓ t i₀) ≤ √(T * Real.log N) := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · -- A single expert: the regret is zero.
    have hN1 : N = 1 := by have := i₀.pos; omega
    subst hN1
    have h0 : ∀ t, ∑ i, weight ℓ t i * ℓ t i - ℓ t i₀ = 0 := fun t => by
      rw [Fin.sum_univ_one, Subsingleton.elim i₀ 0]
      simp [weight]
    rw [sum_congr rfl fun t _ => h0 t]
    simp
  rcases T with _ | T
  · simp
  set L := Real.log N with hLdef
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hround : ∀ t, ∑ i, weight ℓ t i * ℓ t i ≤ softmin N (rate N t) (cumLoss ℓ t) -
      softmin N (rate N t) (cumLoss ℓ (t + 1)) + rate N t / 8 := fun t => by
    rw [weight_mul_sum]
    exact round_le (by omega) ℓ hℓ (rate_pos hN t) t
  have hsum := sum_le_sum fun t (_ : t ∈ range (T + 1)) => hround t
  rw [sum_add_distrib] at hsum
  have htel := telescope hN ℓ T
  have h0 : softmin N (rate N 0) (cumLoss ℓ 0) = 0 := by
    have hNr : (N : ℝ) ≠ 0 := by positivity
    simp [softmin, cumLoss, hNr]
  have hlast := neg_softmin_le (by omega) (rate_pos hN T) (cumLoss ℓ (T + 1)) i₀
  -- The two terms of the bound.
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have hsq : √(((T + 1 : ℕ) : ℝ) * L) = √((T : ℝ) + 1) * √L := by
    push_cast
    exact Real.sqrt_mul hT1.le L
  have hA : L / rate N T = √((T : ℝ) + 1) * √L / 2 := by
    simp only [rate]
    rw [Real.sqrt_div hL.le]
    have hL2 : √L * √L = L := Real.mul_self_sqrt hL.le
    have hs : 0 < √L := Real.sqrt_pos.2 hL
    have ht : 0 < √((T : ℝ) + 1) := Real.sqrt_pos.2 hT1
    rw [div_eq_iff (by positivity)]
    field_simp
    linear_combination -hL2
  have hB : ∑ t ∈ range (T + 1), rate N t / 8 ≤ √((T : ℝ) + 1) * √L / 2 := by
    have e : ∀ t : ℕ, rate N t / 8 = √L / 4 * (1 / √((t : ℝ) + 1)) := fun t => by
      simp only [rate]
      rw [Real.sqrt_div hL.le]
      ring
    simp_rw [e]
    rw [← mul_sum]
    have := sum_inv_sqrt_le (T + 1)
    push_cast at this
    have hs := Real.sqrt_nonneg L
    nlinarith
  have hcum : ∑ t ∈ range (T + 1), ℓ t i₀ = cumLoss ℓ (T + 1) i₀ := rfl
  rw [sum_sub_distrib, hcum, hsq]
  linarith

/-! ### Real inequalities for the stochastic regime -/

section Analytic

-- `x e^{-t x² / 8} ≤ (2 / √t) e^{-t Δ² / 16}` for `0 < Δ ≤ x` and `t > 0`.
private lemma mul_exp_sq_le {Δ x t : ℝ} (hΔ : 0 < Δ) (hx : Δ ≤ x) (ht : 0 < t) :
    x * Real.exp (-(t * x ^ 2 / 8)) ≤ 2 / √t * Real.exp (-(t * Δ ^ 2 / 16)) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  set y := x * √t / 4 with hy
  have hy2 : y ^ 2 = t * x ^ 2 / 16 := by rw [hy]; nlinarith
  have h1 : x * Real.exp (-(t * x ^ 2 / 16)) ≤ 2 / √t := by
    rw [le_div_iff₀ hs]
    have he := Real.add_one_le_exp (y ^ 2)
    have hpos := Real.exp_pos (t * x ^ 2 / 16)
    have hy0 : 0 ≤ y := by rw [hy]; have := hΔ.le.trans hx; positivity
    have : 4 * y ≤ 2 * Real.exp (y ^ 2) := by nlinarith [sq_nonneg (y - 1)]
    rw [hy2] at this
    have e : x * Real.exp (-(t * x ^ 2 / 16)) * √t * Real.exp (t * x ^ 2 / 16) = x * √t := by
      rw [show x * Real.exp (-(t * x ^ 2 / 16)) * √t * Real.exp (t * x ^ 2 / 16) =
        x * √t * (Real.exp (-(t * x ^ 2 / 16)) * Real.exp (t * x ^ 2 / 16)) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have : x * Real.exp (-(t * x ^ 2 / 16)) * √t * Real.exp (t * x ^ 2 / 16) ≤
        2 * Real.exp (t * x ^ 2 / 16) := by
      rw [e]
      linarith
    exact le_of_mul_le_mul_right this hpos
  have h2 : Real.exp (-(t * x ^ 2 / 16)) ≤ Real.exp (-(t * Δ ^ 2 / 16)) := by
    apply Real.exp_le_exp.2
    have : Δ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hΔ.le hx 2
    nlinarith
  have hsplit : x * Real.exp (-(t * x ^ 2 / 8)) =
      x * Real.exp (-(t * x ^ 2 / 16)) * Real.exp (-(t * x ^ 2 / 16)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hsplit]
  have hx0 : 0 ≤ x * Real.exp (-(t * x ^ 2 / 16)) :=
    mul_nonneg (hΔ.le.trans hx) (Real.exp_pos _).le
  calc x * Real.exp (-(t * x ^ 2 / 16)) * Real.exp (-(t * x ^ 2 / 16))
      ≤ 2 / √t * Real.exp (-(t * x ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 2 / √t * Real.exp (-(t * Δ ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

-- `x e^{-x b} ≤ (2 / b) e^{-Δ b / 2}` for `0 < Δ ≤ x` and `b > 0`.
private lemma mul_exp_le {Δ x b : ℝ} (hΔ : 0 < Δ) (hx : Δ ≤ x) (hb : 0 < b) :
    x * Real.exp (-(x * b)) ≤ 2 / b * Real.exp (-(Δ * b / 2)) := by
  have hx0 : 0 < x := hΔ.trans_le hx
  have h1 : x * Real.exp (-(x * b / 2)) ≤ 2 / b := by
    rw [le_div_iff₀ hb]
    have he := Real.add_one_le_exp (x * b / 2)
    have hpos := Real.exp_pos (x * b / 2)
    have e : x * Real.exp (-(x * b / 2)) * b * Real.exp (x * b / 2) = x * b := by
      rw [show x * Real.exp (-(x * b / 2)) * b * Real.exp (x * b / 2) =
        x * b * (Real.exp (-(x * b / 2)) * Real.exp (x * b / 2)) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have : x * Real.exp (-(x * b / 2)) * b * Real.exp (x * b / 2) ≤
        2 * Real.exp (x * b / 2) := by
      rw [e]
      linarith
    exact le_of_mul_le_mul_right this hpos
  have h2 : Real.exp (-(x * b / 2)) ≤ Real.exp (-(Δ * b / 2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsplit : x * Real.exp (-(x * b)) =
      x * Real.exp (-(x * b / 2)) * Real.exp (-(x * b / 2)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hsplit]
  calc x * Real.exp (-(x * b / 2)) * Real.exp (-(x * b / 2))
      ≤ 2 / b * Real.exp (-(x * b / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 2 / b * Real.exp (-(Δ * b / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

-- `1 / (1 - e^{-c}) ≤ 1 + 1 / c` for `c > 0`.
private lemma inv_one_sub_exp_le {c : ℝ} (hc : 0 < c) :
    1 / (1 - Real.exp (-c)) ≤ 1 + 1 / c := by
  have h1 : Real.exp (-c) * (1 + c) ≤ 1 := by
    have := Real.add_one_le_exp c
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos c)]
    linarith
  have h2 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 1 / c) * (1 - Real.exp (-c)) = (1 + c) / c * (1 - Real.exp (-c)) := by
    field_simp
    ring
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

-- `e^{-c √t} / √t ≤ (2 / c) (e^{-c √(t - 1)} - e^{-c √t})` for `t ≥ 1` and `c > 0`.
private lemma exp_sqrt_le {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    1 / √t * Real.exp (-(c * √t)) ≤
      2 / c * (Real.exp (-(c * √(t - 1))) - Real.exp (-(c * √t))) := by
  set a := √(t - 1) with ha
  set s := √t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have has : a ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hs2 : s ^ 2 = t := Real.sq_sqrt (by linarith)
  have ha2 : a ^ 2 = t - 1 := Real.sq_sqrt (by linarith)
  -- `2 s (s - a) ≥ 1`.
  have hkey : 1 ≤ 2 * s * (s - a) := by nlinarith [sq_nonneg (s - a)]
  have hexp : Real.exp (-(c * s)) * (1 + c * (s - a)) ≤ Real.exp (-(c * a)) := by
    have := Real.add_one_le_exp (c * (s - a))
    have e : Real.exp (-(c * a)) = Real.exp (-(c * s)) * Real.exp (c * (s - a)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hE := Real.exp_pos (-(c * s))
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hs0]
  have : 2 / c * (Real.exp (-(c * a)) - Real.exp (-(c * s))) ≥
      2 / c * (Real.exp (-(c * s)) * (c * (s - a))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : 2 / c * (Real.exp (-(c * s)) * (c * (s - a))) = 2 * (s - a) * Real.exp (-(c * s)) := by
    field_simp
  rw [e2] at this
  nlinarith

-- The geometric part of the sum over the late rounds.
private lemma sum_geom_le {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) {t₀ : ℕ} (ht₀ : 16 / Δ ^ 2 ≤ t₀)
    (T : ℕ) : ∑ t ∈ Ico t₀ T, 2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) ≤ 17 / Δ := by
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hsq0 : 4 / Δ ≤ √(t₀ : ℝ) := by
    rw [show 4 / Δ = √((4 / Δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; linarith)
  set r := Real.exp (-(Δ ^ 2 / 32)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hterm : ∀ t ∈ Ico t₀ T, 2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) ≤
      Δ / 2 * r ^ t := by
    intro t ht
    have htt : (t₀ : ℝ) ≤ t := by exact_mod_cast (mem_Ico.1 ht).1
    have hs : 4 / Δ ≤ √(t : ℝ) := hsq0.trans (Real.sqrt_le_sqrt htt)
    have hs0 : 0 < √(t : ℝ) := lt_of_lt_of_le (by positivity) hs
    have h2 : 2 / √(t : ℝ) ≤ Δ / 2 := by
      rw [div_le_iff₀ hs0]
      have : Δ / 2 * (4 / Δ) = 2 := by field_simp; norm_num
      nlinarith
    have he : Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) = r ^ t := by
      rw [hr, ← Real.exp_nat_mul]
      ring_nf
    rw [he]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0 _)
  calc _ ≤ ∑ t ∈ Ico t₀ T, Δ / 2 * r ^ t := sum_le_sum hterm
    _ = Δ / 2 * ∑ t ∈ Ico t₀ T, r ^ t := by rw [mul_sum]
    _ ≤ Δ / 2 * (1 + 32 / Δ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ t ∈ Ico t₀ T, r ^ t ≤ r ^ t₀ / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
          _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1.le)
              (by linarith)
          _ ≤ 1 + 1 / (Δ ^ 2 / 32) := inv_one_sub_exp_le (by positivity)
          _ = 1 + 32 / Δ ^ 2 := by field_simp
    _ ≤ 17 / Δ := by
        rw [mul_add, mul_one, show Δ / 2 * (32 / Δ ^ 2) = 16 / Δ by field_simp; ring]
        have : Δ / 2 ≤ 1 / Δ := by
          rw [le_div_iff₀ hΔ]
          nlinarith
        have e : 17 / Δ = 1 / Δ + 16 / Δ := by ring
        linarith

-- The part of the sum over the late rounds that decays like `e^{-c √t}`.
private lemma sum_sqrt_le {c : ℝ} (hc : 0 < c) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (T : ℕ) :
    ∑ t ∈ Ico t₀ T, 1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ))) ≤ 2 / c := by
  rcases Nat.lt_or_ge T t₀ with hT | hT
  · rw [Ico_eq_empty_of_le hT.le, sum_empty]
    positivity
  have key : ∀ T, t₀ ≤ T → ∑ t ∈ Ico t₀ T, 1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ))) ≤
      2 / c * Real.exp (-(c * √((t₀ : ℝ) - 1))) - 2 / c * Real.exp (-(c * √((T : ℝ) - 1))) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ T hT ih =>
      rw [sum_Ico_succ_top hT]
      have h1 : (1 : ℝ) ≤ T := by exact_mod_cast le_trans ht₀ hT
      have := exp_sqrt_le hc h1
      push_cast
      rw [show (T : ℝ) + 1 - 1 = T by ring]
      linarith
  have := key T hT
  have hp : 0 ≤ 2 / c * Real.exp (-(c * √((T : ℝ) - 1))) := by positivity
  have hq : 2 / c * Real.exp (-(c * √((t₀ : ℝ) - 1))) ≤ 2 / c := by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    have := Real.sqrt_nonneg ((t₀ : ℝ) - 1)
    nlinarith
  linarith

end Analytic

/-! ### Weights -/

section Weights

-- The weights are a law on the experts.
private lemma weight_nonneg (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : 0 ≤ weight ℓ t i :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

-- The weights sum to one.
private lemma sum_weight (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i₀ : Fin N) : ∑ i, weight ℓ t i = 1 := by
  simp only [weight]
  rw [← sum_div, div_self (sum_pos (fun j _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩).ne']

-- Each weight is at most one.
private lemma weight_le_one (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : weight ℓ t i ≤ 1 := by
  rw [← sum_weight ℓ t i]
  exact single_le_sum (f := weight ℓ t) (fun j _ => weight_nonneg ℓ t j) (mem_univ i)

-- A weight is at most `exp (-η_t (L_t(i) - L_t(i₀)))`.
private lemma weight_le_exp (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i i₀ : Fin N) :
    weight ℓ t i ≤ Real.exp (-(rate N t * (cumLoss ℓ t i - cumLoss ℓ t i₀))) := by
  have hS : Real.exp (-(rate N t * cumLoss ℓ t i₀)) ≤
      ∑ j, Real.exp (-(rate N t * cumLoss ℓ t j)) :=
    single_le_sum (f := fun j => Real.exp (-(rate N t * cumLoss ℓ t j)))
      (fun j _ => (Real.exp_pos _).le) (mem_univ i₀)
  rw [weight, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hS)]
  calc Real.exp (-(rate N t * cumLoss ℓ t i)) =
      Real.exp (-(rate N t * (cumLoss ℓ t i - cumLoss ℓ t i₀))) *
        Real.exp (-(rate N t * cumLoss ℓ t i₀)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le

end Weights

/-! ### The stochastic regime -/

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ℓ : ℕ → Ω → Fin N → ℝ}

-- The weight of round `t` as a function of the losses of the earlier rounds.
private noncomputable def pastWeight (t : ℕ) (i : Fin N) (x : range t → Fin N → ℝ) : ℝ :=
  Real.exp (-(rate N t * ∑ u, x u i)) / ∑ j, Real.exp (-(rate N t * ∑ u, x u j))

-- This function is measurable.
private lemma measurable_pastWeight (t : ℕ) (i : Fin N) :
    Measurable (pastWeight (N := N) t i) := by
  unfold pastWeight
  fun_prop

omit [MeasurableSpace Ω] in
private lemma weight_eq_pastWeight (t : ℕ) (i : Fin N) (ω : Ω) :
    weight (fun u => ℓ u ω) t i = pastWeight t i (fun u : range t => ℓ u ω) := by
  simp only [weight, pastWeight, cumLoss]
  congr 1
  · rw [Finset.sum_coe_sort (range t) (fun u => ℓ u ω i)]
  · refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_coe_sort (range t) (fun u => ℓ u ω j)]

-- The weight of round `t` is independent of the losses of round `t`.
private lemma indepFun_weight (hmeas : ∀ t, Measurable (ℓ t)) (hind : iIndepFun ℓ P) (t : ℕ)
    (i i₀ : Fin N) :
    IndepFun (fun ω => weight (fun u => ℓ u ω) t i) (fun ω => ℓ t ω i - ℓ t ω i₀) P := by
  have h := hind.indepFun_finset (range t) {t} (by simp) hmeas
  have h2 := h.comp (measurable_pastWeight t i)
    (show Measurable fun y : ({t} : Finset ℕ) → Fin N → ℝ =>
      y ⟨t, mem_singleton_self t⟩ i - y ⟨t, mem_singleton_self t⟩ i₀ by fun_prop)
  have e1 : (fun ω => weight (fun u => ℓ u ω) t i) =
      pastWeight t i ∘ fun ω (u : range t) => ℓ u ω :=
    funext fun ω => weight_eq_pastWeight t i ω
  rw [e1]
  exact h2

-- The weights are measurable.
private lemma measurable_weight (hmeas : ∀ t, Measurable (ℓ t)) (t : ℕ) (i : Fin N) :
    Measurable fun ω => weight (fun u => ℓ u ω) t i := by
  have : (fun ω => weight (fun u => ℓ u ω) t i) =
      pastWeight t i ∘ fun ω (u : range t) => ℓ u ω :=
    funext fun ω => weight_eq_pastWeight t i ω
  rw [this]
  exact (measurable_pastWeight t i).comp (measurable_pi_iff.2 fun u => hmeas u)

-- The coordinates of the losses are measurable.
private lemma measurable_loss (hmeas : ∀ t, Measurable (ℓ t)) (t : ℕ) (i : Fin N) :
    Measurable fun ω => ℓ t ω i :=
  (measurable_pi_apply i).comp (hmeas t)

-- The expected cost of round `t` is `∑ i, g i 𝔼[v_t(i)]`.
private lemma integral_round (hmeas : ∀ t, Measurable (ℓ t)) (hind : iIndepFun ℓ P)
    (hℓ : ∀ t ω i, 0 ≤ ℓ t ω i ∧ ℓ t ω i ≤ 1) {i₀ : Fin N} {g : Fin N → ℝ}
    (hg : ∀ t i, P[fun ω => ℓ t ω i] - P[fun ω => ℓ t ω i₀] = g i) (t : ℕ) :
    P[fun ω => ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i - ℓ t ω i₀] =
      ∑ i, P[fun ω => weight (fun u => ℓ u ω) t i] * g i := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpt : ∀ ω, ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i - ℓ t ω i₀ =
      ∑ i, weight (fun u => ℓ u ω) t i * (ℓ t ω i - ℓ t ω i₀) := fun ω => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_weight _ t i₀, one_mul]
  simp_rw [hpt]
  have hint : ∀ i, Integrable (fun ω => ℓ t ω i) P := fun i =>
    Integrable.of_bound (measurable_loss hmeas t i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hℓ t ω i).1]
        exact (hℓ t ω i).2)
  have hintw : ∀ i, Integrable (fun ω => weight (fun u => ℓ u ω) t i) P := fun i =>
    Integrable.of_bound (measurable_weight hmeas t i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ t i)]
        exact weight_le_one _ t i)
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine sum_congr rfl fun i _ => ?_
    have h := IndepFun.integral_mul_eq_mul_integral (indepFun_weight hmeas hind t i i₀)
      (measurable_weight hmeas t i).aestronglyMeasurable
      ((measurable_loss hmeas t i).sub (measurable_loss hmeas t i₀)).aestronglyMeasurable
    simp only [Pi.mul_def] at h
    rw [h, integral_sub (hint i) (hint i₀), hg t i]
  · refine Integrable.of_bound (((measurable_weight hmeas t i).mul
      ((measurable_loss hmeas t i).sub (measurable_loss hmeas t i₀)))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ t i)]
    have h1 := weight_le_one (fun u => ℓ u ω) t i
    have h2 : |ℓ t ω i - ℓ t ω i₀| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hℓ t ω i, hℓ t ω i₀]
    nlinarith [abs_nonneg (ℓ t ω i - ℓ t ω i₀), weight_nonneg (fun u => ℓ u ω) t i]

-- The expected weight of a worse expert after `t ≥ 1` rounds (Hoeffding's inequality).
private lemma integral_weight_le (hmeas : ∀ t, Measurable (ℓ t)) (hind : iIndepFun ℓ P)
    (hℓ : ∀ t ω i, 0 ≤ ℓ t ω i ∧ ℓ t ω i ≤ 1) {i₀ : Fin N} {g : Fin N → ℝ}
    (hg : ∀ t i, P[fun ω => ℓ t ω i] - P[fun ω => ℓ t ω i₀] = g i) {t : ℕ} (ht : 1 ≤ t)
    {i : Fin N} (hgi : 0 < g i) :
    P[fun ω => weight (fun u => ℓ u ω) t i] ≤
      Real.exp (-(t * g i ^ 2 / 8)) + Real.exp (-(g i * √(t * Real.log N / 2))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set D : Ω → ℝ := fun ω => cumLoss (fun u => ℓ u ω) t i - cumLoss (fun u => ℓ u ω) t i₀
    with hD
  have hDm : Measurable D := by
    simp only [hD, cumLoss]
    exact (Finset.measurable_sum _ fun u _ => measurable_loss hmeas u i).sub
      (Finset.measurable_sum _ fun u _ => measurable_loss hmeas u i₀)
  set S := {ω | D ω ≤ t * g i / 2} with hS
  have hSm : MeasurableSet S := measurableSet_le hDm measurable_const
  have hrate : 0 ≤ rate N t := by unfold rate; positivity
  set E := Real.exp (-(rate N t * (t * g i / 2))) with hE
  -- Pointwise: the weight is below the indicator of `S` plus `E`.
  have hpt : ∀ ω, weight (fun u => ℓ u ω) t i ≤ S.indicator 1 ω + E := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have := weight_le_one (fun u => ℓ u ω) t i
      have : 0 ≤ E := (Real.exp_pos _).le
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hlt : t * g i / 2 < D ω := lt_of_not_ge hω
      refine (weight_le_exp _ t i i₀).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left hlt.le hrate
      linarith
  have hintw : Integrable (fun ω => weight (fun u => ℓ u ω) t i) P :=
    Integrable.of_bound (measurable_weight hmeas t i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ t i)]
        exact weight_le_one _ t i)
  have hint2 : Integrable (fun ω => S.indicator 1 ω + E) P :=
    ((integrable_const (1 : ℝ)).indicator hSm).add (integrable_const E)
  have h1 : P[fun ω => weight (fun u => ℓ u ω) t i] ≤ P.real S + E := by
    refine (integral_mono hintw hint2 hpt).trans (le_of_eq ?_)
    rw [integral_add (f := S.indicator 1) (g := fun _ => E)
      ((integrable_const (1 : ℝ)).indicator hSm) (integrable_const E),
      integral_indicator_one hSm, integral_const, probReal_univ, one_smul]
  -- Hoeffding's inequality for `D`.
  set Z : Fin t → Ω → ℝ := fun k ω => ℓ k ω i - ℓ k ω i₀ with hZ
  have hZind : iIndepFun Z P :=
    (hind.precomp Fin.val_injective).comp (fun _ x => x i - x i₀) (fun _ => by fun_prop)
  have hZm : ∀ k, AEMeasurable (Z k) P := fun k =>
    ((measurable_loss hmeas k i).sub (measurable_loss hmeas k i₀)).aemeasurable
  have hZb : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (-1 : ℝ) 1 := fun k => ae_of_all _ fun ω => by
    simp only [hZ, Set.mem_Icc]
    constructor <;> linarith [hℓ k ω i, hℓ k ω i₀]
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZind hZm hZb
    (t := g i / 2) (by positivity)
  have hint : ∀ u i, Integrable (fun ω => ℓ u ω i) P := fun u i =>
    Integrable.of_bound (measurable_loss hmeas u i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hℓ u ω i).1]
        exact (hℓ u ω i).2)
  have hmean : ∀ k, P[Z k] = g i := fun k => by
    simp only [hZ]
    rw [integral_sub (hint k i) (hint k i₀), hg k i]
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hsub : S ⊆ {ω | (1 / t : ℝ) * ∑ k, Z k ω - (1 / t : ℝ) * ∑ k, P[Z k] ≤ -(g i / 2)} := by
    intro ω hω
    simp only [hS, Set.mem_ofPred_eq] at hω ⊢
    have hsum : ∑ k, Z k ω = D ω := by
      simp only [hZ, hD, cumLoss, sum_sub_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun k => ℓ k ω i) t,
        Fin.sum_univ_eq_sum_range (fun k => ℓ k ω i₀) t]
    simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    rw [show (1 / t : ℝ) * D ω - 1 / t * (t * g i) = (D ω - t * g i) / t by field_simp,
      div_le_iff₀ htr]
    linarith
  have h2 : P.real S ≤ Real.exp (-(t * g i ^ 2 / 8)) := by
    refine (measureReal_mono hsub).trans (hH.trans (le_of_eq ?_))
    congr 1
    norm_num
    ring
  -- The second term.
  have h3 : E ≤ Real.exp (-(g i * √(t * Real.log N / 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hsq : √(t * Real.log N / 2) ≤ rate N t * t / 2 := by
      have e : rate N t * t / 2 = √((t : ℝ) ^ 2 * (Real.log N / (t + 1))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq htr.le, rate]
        ring
      rw [e]
      refine Real.sqrt_le_sqrt ?_
      rw [show (t : ℝ) ^ 2 * (Real.log N / (t + 1)) = t * Real.log N * (t / (t + 1)) by
        field_simp]
      have : (1 : ℝ) / 2 ≤ t / (t + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        linarith
      have h0 : 0 ≤ t * Real.log N := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hsq hgi.le
    nlinarith
  linarith

end Stochastic

/-- **Hedge with the rates $2 \sqrt{\log N / t}$ has bounded regret when one expert is better on
average.** Let $N \ge 1$, and let the loss vectors $(\ell_t(1), \dots, \ell_t(N))$, for
$t = 1, 2, \dots$, be independent random vectors with values in $[0, 1]^N$; the losses of
different experts in a round need not be independent, and the laws may change from round to
round. Let $i_0$ be an expert and $\Delta > 0$, and suppose that the mean gap
$\mathbb E[\ell_t(i)] - \mathbb E[\ell_t(i_0)]$ does not depend on $t$ and is at least $\Delta$
for every expert $i \ne i_0$. Let the algorithm play in round $t$ the weights
$$v_t(i) = \frac{e^{-\eta_t L_{t-1}(i)}}{\sum_{j} e^{-\eta_t L_{t-1}(j)}}, \qquad
L_{t-1}(i) = \sum_{s < t} \ell_s(i), \qquad \eta_t = 2 \sqrt{\frac{\log N}{t}}.$$
Then for every horizon $T \ge 0$,
$$\mathbb E \Bigl[\sum_{t=1}^{T} \Bigl(\sum_i v_t(i)\, \ell_t(i) - \ell_t(i_0)\Bigr)\Bigr] \le
\frac{6 \log N + 81}{\Delta}.$$

Source: derived here. Background: J. Mourtada and S. Gaïffas, *On the Optimality of the Hedge
Algorithm in the Stochastic Regime*, Journal of Machine Learning Research 20, 2019 (not read;
unverified). -/
theorem hedge_stochastic_regret {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ : ℕ → Ω → Fin N → ℝ} (hmeas : ∀ t, Measurable (ℓ t)) (hind : iIndepFun ℓ P)
    (hℓ : ∀ t ω j, 0 ≤ ℓ t ω j ∧ ℓ t ω j ≤ 1) {i₀ : Fin N} {g : Fin N → ℝ}
    (hg : ∀ t j, P[fun ω => ℓ t ω j] - P[fun ω => ℓ t ω i₀] = g j)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgΔ : ∀ j, j ≠ i₀ → Δ ≤ g j) (T : ℕ) :
    P[fun ω => ∑ t ∈ range T, (∑ j, weight (fun u => ℓ u ω) t j * ℓ t ω j - ℓ t ω i₀)] ≤
      (6 * Real.log N + 81) / Δ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rcases Nat.lt_or_ge N 2 with hN | hN
  · -- A single expert: the regret is zero.
    have hN1 : N = 1 := by have := i₀.pos; omega
    subst hN1
    have h0 : ∀ ω t, ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i - ℓ t ω i₀ = 0 := fun ω t => by
      rw [Fin.sum_univ_one, Subsingleton.elim i₀ 0]
      simp [weight]
    simp only [h0, sum_const_zero, integral_zero, Nat.cast_one, Real.log_one, mul_zero,
      zero_add]
    positivity
  set L := Real.log N with hLdef
  have hL : 1 / 2 ≤ L := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hint : ∀ u i, Integrable (fun ω => ℓ u ω i) P := fun u i =>
    Integrable.of_bound (measurable_loss hmeas u i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hℓ u ω i).1]
        exact (hℓ u ω i).2)
  -- `Δ ≤ 1`, from an expert other than `i₀`.
  have hΔ1 : Δ ≤ 1 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin N, i ≠ i₀ := by
      by_contra h
      push Not at h
      have h0 := h ⟨0, by omega⟩
      have h1 := h ⟨1, by omega⟩
      have := h0.trans h1.symm
      simp [Fin.ext_iff] at this
    have hle : P[fun ω => ℓ 0 ω i] ≤ 1 := by
      have := integral_mono (hint 0 i) (integrable_const (1 : ℝ)) fun ω => (hℓ 0 ω i).2
      simpa using this
    have hge : 0 ≤ P[fun ω => ℓ 0 ω i₀] := integral_nonneg fun ω => (hℓ 0 ω i₀).1
    have := hg 0 i
    linarith [hgΔ i hi]
  -- The round functions are integrable.
  set r : ℕ → Ω → ℝ := fun t ω => ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i - ℓ t ω i₀ with hr
  have hrint : ∀ t, Integrable (r t) P := fun t => by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · exact ((Finset.measurable_sum _ fun i _ => (measurable_weight hmeas t i).mul
        (measurable_loss hmeas t i)).sub (measurable_loss hmeas t i₀)).aestronglyMeasurable
    · have h0 : 0 ≤ ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i :=
        sum_nonneg fun i _ => mul_nonneg (weight_nonneg _ t i) (hℓ t ω i).1
      have h1 : ∑ i, weight (fun u => ℓ u ω) t i * ℓ t ω i ≤ 1 := by
        calc _ ≤ ∑ i, weight (fun u => ℓ u ω) t i :=
              sum_le_sum fun i _ => mul_le_of_le_one_right (weight_nonneg _ t i) (hℓ t ω i).2
          _ = 1 := sum_weight _ t i₀
      rw [Real.norm_eq_abs, abs_le]
      simp only [hr]
      constructor <;> linarith [hℓ t ω i₀]
  change P[fun ω => ∑ t ∈ range T, r t ω] ≤ _
  rw [integral_finsetSum _ fun t _ => hrint t]
  -- The first rounds.
  set t₀ := ⌈32 * L / Δ ^ 2⌉₊ with ht₀
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have ht₀a : 32 * L / Δ ^ 2 ≤ t₀ := Nat.le_ceil _
  have ht₀b : (t₀ : ℝ) < 32 * L / Δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h16 : 16 / Δ ^ 2 ≤ 32 * L / Δ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hΔ2.le
  have hΔsq : Δ ^ 2 ≤ 1 := by nlinarith
  have ht₀1 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ t₀ := by
      have : (16 : ℝ) ≤ 16 / Δ ^ 2 := by rw [le_div_iff₀ hΔ2]; nlinarith
      linarith
    exact_mod_cast this
  set m := min T t₀ with hm
  rw [← sum_range_add_sum_Ico _ (min_le_left T t₀)]
  have hpart1 : ∑ t ∈ range m, P[r t] ≤ 6 * L / Δ := by
    rw [← integral_finsetSum _ fun t _ => hrint t]
    have hpath : ∀ ω, ∑ t ∈ range m, r t ω ≤ √(m * L) := fun ω =>
      hedge_regret_le_sqrt (fun u => ℓ u ω) (fun t i => hℓ t ω i) m i₀
    have h1 : P[fun ω => ∑ t ∈ range m, r t ω] ≤ √(m * L) := by
      have := integral_mono (integrable_finsetSum _ fun t _ => hrint t)
        (integrable_const (√(m * L))) hpath
      simpa using this
    refine h1.trans ?_
    have hmt : (m : ℝ) ≤ t₀ := by exact_mod_cast min_le_right T t₀
    have h36 : (m : ℝ) * L ≤ (6 * L / Δ) ^ 2 := by
      have : (t₀ : ℝ) * L ≤ 32 * L ^ 2 / Δ ^ 2 + L := by
        have := mul_le_mul_of_nonneg_right ht₀b.le (by linarith : (0 : ℝ) ≤ L)
        calc (t₀ : ℝ) * L ≤ (32 * L / Δ ^ 2 + 1) * L := this
          _ = 32 * L ^ 2 / Δ ^ 2 + L := by ring
      have hLL : L ≤ 4 * L ^ 2 / Δ ^ 2 := by
        rw [le_div_iff₀ hΔ2]
        nlinarith
      have e : (6 * L / Δ) ^ 2 = 36 * L ^ 2 / Δ ^ 2 := by ring
      rw [e]
      have : (m : ℝ) * L ≤ t₀ * L := mul_le_mul_of_nonneg_right hmt (by linarith)
      have e2 : 36 * L ^ 2 / Δ ^ 2 = 32 * L ^ 2 / Δ ^ 2 + 4 * L ^ 2 / Δ ^ 2 := by ring
      linarith
    calc √(m * L) ≤ √((6 * L / Δ) ^ 2) := Real.sqrt_le_sqrt h36
      _ = 6 * L / Δ := Real.sqrt_sq (by positivity)
  -- The later rounds.
  have hL2 : 0 < √(L / 2) := Real.sqrt_pos.2 (by linarith)
  set c := Δ / 4 * √(L / 2) with hc
  set K := 2 / √(L / 2) with hK
  have hc0 : 0 < c := by positivity
  set B : ℕ → ℝ := fun t => 2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) +
    K * (1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ)))) with hB
  have hB0 : ∀ t, 0 ≤ B t := fun t => by simp only [hB]; positivity
  have hround : ∀ t, t₀ ≤ t → P[r t] ≤ B t := by
    intro t ht
    have ht1 : 1 ≤ t := ht₀1.trans ht
    have htr : (0 : ℝ) < t := by exact_mod_cast ht1
    have htt : 32 * L / Δ ^ 2 ≤ t := ht₀a.trans (by exact_mod_cast ht)
    have htt' : 32 * L ≤ t * Δ ^ 2 := (div_le_iff₀ hΔ2).1 htt
    simp only [hr]
    rw [integral_round hmeas hind hℓ hg t]
    set b := √((t : ℝ) * L / 2) with hb
    have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hterm : ∀ i, P[fun ω => weight (fun u => ℓ u ω) t i] * g i ≤
        2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 16)) + 2 / b * Real.exp (-(Δ * b / 2)) := by
      intro i
      by_cases hi : i = i₀
      · have h0 : g i = 0 := by
          have := hg 0 i
          rw [hi, sub_self] at this
          rw [hi]
          linarith
        rw [h0, mul_zero]
        positivity
      · have hgi := hgΔ i hi
        have hgi0 : 0 < g i := hΔ.trans_le hgi
        have hw := integral_weight_le hmeas hind hℓ hg ht1 hgi0
        calc P[fun ω => weight (fun u => ℓ u ω) t i] * g i
            ≤ (Real.exp (-(t * g i ^ 2 / 8)) + Real.exp (-(g i * b))) * g i :=
              mul_le_mul_of_nonneg_right hw hgi0.le
          _ = g i * Real.exp (-(t * g i ^ 2 / 8)) + g i * Real.exp (-(g i * b)) := by ring
          _ ≤ _ := add_le_add (mul_exp_sq_le hΔ hgi htr) (mul_exp_le hΔ hgi hb0)
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNe : (N : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
    have hb4 : 4 * L / Δ ≤ b := by
      rw [show 4 * L / Δ = √((4 * L / Δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow, div_le_iff₀ hΔ2]
      nlinarith
    have hLb : L ≤ Δ * b / 4 := by
      have := (div_le_iff₀ hΔ).1 hb4
      linarith
    have e1 : (N : ℝ) * (2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 16))) ≤
        2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) := by
      rw [hNe, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith
    have e2 : (N : ℝ) * (2 / b * Real.exp (-(Δ * b / 2))) ≤
        K * (1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ)))) := by
      have hbt : b = √(t : ℝ) * √(L / 2) := by
        rw [hb, ← Real.sqrt_mul htr.le]
        ring_nf
      have hst : 0 < √(t : ℝ) := Real.sqrt_pos.2 htr
      rw [hNe, mul_left_comm, ← Real.exp_add]
      have : K * (1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ)))) =
          2 / b * Real.exp (-(Δ * b / 4)) := by
        rw [hK, hc, hbt]
        field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith
    simp only [hB]
    rw [mul_add]
    linarith
  have hsub : Ico m T ⊆ Ico t₀ T := by
    intro t ht
    simp only [mem_Ico, hm] at ht ⊢
    omega
  have hpart2 : ∑ t ∈ Ico m T, P[r t] ≤ 17 / Δ + 64 / Δ := by
    calc ∑ t ∈ Ico m T, P[r t] ≤ ∑ t ∈ Ico m T, B t :=
          sum_le_sum fun t ht => hround t (by simp only [mem_Ico, hm] at ht; omega)
      _ ≤ ∑ t ∈ Ico t₀ T, B t := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hB0 t
      _ = ∑ t ∈ Ico t₀ T, 2 / √(t : ℝ) * Real.exp (-((t : ℝ) * Δ ^ 2 / 32)) +
          K * ∑ t ∈ Ico t₀ T, 1 / √(t : ℝ) * Real.exp (-(c * √(t : ℝ))) := by
          simp only [hB, sum_add_distrib, mul_sum]
      _ ≤ 17 / Δ + K * (2 / c) := by
          refine add_le_add (sum_geom_le hΔ hΔ1 (h16.trans ht₀a) T)
            (mul_le_mul_of_nonneg_left (sum_sqrt_le hc0 ht₀1 T) (by positivity))
      _ ≤ 17 / Δ + 64 / Δ := by
          have hsq : √(L / 2) ^ 2 = L / 2 := Real.sq_sqrt (by linarith)
          have e : K * (2 / c) = 32 / (Δ * L) := by
            rw [hK, hc]
            field_simp
            rw [hsq]
            ring
          rw [e]
          have : 32 / (Δ * L) ≤ 64 / Δ := by
            rw [div_le_div_iff₀ (by positivity) hΔ]
            nlinarith
          linarith
  have hfin : 6 * L / Δ + (17 / Δ + 64 / Δ) = (6 * L + 81) / Δ := by ring
  linarith

end Cslib.MachineLearning.HedgeStochasticRegime
