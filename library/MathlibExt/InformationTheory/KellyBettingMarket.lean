/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ContextualMixtureRegret
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# A market of Kelly bettors forecasts like the Bayes mixture of its traders

In a market for a binary event, a yes contract pays $1$ if the event happens and costs $c$, and a no
contract pays $1$ if it does not and costs $1 - c$, so that the prices sum to $1$. Each trader, of
wealth $w_i > 0$ and belief $p_i \in (0, 1)$, takes the price as given and stakes its whole wealth,
the share $p_i$ on yes contracts and the share $1 - p_i$ on no contracts: among the splits of the
whole wealth, this one maximizes its expected log wealth. The price that clears the market is the
wealth-weighted mean belief $\sum_i w_i p_i / \sum_i w_i$, the shares of wealth are updated after
each outcome by Bayes' rule with the beliefs as likelihoods, and over any number of rounds the log
loss of the prices exceeds that of trader $i$ by at most $\log(W/w_i)$, $W$ being the total
wealth.

* `logReturn`, `logReturn_lt`: for a belief $p \in (0, 1)$ and a price $c \in (0, 1)$, the share
  $p$ gives a strictly larger expected log wealth than any other share strictly between $0$ and $1$.
* `price`, `clears_iff`: for positive total wealth and $c \in (0, 1)$, the yes contracts bought
  and the no contracts bought are equal in number exactly when $c = \sum_i w_i p_i / \sum_i w_i$.
* `wealth`, `wealth_spec`: for positive initial wealths and beliefs in $(0, 1)$, betting round after
  round at the clearing prices keeps the total wealth, keeps the prices in $(0, 1)$ and updates the
  shares of wealth by Bayes' rule.
* `logLoss_le`: for positive initial wealths and beliefs in $(0, 1)$, the log loss of the prices
  over $T$ rounds is at most that of trader $i$ plus $\log(W/w_0(i))$.

**Reading.** Two traders of equal wealth with beliefs $0.9$ and $0.5$ clear the market at $0.7$;
after the event they hold the wealths $9/7$ and $5/7$, and the next price, with the same beliefs, is
$53/70$. Against each of two equally rich traders, the prices lose at most $\log 2$ in total,
whatever the outcomes (tests).

## References

* J. L. Kelly Jr., *A new interpretation of information rate*, Bell System Technical Journal 35
  (1956).
* A. Beygelzimer, J. Langford and D. M. Pennock, *Learning performance of prediction markets with
  Kelly bettors*, Proceedings of the 11th International Conference on Autonomous Agents and
  Multiagent Systems (2012).
-/

@[expose] public section

namespace InformationTheory.KellyBettingMarket

open Real Finset

/-- **The expected log of the wealth multiple of a trader of belief $p$ who stakes the share $f$ of
its wealth on yes contracts at the price $c$ and the rest on no contracts.** For reals $p$, $c$ and
$f$, the value $p \log(f/c) + (1 - p) \log((1 - f)/(1 - c))$: a trader who stakes its whole wealth,
the share $f$ on yes contracts, of price $c$ and paying $1$ if the event happens, and the share
$1 - f$ on no contracts, of price $1 - c$ and paying $1$ otherwise, multiplies its wealth by $f/c$
if the event happens and by $(1 - f)/(1 - c)$ if it does not; for $0 \le p \le 1$ this is the mean
of the log of the multiple under the trader's belief $p$. Lean's $\log 0 = 0$ makes the value finite
at $f \in \{0, 1\}$, where the wealth would be $0$ in one outcome.

Source: notation introduced here for the criterion of J. L. Kelly Jr., *A new interpretation of
information rate*, Bell System Technical Journal 35 (1956), for one binary event. -/
noncomputable def logReturn (p c f : ℝ) : ℝ :=
  p * log (f / c) + (1 - p) * log ((1 - f) / (1 - c))

/-- **For a belief $p \in (0, 1)$ and a price $c \in (0, 1)$, staking the share $p$ of the wealth on
yes contracts and $1 - p$ on no contracts gives a strictly larger expected log wealth than any other
share $f$ strictly between $0$ and $1$.** Let $0 < p < 1$ and $0 < c < 1$, and let $f$ be a share
strictly between $0$ and $1$ with $f \ne p$. Then
$p \log(f/c) + (1 - p) \log((1 - f)/(1 - c)) < p \log(p/c) + (1 - p) \log((1 - p)/(1 - c))$. The
shares $0$ and $1$ are excluded: there the wealth would be $0$ in one outcome, and Lean's
$\log 0 = 0$ would make the value finite.

Source: in substance, the log-optimal share of J. L. Kelly Jr., *A new interpretation of information
rate*, Bell System Technical Journal 35 (1956). Derived here: the statement for one binary event,
with its proof from Mathlib's $\log x < x - 1$ for $x \ne 1$. -/
theorem logReturn_lt {p c f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hf0 : 0 < f) (hf1 : f < 1) (hfp : f ≠ p) : logReturn p c f < logReturn p c p := by
  have h1p : 0 < 1 - p := by linarith
  have h1f : 0 < 1 - f := by linarith
  have h1c : 0 < 1 - c := by linarith
  have e : logReturn p c f - logReturn p c p =
      p * log (f / p) + (1 - p) * log ((1 - f) / (1 - p)) := by
    unfold logReturn
    rw [log_div hf0.ne' hc0.ne', log_div hp0.ne' hc0.ne', log_div h1f.ne' h1c.ne',
      log_div h1p.ne' h1c.ne', log_div hf0.ne' hp0.ne', log_div h1f.ne' h1p.ne']
    ring
  have a : log (f / p) < f / p - 1 :=
    log_lt_sub_one_of_pos (div_pos hf0 hp0) (fun h => hfp (by rwa [div_eq_one_iff_eq hp0.ne'] at h))
  have b : log ((1 - f) / (1 - p)) < (1 - f) / (1 - p) - 1 :=
    log_lt_sub_one_of_pos (div_pos h1f h1p) (fun h => hfp (by
      rw [div_eq_one_iff_eq h1p.ne'] at h; linarith))
  have a' := mul_lt_mul_of_pos_left a hp0
  have b' := mul_lt_mul_of_pos_left b h1p
  have ea : p * (f / p - 1) = f - p := by field_simp
  have eb : (1 - p) * ((1 - f) / (1 - p) - 1) = p - f := by field_simp; ring
  linarith

/-- **The wealth-weighted mean belief $\sum_i w_i p_i / \sum_i w_i$.** For a finite set of traders
with wealths $w_i$ and beliefs $p_i$, the value $\sum_i w_i p_i / \sum_i w_i$; it is $0$ when
$\sum_i w_i = 0$, by Lean's $x/0 = 0$.

Source: notation introduced here; in substance, the price of a market with Kelly bettors in A.
Beygelzimer, J. Langford and D. M. Pennock, *Learning performance of prediction markets with Kelly
bettors*, Proceedings of the 11th International Conference on Autonomous Agents and Multiagent
Systems (2012). -/
noncomputable def price {ι : Type*} [Fintype ι] (w p : ι → ℝ) : ℝ :=
  (∑ k, w k * p k) / ∑ k, w k

/-- **In a market for a binary event with prices $c$ and $1 - c$, when traders stake their whole
wealths $w_i$, the shares $p_i$ on yes contracts and $1 - p_i$ on no contracts, the yes contracts
bought and the no contracts bought are equal in number exactly when
$c = \sum_i w_i p_i / \sum_i w_i$.** Let $w$ and $p$ be wealths and beliefs of a finite set of
traders with $\sum_i w_i > 0$, and $0 < c < 1$. The yes contracts bought number $\sum_i w_i p_i / c$
and the no contracts bought number $\sum_i w_i (1 - p_i)/(1 - c)$, and these numbers are equal if
and only if $c = \sum_i w_i p_i / \sum_i w_i$.

Source: in substance, the clearing price of a market with Kelly bettors in A. Beygelzimer, J.
Langford and D. M. Pennock, *Learning performance of prediction markets with Kelly bettors*,
Proceedings of the 11th International Conference on Autonomous Agents and Multiagent Systems (2012).
Derived here: the statement. -/
theorem clears_iff {ι : Type*} [Fintype ι] (w p : ι → ℝ) (hw : 0 < ∑ k, w k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    (∑ k, w k * p k) / c = (∑ k, w k * (1 - p k)) / (1 - c) ↔ c = price w p := by
  have h1 : (1 : ℝ) - c ≠ 0 := by linarith
  have hs : ∑ k, w k * (1 - p k) = ∑ k, w k - ∑ k, w k * p k := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [hs, div_eq_div_iff hc0.ne' h1, price, eq_div_iff hw.ne']
  constructor <;> intro h <;> linarith

/-- **The wealths of traders who bet on a sequence of binary events at the clearing prices.** For
initial wealths $w_0$, beliefs $p_t(i)$ of trader $i$ about the event of round $t$ and outcomes
$y_t$, the wealths are $w_0$ at round $0$; at round $t + 1$, trader $i$ has staked its whole wealth,
the share $p_t(i)$ on yes contracts and the share $1 - p_t(i)$ on no contracts, at the clearing
price $c_t = \sum_j w_t(j) p_t(j) / \sum_j w_t(j)$, so that its wealth is multiplied by $p_t(i)/c_t$
if the event happens and by $(1 - p_t(i))/(1 - c_t)$ if it does not.

Source: notation introduced here; in substance, the market dynamics of A. Beygelzimer, J. Langford
and D. M. Pennock, *Learning performance of prediction markets with Kelly bettors*, Proceedings of
the 11th International Conference on Autonomous Agents and Multiagent Systems (2012). -/
noncomputable def wealth {ι : Type*} [Fintype ι] (w₀ : ι → ℝ) (p : ℕ → ι → ℝ) (y : ℕ → Bool) :
    ℕ → ι → ℝ
  | 0 => w₀
  | t + 1 => fun k => wealth w₀ p y t k *
      (if y t then p t k / price (wealth w₀ p y t) (p t)
        else (1 - p t k) / (1 - price (wealth w₀ p y t) (p t)))

-- The probability that a forecast `q` gives to the outcome `b`.
private lemma outcome_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (b : Bool) :
    0 < (if b then q else 1 - q) := by
  cases b <;> simp <;> linarith

-- The wealth is the total initial wealth times the posterior weight of the Bayes mixture whose
-- prior is the share of initial wealth and whose experts are the traders' beliefs.
private lemma wealth_eq_post {ι : Type*} [Fintype ι] [Nonempty ι] (w₀ : ι → ℝ)
    (hw : ∀ i, 0 < w₀ i) (p : ℕ → ι → ℝ) (hp0 : ∀ t i, 0 < p t i) (hp1 : ∀ t i, p t i < 1)
    (y : ℕ → Bool) :
    let W := ∑ j, w₀ j
    let K : ι → ℕ → Bool → ℝ := fun j t b => if b then p t j else 1 - p t j
    let P : ℕ → ι → ℝ := fun n j => w₀ j / W * (∏ t ∈ range n, K j t (y t)) /
      ∑ k, w₀ k / W * ∏ t ∈ range n, K k t (y t)
    (∀ t i, wealth w₀ p y t i = W * P t i) ∧ (∀ t, ∑ j, P t j = 1) ∧
      (∀ t, (if y t then price (wealth w₀ p y t) (p t) else 1 - price (wealth w₀ p y t) (p t)) =
        ∑ k, P t k * K k t (y t)) ∧
      ∀ n j, ∑ t ∈ range n, log (K j t (y t) / ∑ k, P t k * K k t (y t)) ≤ -log (w₀ j / W) := by
  intro W K P
  have hW : 0 < W := sum_pos (fun j _ => hw j) univ_nonempty
  have hm := InformationTheory.contextual_mixture_regret (fun j => w₀ j / W) K
    (fun j => div_pos (hw j) hW) (by rw [← sum_div, div_self hW.ne'])
    (fun j t b => outcome_pos (hp0 t j) (hp1 t j) b)
    (fun j t => by simp [K]) (fun t => t) y
  obtain ⟨hA, hB⟩ := hm
  have hsum : ∀ t, ∑ j, P t j = 1 := fun t => (hA t).1
  have hstep : ∀ t j, P (t + 1) j = P t j * K j t (y t) / ∑ k, P t k * K k t (y t) :=
    fun t j => (hA t).2.2 j
  have hreg : ∀ n j, ∑ t ∈ range n, log (K j t (y t) / ∑ k, P t k * K k t (y t)) ≤
      -log (w₀ j / W) := fun n j => by
    have := (hB n).2 j
    rw [this.1]; exact this.2
  have hP0 : ∀ j, P 0 j = w₀ j / W := fun j => by
    simp only [P, range_zero, prod_empty, mul_one]
    rw [← sum_div, div_self hW.ne', div_one]
  have hK : ∀ j t b, 0 < K j t b := fun j t b => outcome_pos (hp0 t j) (hp1 t j) b
  have hPpos : ∀ t j, 0 < P t j := fun t j =>
    div_pos (mul_pos (div_pos (hw j) hW) (prod_pos fun s _ => hK j s (y s)))
      (sum_pos (fun k _ => mul_pos (div_pos (hw k) hW) (prod_pos fun s _ => hK k s (y s)))
        univ_nonempty)
  -- the market price is the mixture's probability of `true`
  have hprice : ∀ t, (∀ i, wealth w₀ p y t i = W * P t i) →
      price (wealth w₀ p y t) (p t) = ∑ k, P t k * p t k := fun t h => by
    unfold price
    simp only [h]
    rw [← mul_sum, hsum t, mul_one]
    simp only [mul_assoc, ← mul_sum]
    field_simp
  have hpred : ∀ t, (∀ i, wealth w₀ p y t i = W * P t i) →
      (if y t then price (wealth w₀ p y t) (p t) else 1 - price (wealth w₀ p y t) (p t)) =
        ∑ k, P t k * K k t (y t) := fun t h => by
    rw [hprice t h]
    cases y t
    · simp only [K, Bool.false_eq_true, ite_false, mul_sub, mul_one, sum_sub_distrib, hsum t]
    · simp [K]
  have hwealth : ∀ t i, wealth w₀ p y t i = W * P t i := by
    intro t
    induction t with
    | zero =>
      intro i
      rw [hP0]
      simp only [wealth]
      field_simp
    | succ t ih =>
      intro i
      have hpr := hpred t ih
      have hden : 0 < ∑ k, P t k * K k t (y t) :=
        sum_pos (fun k _ => mul_pos (hPpos t k) (hK k t (y t))) univ_nonempty
      rw [hstep t i]
      simp only [wealth]
      rw [ih i]
      have hfac : (if y t then p t i / price (wealth w₀ p y t) (p t)
          else (1 - p t i) / (1 - price (wealth w₀ p y t) (p t))) =
          K i t (y t) / ∑ k, P t k * K k t (y t) := by
        rw [← hpr]
        cases y t <;> simp [K]
      rw [hfac]
      ring
  exact ⟨hwealth, hsum, fun t => hpred t (hwealth t), hreg⟩

/-- **In a market with traders of positive initial wealths and beliefs in $(0, 1)$ who bet at the
clearing prices, the total wealth stays constant, the prices lie in $(0, 1)$, and the shares of
wealth are updated by Bayes' rule with the beliefs as likelihoods.** In a market for a binary event,
a yes contract pays $1$ if the event happens and costs $c$, and a no contract pays $1$ if it does
not and costs $1 - c$, so that the prices sum to $1$. Each trader, of wealth $w_i > 0$ and belief
$p_i \in (0, 1)$, takes the price as given and stakes its whole wealth, the share $p_i$ on yes
contracts and the share $1 - p_i$ on no contracts, the split that maximizes its expected log wealth;
the price clears the market, $c = \sum_i w_i p_i / \sum_i w_i$. Let the initial wealths be positive
and every belief lie in $(0, 1)$, in every round. Then at every round $t$:

1. the total wealth is the total initial wealth;
2. every wealth is positive;
3. the clearing price lies in $(0, 1)$;
4. the share of trader $i$ at round $t + 1$ is its share at round $t$ times the probability
   $p_t(i)$ or $1 - p_t(i)$ that it gave to the outcome, divided by the sum of these products over
   the traders.

Source: in substance, the market dynamics of A. Beygelzimer, J. Langford and D. M. Pennock,
*Learning performance of prediction markets with Kelly bettors*, Proceedings of the 11th
International Conference on Autonomous Agents and Multiagent Systems (2012). Derived here: the
statements, with their proofs, through the posterior of a Bayes mixture with the traders' beliefs
as experts and the shares of initial wealth as prior. -/
theorem wealth_spec {ι : Type*} [Fintype ι] [Nonempty ι] (w₀ : ι → ℝ) (hw : ∀ k, 0 < w₀ k)
    (p : ℕ → ι → ℝ) (hp0 : ∀ t k, 0 < p t k) (hp1 : ∀ t k, p t k < 1) (y : ℕ → Bool) (t : ℕ) :
    ∑ k, wealth w₀ p y t k = ∑ k, w₀ k ∧ (∀ k, 0 < wealth w₀ p y t k) ∧
      0 < price (wealth w₀ p y t) (p t) ∧ price (wealth w₀ p y t) (p t) < 1 ∧
      ∀ k, wealth w₀ p y (t + 1) k / ∑ j, wealth w₀ p y (t + 1) j =
        wealth w₀ p y t k * (if y t then p t k else 1 - p t k) /
          ∑ j, wealth w₀ p y t j * (if y t then p t j else 1 - p t j) := by
  obtain ⟨hwe, hsum, hpred, -⟩ := wealth_eq_post w₀ hw p hp0 hp1 y
  set W := ∑ j, w₀ j with hWdef
  have hW : 0 < W := sum_pos (fun j _ => hw j) univ_nonempty
  have htot : ∀ t, ∑ i, wealth w₀ p y t i = W := fun t => by
    simp only [hwe t]; rw [← mul_sum, hsum t, mul_one]
  have hpos : ∀ t i, 0 < wealth w₀ p y t i := fun t i => by
    rw [hwe t i]
    refine mul_pos hW (div_pos (mul_pos (div_pos (hw i) hW) (prod_pos fun s _ =>
      outcome_pos (hp0 s i) (hp1 s i) (y s))) (sum_pos (fun k _ => mul_pos (div_pos (hw k) hW)
        (prod_pos fun s _ => outcome_pos (hp0 s k) (hp1 s k) (y s))) univ_nonempty))
  have hpr0 : 0 < price (wealth w₀ p y t) (p t) :=
    div_pos (sum_pos (fun k _ => mul_pos (hpos t k) (hp0 t k)) univ_nonempty)
      (sum_pos (fun k _ => hpos t k) univ_nonempty)
  have hpr1 : price (wealth w₀ p y t) (p t) < 1 := by
    rw [price, div_lt_one (sum_pos (fun k _ => hpos t k) univ_nonempty)]
    exact sum_lt_sum_of_nonempty univ_nonempty fun k _ => by
      have := hpos t k; have := hp1 t k; nlinarith
  refine ⟨htot t, hpos t, hpr0, hpr1, fun i => ?_⟩
  rw [htot (t + 1)]
  have hden : 0 < ∑ j, wealth w₀ p y t j * (if y t then p t j else 1 - p t j) :=
    sum_pos (fun k _ => mul_pos (hpos t k) (outcome_pos (hp0 t k) (hp1 t k) (y t))) univ_nonempty
  have hfac : (∑ j, wealth w₀ p y t j * (if y t then p t j else 1 - p t j)) =
      W * (if y t then price (wealth w₀ p y t) (p t) else 1 - price (wealth w₀ p y t) (p t)) := by
    rw [price, htot t]
    cases y t
    · simp only [Bool.false_eq_true, ite_false, mul_sub, mul_one, sum_sub_distrib]
      field_simp
      rw [htot t]
    · simp only [ite_true]
      field_simp
  rw [hfac]
  simp only [wealth]
  cases y t
  · simp only [Bool.false_eq_true, ite_false]
    have : (1 : ℝ) - price (wealth w₀ p y t) (p t) ≠ 0 := by linarith
    field_simp
  · simp only [ite_true]
    field_simp

/-- **In a market with traders of positive initial wealths and beliefs in $(0, 1)$ who bet at the
clearing prices, the log loss of the prices over $T$ rounds is at most that of any trader $i$ plus
$\log(W/w_0(i))$.** In a market for a binary event, a yes contract pays $1$ if the event happens and
costs $c$, and a no contract pays $1$ if it does not and costs $1 - c$, so that the prices sum to
$1$. Each trader, of wealth $w_i > 0$ and belief $p_i \in (0, 1)$, takes the price as given and
stakes its whole wealth, the share $p_i$ on yes contracts and the share $1 - p_i$ on no contracts,
the split that maximizes its expected log wealth; the price clears the market,
$c = \sum_i w_i p_i / \sum_i w_i$. Let the initial wealths be positive, with total $W$, and every
belief lie in $(0, 1)$, in every round. Then, for every number of rounds $T$ and every trader $i$,
the sum over the rounds of $-\log$ of the probability that the price gave to the outcome is at most
the sum of $-\log$ of the probability that trader $i$ gave to it, plus $\log(W/w_0(i))$.

Source: derived here from the regret bound of a Bayes mixture, with the traders' beliefs as experts
and the shares of initial wealth as prior; in substance, the learning
performance of a market with Kelly bettors in A. Beygelzimer, J. Langford and D. M. Pennock,
*Learning performance of prediction markets with Kelly bettors*, Proceedings of the 11th
International Conference on Autonomous Agents and Multiagent Systems (2012). -/
theorem logLoss_le {ι : Type*} [Fintype ι] [Nonempty ι] (w₀ : ι → ℝ) (hw : ∀ k, 0 < w₀ k)
    (p : ℕ → ι → ℝ) (hp0 : ∀ t k, 0 < p t k) (hp1 : ∀ t k, p t k < 1) (y : ℕ → Bool) (T : ℕ)
    (k : ι) :
    ∑ t ∈ range T, -log (if y t then price (wealth w₀ p y t) (p t)
        else 1 - price (wealth w₀ p y t) (p t)) ≤
      ∑ t ∈ range T, -log (if y t then p t k else 1 - p t k) + log ((∑ j, w₀ j) / w₀ k) := by
  obtain ⟨-, -, hpred, hreg⟩ := wealth_eq_post w₀ hw p hp0 hp1 y
  have hW : 0 < ∑ j, w₀ j := sum_pos (fun j _ => hw j) univ_nonempty
  have h := hreg T k
  simp only [← hpred] at h
  have hq : ∀ t, 0 < (if y t then price (wealth w₀ p y t) (p t)
      else 1 - price (wealth w₀ p y t) (p t)) := fun t => by
    obtain ⟨-, -, h0, h1, -⟩ := wealth_spec w₀ hw p hp0 hp1 y t
    exact outcome_pos h0 h1 (y t)
  have hsplit : ∀ t, log ((if y t then p t k else 1 - p t k) /
      (if y t then price (wealth w₀ p y t) (p t) else 1 - price (wealth w₀ p y t) (p t))) =
      -log (if y t then price (wealth w₀ p y t) (p t) else 1 - price (wealth w₀ p y t) (p t)) -
        -log (if y t then p t k else 1 - p t k) := fun t => by
    rw [log_div (outcome_pos (hp0 t k) (hp1 t k) (y t)).ne' (hq t).ne']
    ring
  simp only [hsplit, sum_sub_distrib] at h
  rw [log_div hW.ne' (hw k).ne']
  rw [log_div (hw k).ne' hW.ne'] at h
  linarith

end InformationTheory.KellyBettingMarket
