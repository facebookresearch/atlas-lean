/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Tactic

/-!
# Exponentiated gradient keeps up with every constant rebalanced portfolio

For $n$ assets whose price relatives, the ratios of the next price to the current one, lie in
$[r, 1]$ with $r > 0$, the exponentiated gradient keeps a portfolio $p_t$ and moves it to weights
proportional to $p_{t,i} e^{\eta x_{t,i} / (p_t \cdot x_t)}$. For every learning rate $\eta > 0$ its
log wealth over $T$ rounds is at least that of every constant rebalanced portfolio minus
$\log n / \eta + \eta T / (8 r^2)$, and minus $\sqrt{T \log n / 2} / r$ at the rate
$r \sqrt{8 \log n / T}$ for $n \ge 2$ and $T \ge 1$. A constant rebalanced portfolio can beat every
single asset: with cash and an asset that doubles and halves, rescaled to $[1/4, 1]$, rebalancing to
halves gains $\log(9/8)$ over each asset every two rounds, and the exponentiated gradient with the
tuned rate exceeds the log wealth of each asset by at least $m \log(9/8) - 4 \sqrt{m \log 2}$ after
$2m$ rounds.

* `step`, `logWealth`, `crpLogWealth`: the exponentiated gradient and the log wealth of the two
  kinds of portfolio.
* `crpLogWealth_sub_logWealth_le`, `crpLogWealth_sub_logWealth_le_sqrt`: the bounds for every
  learning rate and for the tuned one.
* `alternating`, `crpLogWealth_alternating`, `le_logWealth_alternating`: the rescaled market of
  cash and an asset that doubles and halves.

## References

* D. P. Helmbold, R. E. Schapire, Y. Singer and M. K. Warmuth, *On-line portfolio selection using
  multiplicative updates*, Mathematical Finance 8 (1998), 325–347.
* T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29.
-/

@[expose] public section

namespace Cslib.MachineLearning.ExponentiatedGradientPortfolio

open Finset Real

variable {n : ℕ}

/-- **One step of the exponentiated gradient.** For a learning rate $\eta$, a portfolio $p$ and
price relatives $x$ of $n$ assets, the next portfolio has the weights
$p_i e^{\eta x_i / (p \cdot x)} / \sum_k p_k e^{\eta x_k / (p \cdot x)}$, where
$p \cdot x = \sum_j p_j x_j$ is the return of $p$. When $p \cdot x = 0$, Lean's division gives the
exponent $0$, and when the denominator is $0$ every weight is $0$; the theorems use positive
portfolios and price relatives, where neither happens.

Source: in substance, D. P. Helmbold, R. E. Schapire, Y. Singer and M. K. Warmuth, *On-line
portfolio selection using multiplicative updates*, Mathematical Finance 8 (1998), 325–347. -/
noncomputable def step (η : ℝ) (p x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => p i * exp (η * x i / ∑ j, p j * x j) / ∑ k, p k * exp (η * x k / ∑ j, p j * x j)

/-- **Log wealth of the exponentiated gradient.** For a learning rate $\eta$, a starting portfolio
$p$ and price relatives $x_1, \dots, x_T$ of $n$ assets, given as a list, the sum
$\sum_t \log(p_t \cdot x_t)$, where $p_1 = p$ and $p_{t+1}$ is one step of the exponentiated
gradient from $p_t$ on $x_t$; it is $0$ for no round. When every return is positive, this is the
logarithm of the wealth after $T$ rounds from wealth $1$, rebalanced to $p_t$ before round $t$.

Source: in substance, D. P. Helmbold, R. E. Schapire, Y. Singer and M. K. Warmuth, *On-line
portfolio selection using multiplicative updates*, Mathematical Finance 8 (1998), 325–347. -/
noncomputable def logWealth (η : ℝ) : List (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, p => log (∑ i, p i * x i) + logWealth η xs (step η p x)

/-- **Log wealth of a constant rebalanced portfolio.** For a portfolio $u$ and price relatives
$x_1, \dots, x_T$ of $n$ assets, given as a list, the sum $\sum_t \log(u \cdot x_t)$. When every
return is positive, this is the logarithm of the wealth after $T$ rounds from wealth $1$, rebalanced
to $u$ before every round.

Source: in substance, T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29. -/
noncomputable def crpLogWealth (u : Fin n → ℝ) (xs : List (Fin n → ℝ)) : ℝ :=
  (xs.map fun x => log (∑ i, u i * x i)).sum

-- The return of a portfolio on price relatives in `[r, 1]` lies in `[r, 1]`.
private theorem ret_mem {p x : Fin n → ℝ} {r : ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hx : ∀ i, r ≤ x i ∧ x i ≤ 1) : r ≤ ∑ i, p i * x i ∧ ∑ i, p i * x i ≤ 1 := by
  constructor
  · calc r = ∑ i, p i * r := by rw [← sum_mul, hp1, one_mul]
      _ ≤ ∑ i, p i * x i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hp0 i)
  · calc ∑ i, p i * x i ≤ ∑ i, p i * 1 := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hx i).2 (hp0 i)
      _ = 1 := by rw [← sum_mul, hp1, one_mul]

-- One step keeps a portfolio with positive weights of sum `1`.
private theorem step_spec {η : ℝ} {p x : Fin n → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (∀ i, 0 < step η p x i) ∧ ∑ i, step η p x i = 1 := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hp1
    exact zero_ne_one hp1
  have hZ : 0 < ∑ k, p k * exp (η * x k / ∑ j, p j * x j) :=
    sum_pos (fun k _ => mul_pos (hp0 k) (exp_pos _)) hn
  refine ⟨fun i => div_pos (mul_pos (hp0 i) (exp_pos _)) hZ, ?_⟩
  simp only [step]
  rw [← sum_div, div_self hZ.ne']

-- The losses that Hedge sees along the run of the exponentiated gradient: in each round,
-- `1 - r x_i / p·x` for the current portfolio `p`.
private noncomputable def losses (η r : ℝ) : List (Fin n → ℝ) → (Fin n → ℝ) → List (Fin n → ℝ)
  | [], _ => []
  | x :: xs, p => (fun i => 1 - r * x i / ∑ j, p j * x j) :: losses η r xs (step η p x)

-- There is one list of losses for each round.
private theorem length_losses (η r : ℝ) :
    ∀ (xs : List (Fin n → ℝ)) (p : Fin n → ℝ), (losses η r xs p).length = xs.length
  | [], _ => rfl
  | x :: xs, p => by simp [losses, length_losses η r xs]

-- The losses lie in `[0, 1]` along a run from a portfolio with positive weights of sum `1`.
private theorem bounded_losses {η r : ℝ} (hr : 0 < r) :
    ∀ (xs : List (Fin n → ℝ)), (∀ x ∈ xs, ∀ i, r ≤ x i ∧ x i ≤ 1) →
      ∀ (p : Fin n → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → Hedge.Bounded (losses η r xs p)
  | [], _, _, _, _ => fun ℓ h => by simp [losses] at h
  | x :: xs, hx, p, hp0, hp1 => by
    intro ℓ hℓ
    simp only [losses, List.mem_cons] at hℓ
    rcases hℓ with rfl | hℓ
    · intro i
      have hxi := hx x List.mem_cons_self i
      obtain ⟨hS1, hS2⟩ := ret_mem (fun j => (hp0 j).le) hp1 (hx x List.mem_cons_self)
      have hS : 0 < ∑ j, p j * x j := lt_of_lt_of_le hr hS1
      constructor
      · rw [sub_nonneg, div_le_one hS]
        nlinarith [hxi.2]
      · have : 0 ≤ r * x i / ∑ j, p j * x j := div_nonneg (by nlinarith [hxi.1]) hS.le
        linarith
    · obtain ⟨h0, h1⟩ := step_spec (η := η) (x := x) hp0 hp1
      exact bounded_losses hr xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ h0 h1 ℓ hℓ

-- Hedge's losses and updates do not change when all weights are multiplied by `c > 0`.
private theorem algLoss_smul {η c : ℝ} (hc : 0 < c) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ),
      Hedge.algLoss η ls (fun i => c * w i) = Hedge.algLoss η ls w
  | [], _ => rfl
  | ℓ :: ls, w => by
    have hround : Hedge.roundLoss (fun i => c * w i) ℓ = Hedge.roundLoss w ℓ := by
      simp only [Hedge.roundLoss, Hedge.total, mul_assoc, ← mul_sum]
      rw [mul_div_mul_left _ _ hc.ne']
    have hupd : Hedge.update η (fun i => c * w i) ℓ = fun i => c * Hedge.update η w ℓ i := by
      funext i; simp only [Hedge.update]; ring
    simp only [Hedge.algLoss, hround, hupd, algLoss_smul hc ls]

-- Along the run, the gap of log wealth is at most `1 / r` times the regret of Hedge at the rate
-- `η / r` on the losses `losses`, weighted by `u`.
private theorem gap_le {η r : ℝ} (hη : 0 < η) (hr : 0 < r) {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) :
    ∀ (xs : List (Fin n → ℝ)), (∀ x ∈ xs, ∀ i, r ≤ x i ∧ x i ≤ 1) →
      ∀ (p : Fin n → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 →
        crpLogWealth u xs - logWealth η xs p ≤
          (Hedge.algLoss (η / r) (losses η r xs p) p -
            ∑ i, u i * Hedge.expertLoss i (losses η r xs p)) / r
  | [], _, p, _, _ => by simp [crpLogWealth, logWealth, losses, Hedge.algLoss, Hedge.expertLoss]
  | x :: xs, hx, p, hp0, hp1 => by
    set S := ∑ j, p j * x j with hSdef
    obtain ⟨hS1, hS2⟩ := ret_mem (fun j => (hp0 j).le) hp1 (hx x List.mem_cons_self)
    have hS : 0 < S := lt_of_lt_of_le hr hS1
    obtain ⟨hU1, hU2⟩ := ret_mem hu0 hu1 (hx x List.mem_cons_self)
    have hU : 0 < ∑ i, u i * x i := lt_of_lt_of_le hr hU1
    obtain ⟨hq0, hq1⟩ := step_spec (η := η) (x := x) hp0 hp1
    have ih := gap_le hη hr hu0 hu1 xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ hq0 hq1
    set ℓ : Fin n → ℝ := fun i => 1 - r * x i / S with hℓ
    -- Hedge's update of `p` is a positive multiple of the next portfolio
    have hupd : Hedge.update (η / r) p ℓ =
        fun i => (exp (-(η / r)) * ∑ k, p k * exp (η * x k / S)) * step η p x i := by
      funext i
      have hZ : 0 < ∑ k, p k * exp (η * x k / S) :=
        sum_pos (fun k _ => mul_pos (hp0 k) (exp_pos _))
          ⟨i, mem_univ _⟩
      simp only [Hedge.update, step, ← hSdef, hℓ]
      have hexp : exp (-(η / r) * (1 - r * x i / S)) = exp (-(η / r)) * exp (η * x i / S) := by
        rw [← exp_add]; congr 1; field_simp; ring
      rw [hexp]
      field_simp
    have hc : 0 < exp (-(η / r)) * ∑ k, p k * exp (η * x k / S) :=
      mul_pos (exp_pos _) (sum_pos (fun k _ => mul_pos (hp0 k) (exp_pos _))
        (by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          rw [h, sum_empty] at hp1
          exact zero_ne_one hp1))
    have halg : Hedge.algLoss (η / r) (losses η r (x :: xs) p) p =
        Hedge.roundLoss p ℓ + Hedge.algLoss (η / r) (losses η r xs (step η p x)) (step η p x) := by
      simp only [losses, ← hSdef, ← hℓ, Hedge.algLoss, hupd, algLoss_smul hc]
    have hexp : ∀ i, Hedge.expertLoss i (losses η r (x :: xs) p) =
        ℓ i + Hedge.expertLoss i (losses η r xs (step η p x)) := by
      intro i
      simp [Hedge.expertLoss, losses, ← hSdef, ← hℓ]
    -- the round: `log (u·x) - log (p·x) ≤ (roundLoss - Σ u ℓ) / r`
    have hround : Hedge.roundLoss p ℓ = 1 - r := by
      simp only [Hedge.roundLoss, Hedge.total, hp1, div_one, hℓ, mul_sub, mul_one, sum_sub_distrib]
      have : ∑ i, p i * (r * x i / S) = r := by
        rw [show (fun i => p i * (r * x i / S)) = fun i => (r / S) * (p i * x i) by
          funext i; ring, ← mul_sum, ← hSdef, div_mul_cancel₀ _ hS.ne']
      rw [this]
    have hul : ∑ i, u i * ℓ i = 1 - r * (∑ i, u i * x i) / S := by
      simp only [hℓ, mul_sub, mul_one, sum_sub_distrib, hu1]
      congr 1
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun i _ => by ring
    have hlog : log (∑ i, u i * x i) - log S ≤ (∑ i, u i * x i) / S - 1 := by
      rw [← log_div hU.ne' hS.ne']
      exact log_le_sub_one_of_pos (div_pos hU hS)
    have hround' : log (∑ i, u i * x i) - log S ≤
        (Hedge.roundLoss p ℓ - ∑ i, u i * ℓ i) / r := by
      rw [hround, hul]
      have : (1 - r - (1 - r * (∑ i, u i * x i) / S)) / r = (∑ i, u i * x i) / S - 1 := by
        field_simp
        ring
      rw [this]
      exact hlog
    have hsplit : ∑ i, u i * Hedge.expertLoss i (losses η r (x :: xs) p) =
        ∑ i, u i * ℓ i + ∑ i, u i * Hedge.expertLoss i (losses η r xs (step η p x)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hexp, mul_add]
    have hcrp : crpLogWealth u (x :: xs) = log (∑ i, u i * x i) + crpLogWealth u xs := by
      simp [crpLogWealth]
    rw [hcrp, logWealth, halg, hsplit, ← hSdef]
    have : (Hedge.roundLoss p ℓ + Hedge.algLoss (η / r) (losses η r xs (step η p x))
        (step η p x) - (∑ i, u i * ℓ i +
          ∑ i, u i * Hedge.expertLoss i (losses η r xs (step η p x)))) / r =
        (Hedge.roundLoss p ℓ - ∑ i, u i * ℓ i) / r +
          (Hedge.algLoss (η / r) (losses η r xs (step η p x)) (step η p x) -
            ∑ i, u i * Hedge.expertLoss i (losses η r xs (step η p x))) / r := by ring
    rw [this]
    linarith

/-- **For price relatives in $[r, 1]$, $r > 0$, the exponentiated gradient loses at most
$\log n / \eta + \eta T / (8 r^2)$ in log wealth to every constant rebalanced portfolio.** For $n$
assets, a learning rate $\eta > 0$, a real $r > 0$ and $T$ rounds whose price relatives lie in
$[r, 1]$, the exponentiated gradient from the uniform portfolio has log wealth at least the log
wealth of every constant rebalanced portfolio $u$, with weights $u_i \ge 0$ of sum $1$, minus
$\log n / \eta + \eta T / (8 r^2)$. Such a portfolio exists only for $n \ge 1$, and such price
relatives only for $r \le 1$.

Source: in substance, D. P. Helmbold, R. E. Schapire, Y. Singer and M. K. Warmuth, *On-line
portfolio selection using multiplicative updates*, Mathematical Finance 8 (1998), 325–347; the
reduction to the Hedge bound is derived here. -/
theorem crpLogWealth_sub_logWealth_le {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (xs : List (Fin n → ℝ)) (hx : ∀ x ∈ xs, ∀ i, r ≤ x i ∧ x i ≤ 1)
    {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) :
    crpLogWealth u xs - logWealth η xs (fun _ => 1 / n) ≤
      log n / η + η * xs.length / (8 * r ^ 2) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hu1
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : ∀ i : Fin n, 0 < (fun _ => 1 / (n : ℝ)) i := fun _ => by positivity
  have hp1 : ∑ i : Fin n, (fun _ => 1 / (n : ℝ)) i = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hgap := gap_le hη hr hu0 hu1 xs hx _ hp0 hp1
  set L := losses η r xs (fun _ => 1 / (n : ℝ)) with hL
  have hb : Hedge.Bounded L := bounded_losses hr xs hx _ hp0 hp1
  have hlen : L.length = xs.length := length_losses η r xs _
  have hηr : 0 < η / r := div_pos hη hr
  -- Hedge from the uniform portfolio is Hedge from unit weights
  have halg : Hedge.algLoss (η / r) L (fun _ => 1 / (n : ℝ)) =
      Hedge.algLoss (η / r) L (fun _ => 1) := by
    have := algLoss_smul (η := η / r) (c := 1 / (n : ℝ)) (by positivity) L (fun _ => 1)
    simpa using this
  have hreg : ∀ i, Hedge.algLoss (η / r) L (fun _ => 1) - Hedge.expertLoss i L ≤
      log n / (η / r) + η / r * xs.length / 8 := by
    intro i
    have := Hedge.regret_le_hoeffding hηr L hb i
    rwa [hlen] at this
  have hsum : Hedge.algLoss (η / r) L (fun _ => 1) - ∑ i, u i * Hedge.expertLoss i L ≤
      log n / (η / r) + η / r * xs.length / 8 := by
    have : Hedge.algLoss (η / r) L (fun _ => 1) - ∑ i, u i * Hedge.expertLoss i L =
        ∑ i, u i * (Hedge.algLoss (η / r) L (fun _ => 1) - Hedge.expertLoss i L) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu1, one_mul]
    rw [this]
    calc ∑ i, u i * (Hedge.algLoss (η / r) L (fun _ => 1) - Hedge.expertLoss i L)
        ≤ ∑ i, u i * (log n / (η / r) + η / r * xs.length / 8) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hreg i) (hu0 i)
      _ = log n / (η / r) + η / r * xs.length / 8 := by rw [← sum_mul, hu1, one_mul]
  rw [halg] at hgap
  calc crpLogWealth u xs - logWealth η xs (fun _ => 1 / n)
      ≤ (Hedge.algLoss (η / r) L (fun _ => 1) - ∑ i, u i * Hedge.expertLoss i L) / r := hgap
    _ ≤ (log n / (η / r) + η / r * xs.length / 8) / r := div_le_div_of_nonneg_right hsum hr.le
    _ = log n / η + η * xs.length / (8 * r ^ 2) := by
        field_simp

/-- **For price relatives in $[r, 1]$, $r > 0$, $n \ge 2$ assets and $T \ge 1$ rounds, the
exponentiated gradient at the rate $r \sqrt{8 \log n / T}$ loses at most $\sqrt{T \log n / 2} / r$
in log wealth to every constant rebalanced portfolio.** For $n \ge 2$ assets, a real $r > 0$ and
$T \ge 1$ rounds whose price relatives lie in $[r, 1]$, the exponentiated gradient from the uniform
portfolio at the rate $r \sqrt{8 \log n / T}$ has log wealth at least the log wealth of every
constant rebalanced portfolio, with weights $u_i \ge 0$ of sum $1$, minus $\sqrt{T \log n / 2} / r$.

Source: in substance, D. P. Helmbold, R. E. Schapire, Y. Singer and M. K. Warmuth, *On-line
portfolio selection using multiplicative updates*, Mathematical Finance 8 (1998), 325–347; the
reduction to the Hedge bound is derived here. -/
theorem crpLogWealth_sub_logWealth_le_sqrt {r : ℝ} (hr : 0 < r)
    (xs : List (Fin n → ℝ)) (hx : ∀ x ∈ xs, ∀ i, r ≤ x i ∧ x i ≤ 1) (hT : 0 < xs.length)
    (hn : 1 < n) {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) :
    crpLogWealth u xs - logWealth (r * √(8 * log n / xs.length)) xs (fun _ => 1 / n) ≤
      √(xs.length * log n / 2) / r := by
  have hTpos : (0 : ℝ) < xs.length := by exact_mod_cast hT
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hη0 : 0 < √(8 * log n / xs.length) := sqrt_pos.2 (by positivity)
  have h := crpLogWealth_sub_logWealth_le (mul_pos hr hη0) hr xs hx hu0 hu1
  have htuned := Hedge.hoeffdingBound_tuned hTpos hlog
  unfold Hedge.hoeffdingBound at htuned
  refine h.trans (le_of_eq ?_)
  rw [← htuned]
  field_simp

/-- **Cash and an asset that doubles and halves, rescaled.** For a natural number $m$, the $2m$
rounds in which the price relatives of the two assets are $(1/2, 1)$ and then $(1/2, 1/4)$, repeated
$m$ times: cash that keeps its value and an asset that doubles and then halves, with both price
relatives halved so that they lie in $[1/4, 1]$.

Source: in substance, T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29. -/
noncomputable def alternating (m : ℕ) : List (Fin 2 → ℝ) :=
  (List.replicate m [![1 / 2, 1], ![1 / 2, 1 / 4]]).flatten

-- The log wealth of a constant rebalanced portfolio adds over concatenated lists.
private theorem crpLogWealth_append (u : Fin n → ℝ) (xs ys : List (Fin n → ℝ)) :
    crpLogWealth u (xs ++ ys) = crpLogWealth u xs + crpLogWealth u ys := by
  simp [crpLogWealth]

-- The log wealth of a constant rebalanced portfolio on the alternating market is m times its
-- log wealth over the first two rounds.
private theorem crpLogWealth_alternating_aux (u : Fin 2 → ℝ) (m : ℕ) :
    crpLogWealth u (alternating m) = m * crpLogWealth u [![1 / 2, 1], ![1 / 2, 1 / 4]] := by
  induction m with
  | zero => simp [alternating, crpLogWealth]
  | succ m ih =>
    rw [show alternating (m + 1) = [![1 / 2, 1], ![1 / 2, 1 / 4]] ++ alternating m by
      simp [alternating, List.replicate_succ], crpLogWealth_append, ih]
    push_cast
    ring

/-- **In the alternating market, rebalancing to halves beats each asset by $\log(9/8)$ every two
rounds.** For every natural number $m$, over the $2m$ rounds of the alternating market the constant
rebalanced portfolio $(1/2, 1/2)$ has log wealth $m \log(9/32)$, and each single asset has log
wealth $m \log(1/4)$.

Source: in substance, T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29. -/
theorem crpLogWealth_alternating (m : ℕ) :
    crpLogWealth ![1 / 2, 1 / 2] (alternating m) = m * log (9 / 32) ∧
      ∀ i, crpLogWealth (Pi.single i 1) (alternating m) = m * log (1 / 4) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [crpLogWealth_alternating_aux]
    congr 1
    simp only [crpLogWealth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.sum_univ_two]
    norm_num
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  · rw [crpLogWealth_alternating_aux]
    congr 1
    have h0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) = ![1, 0] := by
      funext j; fin_cases j <;> simp
    have h1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) = ![0, 1] := by
      funext j; fin_cases j <;> simp
    fin_cases i
    · change crpLogWealth (Pi.single (0 : Fin 2) 1) _ = _
      rw [h0]
      simp only [crpLogWealth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Fin.sum_univ_two]
      norm_num
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    · change crpLogWealth (Pi.single (1 : Fin 2) 1) _ = _
      rw [h1]
      simp only [crpLogWealth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Fin.sum_univ_two]
      norm_num

/-- **In the alternating market, the exponentiated gradient with the tuned rate exceeds the log
wealth of each asset by at least $m \log(9/8) - 4 \sqrt{m \log 2}$.** For a natural number
$m \ge 1$, over the $2m$ rounds of the alternating market the exponentiated gradient from
$(1/2, 1/2)$ at the rate $\sqrt{\log 2 / m} / 2$ has log wealth at least
$m \log(1/4) + m \log(9/8) - 4 \sqrt{m \log 2}$, where $m \log(1/4)$ is the log wealth of each
asset.

Source: derived here from the tuned bound, with the market of T. M. Cover, *Universal portfolios*,
Mathematical Finance 1 (1991), 1–29. -/
theorem le_logWealth_alternating {m : ℕ} (hm : 0 < m) :
    m * log (1 / 4) + (m * log (9 / 8) - 4 * √(m * log 2)) ≤
      logWealth (√(log 2 / m) / 2) (alternating m) (fun _ => 1 / 2) := by
  have hlen : (alternating m).length = 2 * m := by
    simp [alternating, List.length_flatten, mul_comm]
  have hx : ∀ x ∈ alternating m, ∀ i, (1 / 4 : ℝ) ≤ x i ∧ x i ≤ 1 := by
    intro x hx i
    simp only [alternating, List.mem_flatten, List.mem_replicate] at hx
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> fin_cases i <;> norm_num
  have hu0 : ∀ i, (0 : ℝ) ≤ ![1 / 2, 1 / 2] i := fun i => by fin_cases i <;> norm_num
  have hu1 : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]
  have hT : 0 < (alternating m).length := by rw [hlen]; omega
  have h := crpLogWealth_sub_logWealth_le_sqrt (n := 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (alternating m) hx hT (by norm_num) hu0 hu1
  rw [(crpLogWealth_alternating m).1, hlen] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrate : (1 / 4 : ℝ) * √(8 * log ((2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) = √(log 2 / m) / 2 := by
    push_cast
    rw [show 8 * log 2 / (2 * (m : ℝ)) = 2 ^ 2 * (log 2 / m) by field_simp; ring,
      sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    ring
  have hbound : √(((2 * m : ℕ) : ℝ) * log ((2 : ℕ) : ℝ) / 2) / (1 / 4) = 4 * √(m * log 2) := by
    push_cast
    rw [show 2 * (m : ℝ) * log 2 / 2 = m * log 2 by ring]
    ring
  have hhalf : (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ)) = fun _ => 1 / 2 := by norm_num
  rw [hrate, hbound, hhalf] at h
  have h98 : log (9 / 32) = log (1 / 4) + log (9 / 8) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h98] at h
  linarith

end Cslib.MachineLearning.ExponentiatedGradientPortfolio
