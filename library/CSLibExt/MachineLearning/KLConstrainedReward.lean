/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# Reward maximization under a relative-entropy budget

At one prompt `x`, let `p = π_ref(· | x)` charge every response and let the reward `r(x, ·)` be
non-constant. The tilted policies `q_s = optimalPolicy r π_ref s⁻¹ x`, `s ≥ 0`, solve the problem of
maximizing `E_q[r]` over the response distributions `q` with `KL(q ‖ p) ≤ ε`
(`isGreatest_klBudget`): `KL(q_s ‖ p)` is strictly increasing in `s` and takes exactly the values in
`[0, κ)`, where `κ = -log p(Y*)` and `Y*` is the set of maximizers of the reward; for `0 ≤ ε < κ`
the budget is attained by exactly one `s`, `q_s` is the unique maximizer, and, if `ε > 0`, the
maximum is `min_{t > 0} (ε + log Z(t)) / t`; for `ε ≥ κ` the maximum is the largest reward.

The proof rests on the identity `s E_δ[r] - KL(δ ‖ p) = log Z(s) - KL(δ ‖ q_s)`, which is
`sub_eq_log_partitionFunction_sub_klDiv` multiplied by `s`, and on the closed form
`KL(q_s ‖ p) = s E_{q_s}[r] - log Z(s)`, continuous in `s`.
-/

@[expose] public section

open MeasureTheory InformationTheory Real Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)
open scoped ENNReal

namespace Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)

/- Relative entropies to a probability mass function that charges every point. -/
private lemma klDiv_ne_top_of_ne_zero [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p : PMF Y} (hp : ∀ y, p y ≠ 0) (δ : PMF Y) : klDiv δ.toMeasure p.toMeasure ≠ ⊤ :=
  klDiv_ne_top (toMeasure_absolutelyContinuous fun y h ↦ absurd h (hp y)) Integrable.of_finite

private lemma eq_of_toReal_klDiv_eq_zero [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p δ : PMF Y} (hp : ∀ y, p y ≠ 0)
    (h : (klDiv δ.toMeasure p.toMeasure).toReal = 0) : δ = p :=
  PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1
    (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (klDiv_ne_top_of_ne_zero hp δ)))

variable [Fintype Y]

/- The partition function and the tilted policy at the temperature `s⁻¹`. -/
private lemma partitionFunction_inv (s : ℝ) :
    partitionFunction r πref s⁻¹ x = ∑ y, (πref x y).toReal * exp (r (x, y) * s) := by
  simp only [partitionFunction, div_inv_eq_mul]

private lemma optimalPolicy_inv_toReal (s : ℝ) (y : Y) :
    (optimalPolicy r πref s⁻¹ x y).toReal =
      (πref x y).toReal * exp (r (x, y) * s) / partitionFunction r πref s⁻¹ x := by
  rw [optimalPolicy_toReal, div_inv_eq_mul]

private lemma partitionFunction_inv_zero : partitionFunction r πref 0⁻¹ x = 1 := by
  rw [partitionFunction_inv]
  simp [sum_toReal_eq_one]

private lemma optimalPolicy_inv_zero : optimalPolicy r πref 0⁻¹ x = πref x := by
  ext y
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ y), optimalPolicy_inv_toReal,
    partitionFunction_inv_zero, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (πref x) y)]
  simp

/- Distinct inverse temperatures give distinct tilted policies when the reward is not
constant. -/
private lemma eq_of_optimalPolicy_inv_eq (hp : ∀ y, πref x y ≠ 0)
    (hr : ∃ y y', r (x, y) ≠ r (x, y')) {s t : ℝ}
    (h : optimalPolicy r πref s⁻¹ x = optimalPolicy r πref t⁻¹ x) : s = t := by
  by_contra hst
  obtain ⟨y, y', hyy'⟩ := hr
  have key : ∀ z, exp (r (x, z) * (s - t)) =
      partitionFunction r πref s⁻¹ x / partitionFunction r πref t⁻¹ x := by
    intro z
    have hz := congrArg (fun μ : PMF Y ↦ (μ z).toReal) h
    simp only [optimalPolicy_inv_toReal] at hz
    have hp0 := ENNReal.toReal_pos (hp z) (PMF.apply_ne_top _ _)
    have hZs := partitionFunction_pos r πref s⁻¹ x
    have hZt := partitionFunction_pos r πref t⁻¹ x
    rw [div_eq_div_iff hZs.ne' hZt.ne'] at hz
    rw [mul_sub, exp_sub, div_eq_div_iff (exp_pos _).ne' hZt.ne']
    apply mul_left_cancel₀ hp0.ne'
    linear_combination hz
  have e := (key y).trans (key y').symm
  rw [exp_eq_exp] at e
  exact hyy' (mul_right_cancel₀ (sub_ne_zero.2 hst) e)

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/- The identity `s E_δ[r] - KL(δ ‖ p) = log Z(s) - KL(δ ‖ q_s)` for `s ≥ 0`. -/
private lemma identity (hp : ∀ y, πref x y ≠ 0) {s : ℝ} (hs : 0 ≤ s) (δ : PMF Y) :
    s * ∑ y, (δ y).toReal * r (x, y) - (klDiv δ.toMeasure (πref x).toMeasure).toReal =
      Real.log (partitionFunction r πref s⁻¹ x) -
        (klDiv δ.toMeasure (optimalPolicy r πref s⁻¹ x).toMeasure).toReal := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [optimalPolicy_inv_zero, partitionFunction_inv_zero]
    simp
  · have h := sub_eq_log_partitionFunction_sub_klDiv r πref (inv_ne_zero hs.ne') x (δ := δ)
      fun y h ↦ absurd h (hp y)
    rw [← toReal_klDiv_toMeasure fun y h ↦ absurd h (hp y)] at h
    have e := congrArg (s * ·) h
    simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at e
    linarith

/- For `s > 0`, `KL(q_s ‖ p) ≥ -log (p(Y*) + exp (-g s)) - 2 / (s g p(Y*))`, where `g > 0`
separates the largest reward from the others. -/
private lemma le_toReal_klDiv (hp : ∀ y, πref x y ≠ 0) {g rmax ps : ℝ} (hg : 0 < g)
    (hle : ∀ y, r (x, y) ≤ rmax) (hgap : ∀ y, r (x, y) < rmax → r (x, y) ≤ rmax - g)
    (hps : ps = ∑ y ∈ univ.filter (fun y ↦ r (x, y) = rmax), (πref x y).toReal)
    (hps0 : 0 < ps) {s : ℝ} (hs : 0 < s) :
    -Real.log (ps + exp (-(g * s))) - 2 / (s * g * ps) ≤
      (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal := by
  have hppos : ∀ y, 0 < (πref x y).toReal := fun y ↦
    ENNReal.toReal_pos (hp y) (PMF.apply_ne_top _ _)
  set Z := partitionFunction r πref s⁻¹ x with hZdef
  have hZpos : 0 < Z := partitionFunction_pos r πref s⁻¹ x
  have hK := identity r πref x hp hs.le (optimalPolicy r πref s⁻¹ x)
  rw [klDiv_self, ENNReal.toReal_zero, sub_zero] at hK
  -- Bounds on the partition function.
  have hsplit : Z = ps * exp (rmax * s) + ∑ y ∈ univ.filter (fun y ↦ ¬ r (x, y) = rmax),
      (πref x y).toReal * exp (r (x, y) * s) := by
    rw [hZdef, partitionFunction_inv,
      ← Finset.sum_filter_add_sum_filter_not univ (fun y ↦ r (x, y) = rmax), hps, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.1 hy).2]
  have hrest0 : 0 ≤ ∑ y ∈ univ.filter (fun y ↦ ¬ r (x, y) = rmax),
      (πref x y).toReal * exp (r (x, y) * s) :=
    Finset.sum_nonneg fun y _ ↦ by positivity
  have hrest : ∑ y ∈ univ.filter (fun y ↦ ¬ r (x, y) = rmax),
      (πref x y).toReal * exp (r (x, y) * s) ≤ exp ((rmax - g) * s) := by
    calc _ ≤ ∑ y ∈ univ.filter (fun y ↦ ¬ r (x, y) = rmax),
          (πref x y).toReal * exp ((rmax - g) * s) :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (exp_le_exp.2
            (mul_le_mul_of_nonneg_right (hgap y (lt_of_le_of_ne (hle y)
              (Finset.mem_filter.1 hy).2)) hs.le)) (hppos y).le
      _ ≤ ∑ y, (πref x y).toReal * exp ((rmax - g) * s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ ↦ by positivity
      _ = exp ((rmax - g) * s) := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  have hZlow : ps * exp (rmax * s) ≤ Z := by rw [hsplit]; linarith
  have hZup : Z ≤ exp (rmax * s) * (ps + exp (-(g * s))) := by
    rw [hsplit, mul_add, mul_comm (exp _) ps, ← exp_add,
      show rmax * s + -(g * s) = (rmax - g) * s by ring]
    linarith
  have hlogZ : Real.log Z ≤ rmax * s + Real.log (ps + exp (-(g * s))) := by
    have h := log_le_log hZpos hZup
    rwa [log_mul (exp_pos _).ne' (by positivity), log_exp] at h
  -- The mean reward under the tilted policy.
  have hterm : ∀ y, (optimalPolicy r πref s⁻¹ x y).toReal * (s * (rmax - r (x, y))) ≤
      (πref x y).toReal * (2 / (s * g * ps)) := by
    intro y
    rw [optimalPolicy_inv_toReal]
    rcases (hle y).lt_or_eq with hlt | heq
    · set a := s * (rmax - r (x, y))
      have ha : s * g ≤ a := mul_le_mul_of_nonneg_left (by linarith [hgap y hlt]) hs.le
      have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hs hg) ha
      have hexp : exp (-a) * a ≤ 2 / a := by
        rw [le_div_iff₀ ha0]
        have hq := quadratic_le_exp_of_nonneg ha0.le
        have h2 : exp (-a) * a * a = a ^ 2 / exp a := by rw [exp_neg]; field_simp
        rw [h2, div_le_iff₀ (exp_pos _)]
        nlinarith
      have he : exp (r (x, y) * s) / exp (rmax * s) = exp (-a) := by
        rw [← exp_sub]; congr 1; ring
      calc (πref x y).toReal * exp (r (x, y) * s) / Z * a
          ≤ (πref x y).toReal * exp (r (x, y) * s) / (ps * exp (rmax * s)) * a := by
            gcongr
      _ = (πref x y).toReal / ps * (exp (-a) * a) := by
            rw [← he]; field_simp
      _ ≤ (πref x y).toReal / ps * (2 / a) := by gcongr
      _ ≤ (πref x y).toReal / ps * (2 / (s * g)) := by gcongr
      _ = (πref x y).toReal * (2 / (s * g * ps)) := by field_simp
    · rw [heq, sub_self, mul_zero, mul_zero]
      positivity
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y
  rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul] at hsum
  have e : ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * (s * (rmax - r (x, y))) =
      rmax * s - s * ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) := by
    have h : ∀ y, (optimalPolicy r πref s⁻¹ x y).toReal * (s * (rmax - r (x, y))) =
        s * rmax * (optimalPolicy r πref s⁻¹ x y).toReal -
          s * ((optimalPolicy r πref s⁻¹ x y).toReal * r (x, y)) := fun y ↦ by ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_toReal_eq_one]
    ring
  rw [e] at hsum
  linarith

/-- **Reward maximization under a relative-entropy budget.** Let $Y$ be a finite nonempty set of
responses to a fixed prompt, let $p$ be a probability distribution on $Y$ with $p(y) > 0$ for every
$y$, and let $r : Y \to \mathbb{R}$ be a reward that is not constant. For a probability
distribution $q$ on $Y$, write $\mathbb{E}_q[r] = \sum_y q(y) r(y)$ and let
$\mathrm{KL}(q \,\|\, p) = \sum_y q(y) \log (q(y)/p(y))$, with $0 \log 0 = 0$, be its relative
entropy with respect to $p$. For $s \ge 0$ let $Z(s) = \sum_y p(y) e^{s r(y)}$ and let $q_s$ be
the distribution $q_s(y) = p(y) e^{s r(y)} / Z(s)$, so that $q_0 = p$. Let $r_{\max}$ be the
largest value of $r$, let $p_{\max}$ be the total probability under $p$ of the responses where
$r = r_{\max}$, and let $\kappa = -\log p_{\max}$. Then:

1. $\kappa > 0$;
2. for $s \ge 0$, $\mathrm{KL}(q_s \,\|\, p)$ is strictly increasing in $s$ and less than
   $\kappa$, and for every $\varepsilon$ with $0 \le \varepsilon < \kappa$ there is exactly one
   $s \ge 0$ with $\mathrm{KL}(q_s \,\|\, p) = \varepsilon$;
3. for every $s \ge 0$, with $\varepsilon = \mathrm{KL}(q_s \,\|\, p)$, the distribution $q_s$
   maximizes $\mathbb{E}_q[r]$ over the distributions $q$ with
   $\mathrm{KL}(q \,\|\, p) \le \varepsilon$, it is the only maximizer, and if
   $\varepsilon > 0$ the maximum equals the minimum of $(\varepsilon + \log Z(t))/t$ over $t > 0$;
4. for every $\varepsilon \ge \kappa$, the maximum of $\mathbb{E}_q[r]$ over the distributions $q$
   with $\mathrm{KL}(q \,\|\, p) \le \varepsilon$ is $r_{\max}$.

Source: derived here. Background: A. Abdolmaleki, J. T. Springenberg, Y. Tassa, R. Munos,
N. Heess and M. Riedmiller, *Maximum a Posteriori Policy Optimisation*, International Conference
on Learning Representations, 2018 (not read; unverified). -/
theorem isGreatest_klBudget [Nonempty Y] (hp : ∀ y, πref x y ≠ 0)
    (hr : ∃ y y', r (x, y) ≠ r (x, y')) :
    let q : ℝ → PMF Y := fun s ↦ optimalPolicy r πref s⁻¹ x
    let value : PMF Y → ℝ := fun δ ↦ ∑ y, (δ y).toReal * r (x, y)
    let feasible : ℝ → Set ℝ := fun ε ↦
      value '' {δ | klDiv δ.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal ε}
    let rmax := Finset.univ.sup' Finset.univ_nonempty fun y ↦ r (x, y)
    let κ := -Real.log (∑ y ∈ Finset.univ.filter (fun y ↦ r (x, y) = rmax), (πref x y).toReal)
    0 < κ ∧
    ((∀ s t, 0 ≤ s → s < t →
        klDiv (q s).toMeasure (πref x).toMeasure < klDiv (q t).toMeasure (πref x).toMeasure) ∧
      (∀ s, 0 ≤ s → klDiv (q s).toMeasure (πref x).toMeasure < ENNReal.ofReal κ) ∧
      ∀ ε, 0 ≤ ε → ε < κ →
        ∃! s, 0 ≤ s ∧ klDiv (q s).toMeasure (πref x).toMeasure = ENNReal.ofReal ε) ∧
    (∀ s ε, 0 ≤ s → 0 ≤ ε → klDiv (q s).toMeasure (πref x).toMeasure = ENNReal.ofReal ε →
      IsGreatest (feasible ε) (value (q s)) ∧
      (∀ δ : PMF Y, klDiv δ.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal ε →
        value δ = value (q s) → δ = q s) ∧
      (0 < ε → IsLeast ((fun t ↦ (ε + Real.log (partitionFunction r πref t⁻¹ x)) / t) ''
        Set.Ioi 0) (value (q s)))) ∧
    (∀ ε, κ ≤ ε → IsGreatest (feasible ε) rmax) := by
  intro q value feasible rmax κ
  have hppos : ∀ y, 0 < (πref x y).toReal := fun y ↦
    ENNReal.toReal_pos (hp y) (PMF.apply_ne_top _ _)
  have hpq : ∀ s y, optimalPolicy r πref s⁻¹ x y ≠ 0 := fun s y h ↦
    hp y ((optimalPolicy_eq_zero_iff r πref s⁻¹ x y).1 h)
  have hle : ∀ y, r (x, y) ≤ rmax := fun y ↦ Finset.le_sup' (fun y ↦ r (x, y)) (Finset.mem_univ y)
  set ps := ∑ y ∈ Finset.univ.filter (fun y ↦ r (x, y) = rmax), (πref x y).toReal with hps
  have hps0 : 0 < ps := by
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun y ↦ r (x, y)
    exact lt_of_lt_of_le (hppos y) (Finset.single_le_sum (fun i _ ↦ (hppos i).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy.symm⟩))
  obtain ⟨y0, hy0⟩ : ∃ y0, r (x, y0) ≠ rmax := by
    obtain ⟨y, y', h⟩ := hr
    by_contra hc
    simp only [ne_eq, not_exists, not_not] at hc
    exact h ((hc y).trans (hc y').symm)
  have hps1 : ps < 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ r (x, y) = rmax)
      (fun y ↦ (πref x y).toReal)
    rw [sum_toReal_eq_one, ← hps] at h1
    have h2 := Finset.single_le_sum (fun i _ ↦ (hppos i).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ y0, hy0⟩ :
        y0 ∈ Finset.univ.filter fun y ↦ ¬ r (x, y) = rmax)
    linarith [hppos y0]
  have hκ : 0 < κ := neg_pos.2 (log_neg hps0 hps1)
  have hid : ∀ {s : ℝ}, 0 ≤ s → ∀ δ : PMF Y,
      s * ∑ y, (δ y).toReal * r (x, y) - (klDiv δ.toMeasure (πref x).toMeasure).toReal =
        Real.log (partitionFunction r πref s⁻¹ x) -
          (klDiv δ.toMeasure (optimalPolicy r πref s⁻¹ x).toMeasure).toReal :=
    fun hs δ ↦ identity r πref x hp hs δ
  have hself : ∀ s, (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure
      (optimalPolicy r πref s⁻¹ x).toMeasure).toReal = 0 := by simp [klDiv_self]
  -- `KL(q_s ‖ p)` is strictly increasing on `[0, ∞)`.
  have hmono : ∀ s t, 0 ≤ s → s < t →
      (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal <
        (klDiv (optimalPolicy r πref t⁻¹ x).toMeasure (πref x).toMeasure).toReal := by
    intro s t hs hst
    have ht : 0 ≤ t := hs.trans hst.le
    have E1 := hid hs (optimalPolicy r πref t⁻¹ x)
    have E2 := hid hs (optimalPolicy r πref s⁻¹ x)
    have E3 := hid ht (optimalPolicy r πref s⁻¹ x)
    have E4 := hid ht (optimalPolicy r πref t⁻¹ x)
    rw [hself] at E2 E4
    have hD1 : 0 < (klDiv (optimalPolicy r πref t⁻¹ x).toMeasure
        (optimalPolicy r πref s⁻¹ x).toMeasure).toReal := by
      refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ hst.ne' ?_
      exact eq_of_optimalPolicy_inv_eq r πref x hp hr
        (eq_of_toReal_klDiv_eq_zero (hpq s) h.symm)
    have hD2 : 0 ≤ (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure
        (optimalPolicy r πref t⁻¹ x).toMeasure).toReal := ENNReal.toReal_nonneg
    have hm : 0 ≤ ∑ y, (optimalPolicy r πref t⁻¹ x y).toReal * r (x, y) -
        ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) := by
      have h1 : (t - s) * (∑ y, (optimalPolicy r πref t⁻¹ x y).toReal * r (x, y) -
          ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y)) =
          (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure
            (optimalPolicy r πref t⁻¹ x).toMeasure).toReal +
          (klDiv (optimalPolicy r πref t⁻¹ x).toMeasure
            (optimalPolicy r πref s⁻¹ x).toMeasure).toReal := by linarith
      exact nonneg_of_mul_nonneg_right (h1 ▸ by linarith) (sub_pos.2 hst)
    nlinarith
  -- The conditional distribution given the largest reward has divergence `κ` from `p`.
  have hnn : ∀ y, 0 ≤ (if r (x, y) = rmax then (πref x y).toReal / ps else 0) := fun y ↦ by
    split_ifs
    · exact div_nonneg (hppos y).le hps0.le
    · exact le_rfl
  obtain ⟨qs, hqs⟩ : ∃ μ : PMF Y, ∀ y, (μ y).toReal =
      if r (x, y) = rmax then (πref x y).toReal / ps else 0 := by
    refine ⟨PMF.ofFintype (fun y ↦ ENNReal.ofReal
      (if r (x, y) = rmax then (πref x y).toReal / ps else 0)) ?_, fun y ↦ ?_⟩
    · rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, ← Finset.sum_filter,
        ← Finset.sum_div, ← hps, div_self hps0.ne', ENNReal.ofReal_one]
    · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn y)]
  have hKqs : (klDiv qs.toMeasure (πref x).toMeasure).toReal = κ := by
    rw [toReal_klDiv_toMeasure fun y h ↦ absurd h (hp y)]
    have hterm : ∀ y, (qs y).toReal * Real.log ((qs y).toReal / (πref x y).toReal) =
        if r (x, y) = rmax then (πref x y).toReal / ps * -Real.log ps else 0 := by
      intro y
      rw [hqs]
      split_ifs
      · congr 1
        rw [div_div, mul_comm, ← div_div, div_self (hppos y).ne', one_div, log_inv]
      · simp
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter, ← Finset.sum_mul,
      ← Finset.sum_div, ← hps, div_self hps0.ne', one_mul]
  have hvqs : ∑ y, (qs y).toReal * r (x, y) = rmax := by
    have hterm : ∀ y, (qs y).toReal * r (x, y) =
        if r (x, y) = rmax then (πref x y).toReal / ps * rmax else 0 := by
      intro y
      rw [hqs]
      split_ifs with h
      · rw [h]
      · simp
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter, ← Finset.sum_mul,
      ← Finset.sum_div, ← hps, div_self hps0.ne', one_mul]
  -- `KL(q_s ‖ p) < κ`, from the identity for that distribution and for `q_s`.
  have hlt : ∀ s, 0 ≤ s →
      (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal < κ := by
    intro s hs
    have h1 := hid hs qs
    have h2 := hid hs (optimalPolicy r πref s⁻¹ x)
    rw [hself] at h2
    rw [hKqs, hvqs] at h1
    have hD : 0 < (klDiv qs.toMeasure (optimalPolicy r πref s⁻¹ x).toMeasure).toReal := by
      refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ hpq s y0 ?_
      have h0 := hqs y0
      rw [eq_of_toReal_klDiv_eq_zero (hpq s) h.symm, ite_eq_right_of_eq_false _ _ (eq_false hy0),
        ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (PMF.apply_ne_top _ _)
    have hE : ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) ≤ rmax := by
      calc _ ≤ ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * rmax :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hle y) ENNReal.toReal_nonneg
        _ = rmax := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hE hs]
  refine ⟨hκ, ⟨fun s t hs hst ↦ ?_, fun s hs ↦ ?_, ?_⟩, ?_, ?_⟩
  · exact (ENNReal.toReal_lt_toReal (klDiv_ne_top_of_ne_zero hp _)
      (klDiv_ne_top_of_ne_zero hp _)).1 (hmono s t hs hst)
  · exact (ENNReal.lt_ofReal_iff_toReal_lt (klDiv_ne_top_of_ne_zero hp _)).2 (hlt s hs)
  -- Item 2: a budget below `κ` is attained by exactly one inverse temperature.
  · intro ε hε hεκ
    obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ y, r (x, y) < rmax → r (x, y) ≤ rmax - g := by
      by_cases hS : (Finset.univ.filter fun y ↦ r (x, y) < rmax).Nonempty
      · refine ⟨(Finset.univ.filter fun y ↦ r (x, y) < rmax).inf' hS fun y ↦ rmax - r (x, y),
          (Finset.lt_inf'_iff hS).2 fun y hy ↦ sub_pos.2 (Finset.mem_filter.1 hy).2,
          fun y hy ↦ ?_⟩
        have := Finset.inf'_le (fun y ↦ rmax - r (x, y))
          (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩ :
            y ∈ Finset.univ.filter fun y ↦ r (x, y) < rmax)
        linarith
      · exact ⟨1, one_pos, fun y hy ↦ absurd ⟨y, (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩ :
          y ∈ Finset.univ.filter fun y ↦ r (x, y) < rmax)⟩ hS⟩
    have hlim : Tendsto (fun s ↦ -Real.log (ps + exp (-(g * s))) - 2 / (s * g * ps)) atTop
        (𝓝 κ) := by
      have h1 : Tendsto (fun s : ℝ ↦ exp (-(g * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg)
      have h2 : Tendsto (fun s : ℝ ↦ -Real.log (ps + exp (-(g * s)))) atTop (𝓝 κ) := by
        have h3 : Tendsto (fun s : ℝ ↦ ps + exp (-(g * s))) atTop (𝓝 ps) := by
          simpa using tendsto_const_nhds.add h1
        exact ((continuousAt_log hps0.ne').tendsto.comp h3).neg
      have h4 : Tendsto (fun s : ℝ ↦ 2 / (s * g * ps)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_id.atTop_mul_const hg).atTop_mul_const hps0)
      simpa using h2.sub h4
    obtain ⟨T, hTε, hT0⟩ := ((hlim.eventually (lt_mem_nhds hεκ)).and
      (eventually_gt_atTop 0)).exists
    have hKT := hTε.trans_le (le_toReal_klDiv r πref x hp hg hle hgap hps hps0 hT0)
    -- The closed form `KL(q_s ‖ p) = s E_{q_s}[r] - log Z(s)` is continuous in `s`.
    let Zf : ℝ → ℝ := fun s ↦ ∑ y, (πref x y).toReal * exp (r (x, y) * s)
    let F : ℝ → ℝ := fun s ↦
      s * ∑ y, (πref x y).toReal * exp (r (x, y) * s) / Zf s * r (x, y) - Real.log (Zf s)
    have hZf : ∀ s, 0 < Zf s := fun s ↦ by
      have h := partitionFunction_pos r πref s⁻¹ x
      rwa [partitionFunction_inv] at h
    have hZc : Continuous Zf := continuous_finsetSum _ fun y _ ↦
      continuous_const.mul (continuous_const.mul continuous_id).rexp
    have hFc : Continuous F := (continuous_id.mul (continuous_finsetSum _ fun y _ ↦
      ((continuous_const.mul (continuous_const.mul continuous_id).rexp).div hZc
        fun s ↦ (hZf s).ne').mul continuous_const)).sub (hZc.log fun s ↦ (hZf s).ne')
    have hKF : ∀ s, 0 ≤ s →
        (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal = F s := by
      intro s hs
      have h := hid hs (optimalPolicy r πref s⁻¹ x)
      rw [hself, sub_zero] at h
      simp only [optimalPolicy_inv_toReal, partitionFunction_inv] at h
      simp only [F, Zf]
      linarith
    have hF0 : F 0 = 0 := by simp [F, Zf, sum_toReal_eq_one]
    obtain ⟨s, ⟨hs0, -⟩, hFs⟩ := intermediate_value_Icc hT0.le hFc.continuousOn
      ⟨hF0 ▸ hε, (hKF T hT0.le) ▸ hKT.le⟩
    have hKs : (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal = ε := by
      rw [hKF s hs0, hFs]
    refine ⟨s, ⟨hs0, ?_⟩, fun t ⟨ht0, htK⟩ ↦ ?_⟩
    · change klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure = ENNReal.ofReal ε
      rw [← ENNReal.ofReal_toReal (klDiv_ne_top_of_ne_zero hp _), hKs]
    · have hKt : (klDiv (optimalPolicy r πref t⁻¹ x).toMeasure (πref x).toMeasure).toReal = ε := by
        change klDiv (optimalPolicy r πref t⁻¹ x).toMeasure (πref x).toMeasure = _ at htK
        rw [htK, ENNReal.toReal_ofReal hε]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd (hmono t s ht0 h) (by rw [hKt, hKs]; exact lt_irrefl ε)
      · exact absurd (hmono s t hs0 h) (by rw [hKt, hKs]; exact lt_irrefl ε)
  -- Item 3: the tilted policy is the unique maximizer.
  · intro s ε hs hε hKL
    change klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure = _ at hKL
    have hKs : (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure (πref x).toMeasure).toReal = ε := by
      rw [hKL, ENNReal.toReal_ofReal hε]
    have hfeas : ∀ δ : PMF Y, klDiv δ.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal ε →
        s * (∑ y, (δ y).toReal * r (x, y) -
          ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y)) ≤
        -(klDiv δ.toMeasure (optimalPolicy r πref s⁻¹ x).toMeasure).toReal := by
      intro δ hδ
      have h1 := hid hs δ
      have h2 := hid hs (optimalPolicy r πref s⁻¹ x)
      rw [hself, hKs] at h2
      have h3 := ENNReal.toReal_le_of_le_ofReal hε hδ
      rw [mul_sub]
      linarith
    rcases hs.eq_or_lt with rfl | hspos
    · have hq0 := optimalPolicy_inv_zero r πref x
      have hε0 : ε = 0 := by rw [← hKs, hq0, klDiv_self]; simp
      have hfe : ∀ δ : PMF Y, klDiv δ.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal ε →
          δ = optimalPolicy r πref 0⁻¹ x := by
        intro δ hδ
        rw [hε0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hδ
        rw [hq0]
        exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 hδ)
      refine ⟨⟨⟨optimalPolicy r πref 0⁻¹ x, hKL.le, rfl⟩, ?_⟩, fun δ hδ _ ↦ hfe δ hδ,
        fun h ↦ absurd hε0 h.ne'⟩
      rintro _ ⟨δ, hδ, rfl⟩
      exact (congrArg value (hfe δ hδ)).le
    · refine ⟨⟨⟨optimalPolicy r πref s⁻¹ x, hKL.le, rfl⟩, ?_⟩, ?_, fun hεpos ↦ ⟨⟨s, hspos, ?_⟩, ?_⟩⟩
      · rintro _ ⟨δ, hδ, rfl⟩
        have h1 := hfeas δ hδ
        have h2 : 0 ≤ (klDiv δ.toMeasure (optimalPolicy r πref s⁻¹ x).toMeasure).toReal :=
          ENNReal.toReal_nonneg
        have h3 : ∑ y, (δ y).toReal * r (x, y) -
            ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) hspos
        exact sub_nonpos.1 h3
      · intro δ hδ heq
        have h1 := hfeas δ hδ
        change ∑ y, (δ y).toReal * r (x, y) =
          ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) at heq
        rw [heq, sub_self, mul_zero] at h1
        exact eq_of_toReal_klDiv_eq_zero (hpq s) (le_antisymm (by linarith) ENNReal.toReal_nonneg)
      · have h2 := hid hs (optimalPolicy r πref s⁻¹ x)
        rw [hself, hKs] at h2
        change (ε + Real.log (partitionFunction r πref s⁻¹ x)) / s =
          ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y)
        rw [div_eq_iff hspos.ne']
        linarith
      · rintro _ ⟨t, ht, rfl⟩
        have ht0 : 0 < t := ht
        have h3 := hid ht0.le (optimalPolicy r πref s⁻¹ x)
        rw [hKs] at h3
        have hD : 0 ≤ (klDiv (optimalPolicy r πref s⁻¹ x).toMeasure
          (optimalPolicy r πref t⁻¹ x).toMeasure).toReal := ENNReal.toReal_nonneg
        change ∑ y, (optimalPolicy r πref s⁻¹ x y).toReal * r (x, y) ≤
          (ε + Real.log (partitionFunction r πref t⁻¹ x)) / t
        rw [le_div_iff₀ ht0]
        linarith
  -- Item 4: a large budget reaches the largest reward.
  · intro ε hε
    refine ⟨⟨qs, ?_, hvqs⟩, ?_⟩
    · change klDiv qs.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal ε
      rw [← ENNReal.ofReal_toReal (klDiv_ne_top_of_ne_zero hp _), hKqs]
      exact ENNReal.ofReal_le_ofReal hε
    · rintro _ ⟨δ, -, rfl⟩
      calc ∑ y, (δ y).toReal * r (x, y) ≤ ∑ y, (δ y).toReal * rmax :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hle y) ENNReal.toReal_nonneg
        _ = rmax := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

end Cslib.MachineLearning.KLRegularizedReward
