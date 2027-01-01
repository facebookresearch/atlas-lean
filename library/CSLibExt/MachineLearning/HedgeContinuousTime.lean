/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Exponential weights in continuous time have regret at most log n over the rate

Finitely many experts suffer losses $\ell_i(t)$ at every time $t \ge 0$, continuous in $t$. The
cumulative loss of expert $i$ is $L_i(t) = \int_0^t \ell_i$, and exponential weights with rate
$\eta$ put on expert $i$ at time $t$ the weight
$x_i(t) = e^{-\eta L_i(t)} / \sum_j e^{-\eta L_j(t)}$. The learner's loss up to time $T$ is
$\int_0^T \sum_i x_i \ell_i$, and its regret against expert $i$ is this loss minus $L_i(T)$.

For $n$ experts with losses continuous on $[0, T]$, $T \ge 0$, and every real $\eta \ne 0$, the
learner's loss is exactly $\log(n / \sum_j e^{-\eta L_j(T)}) / \eta$. So for $\eta > 0$ the regret
against every expert is at most $\log n / \eta$, whatever the size and the sign of the losses and
whatever $T \ge 0$. With one perfect expert among $n + 1$ and the others losing $1$ at every
time, the
regret is $\log((n + 1)/(1 + n e^{-\eta T})) / \eta$, and for $\eta > 0$ it tends to
$\log(n + 1) / \eta$ as $T \to \infty$: the bound is attained in the limit. For comparison,
`algLoss_le_hoeffding` (`HedgeHoeffding`) bounds the regret of Hedge in rounds, for losses in
$[0, 1]$, by $\log n / \eta + \eta T / 8$.

* `cumLoss`, `weight`: the cumulative losses and the exponential weights.
* `integral_algLoss_eq`: the exact loss of the learner, for every $\eta \ne 0$.
* `regret_le`: for $\eta > 0$, the regret against every expert is at most $\log n / \eta$.
* `regret_perfect`, `tendsto_regret_perfect`: one perfect expert among $n + 1$, exact for every
  $\eta \ne 0$ and the limit $\log(n + 1) / \eta$ for $\eta > 0$.

**Reading.** With the rate $\log 3$ and a perfect expert against one that loses $1$ at every time,
the regret over $[0, 1]$ is $\log(3/2) / \log 3$; with the rate $1$ it tends to $\log 2$ as the
horizon grows.
-/

@[expose] public section

namespace Cslib.MachineLearning.HedgeContinuousTime

open Finset Real Filter Topology

variable {ι : Type*} {η T : ℝ} {ℓ : ι → ℝ → ℝ}

/-- **Cumulative loss of an expert.** For losses $\ell_i(t)$ of the experts $i$ at the times
$t \in \mathbb{R}$, the cumulative loss of expert $i$ at time $t$ is the interval integral
$L_i(t) = \int_0^t \ell_i(s)\,ds$, which Lean sets to $0$ when $\ell_i$ is not integrable on the
interval.

Source: introduced here as notation. -/
noncomputable def cumLoss (ℓ : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ℓ i s

/-- **Exponential weights in continuous time.** For a finite set of experts, a real rate $\eta$ and
losses $\ell_i$, the weight of expert $i$ at time $t$ is
$x_i(t) = e^{-\eta L_i(t)} / \sum_j e^{-\eta L_j(t)}$, with $L_i$ the cumulative loss.

Source: in substance, S. Sorin, Mathematical Programming 116 (2009). -/
noncomputable def weight [Fintype ι] (η : ℝ) (ℓ : ι → ℝ → ℝ) (t : ℝ) (i : ι) : ℝ :=
  exp (-(η * cumLoss ℓ i t)) / ∑ j, exp (-(η * cumLoss ℓ j t))

-- The cumulative losses start at zero.
private theorem cumLoss_zero (ℓ : ι → ℝ → ℝ) (i : ι) : cumLoss ℓ i 0 = 0 := by
  simp [cumLoss]

-- The cumulative losses are continuous on `[0, T]`.
private theorem continuousOn_cumLoss (hT : 0 ≤ T) (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T))
    (i : ι) : ContinuousOn (cumLoss ℓ i) (Set.Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
    ((hℓ i).integrableOn_Icc (μ := MeasureTheory.volume) |>.mono_set (by
      rw [Set.uIcc_of_le hT]))
  rw [Set.uIcc_of_le hT] at h
  exact h

-- Inside `(0, T)` the cumulative loss of an expert has its loss as derivative.
private theorem hasDerivAt_cumLoss (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T))
    (i : ι) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) : HasDerivAt (cumLoss ℓ i) (ℓ i t) t := by
  have hcont : ContinuousOn (ℓ i) (Set.Ioo 0 T) := (hℓ i).mono Set.Ioo_subset_Icc_self
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((hℓ i).continuousAt (Icc_mem_nhds ht.1 ht.2))
  exact ((hℓ i).mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le

-- The potential `-(1/η) log Σ_j e^{-η L_j}` has the mean loss as derivative inside `(0, T)`.
private theorem hasDerivAt_potential [Fintype ι] [Nonempty ι] (hη : η ≠ 0)
    (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun u => -(log (∑ j, exp (-(η * cumLoss ℓ j u))) / η))
      (∑ i, weight η ℓ t i * ℓ i t) t := by
  have hS : 0 < ∑ j, exp (-(η * cumLoss ℓ j t)) :=
    sum_pos (fun j _ => exp_pos _) univ_nonempty
  have hd : HasDerivAt (fun u => ∑ j, exp (-(η * cumLoss ℓ j u)))
      (∑ j, exp (-(η * cumLoss ℓ j t)) * -(η * ℓ j t)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((hasDerivAt_cumLoss hℓ j ht).const_mul η).neg.exp
  convert ((hd.log hS.ne').div_const η).neg using 1
  have key : ∑ j, exp (-(η * cumLoss ℓ j t)) * -(η * ℓ j t) =
      -η * ∑ j, exp (-(η * cumLoss ℓ j t)) * ℓ j t := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [key]
  simp only [weight, div_mul_eq_mul_div, ← sum_div]
  field_simp

-- The sum of the exponential weights is continuous on `[0, T]`.
private theorem continuousOn_total [Fintype ι] (hT : 0 ≤ T)
    (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T)) :
    ContinuousOn (fun u => ∑ j, exp (-(η * cumLoss ℓ j u))) (Set.Icc 0 T) :=
  continuousOn_finsetSum _ fun j _ => Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul (continuousOn_cumLoss hT hℓ j)).neg)

/-- **For finitely many experts with losses continuous on $[0, T]$, $T \ge 0$, and every real rate
$\eta \ne 0$, the loss of exponential weights in continuous time up to $T$ is
$\log(n / \sum_j e^{-\eta L_j(T)}) / \eta$.** Here $n$ is the number of experts, $L_j$ the
cumulative losses and $x_j$ the exponential weights, and the loss of the learner is
$\int_0^T \sum_j x_j(t) \ell_j(t)\,dt$. With no expert both sides are $0$, since $\log 0 = 0$ in
Lean.

Source: in substance, S. Sorin, Mathematical Programming 116 (2009). -/
theorem integral_algLoss_eq [Fintype ι] (hη : η ≠ 0) (hT : 0 ≤ T)
    (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, ∑ i, weight η ℓ t i * ℓ i t =
      log (Fintype.card ι / ∑ j, exp (-(η * cumLoss ℓ j T))) / η := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero]
  have hS : ∀ u, 0 < ∑ j, exp (-(η * cumLoss ℓ j u)) :=
    fun u => sum_pos (fun j _ => exp_pos _) univ_nonempty
  have hF : ContinuousOn (fun u => -(log (∑ j, exp (-(η * cumLoss ℓ j u))) / η))
      (Set.Icc 0 T) :=
    ((continuousOn_total hT hℓ).log fun u _ => (hS u).ne').div_const η |>.neg
  have hint :
      IntervalIntegrable (fun t => ∑ i, weight η ℓ t i * ℓ i t) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_ (hℓ i)
    exact (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (continuousOn_cumLoss hT hℓ i)).neg)).div
        (continuousOn_total hT hℓ) fun u _ => (hS u).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF
    (fun t ht => hasDerivAt_potential hη hℓ ht) hint]
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [cumLoss_zero, mul_zero, neg_zero, exp_zero, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  rw [log_div hcard.ne' (hS T).ne']
  ring

/-- **For finitely many experts with losses continuous on $[0, T]$, $T \ge 0$, and a rate
$\eta > 0$, the regret of exponential weights in continuous time against every expert is at most
$\log n / \eta$.** Here $n$ is the number of experts: the loss $\int_0^T \sum_j x_j \ell_j$ of the
learner minus the cumulative loss $L_i(T)$ of expert $i$ is at most $\log n / \eta$, for losses of
every size and sign.

Source: in substance, S. Sorin, Mathematical Programming 116 (2009); J. Kwon and P. Mertikopoulos,
Journal of Dynamics and Games 4 (2017). -/
theorem regret_le [Fintype ι] (hη : 0 < η) (hT : 0 ≤ T) (hℓ : ∀ i, ContinuousOn (ℓ i) (Set.Icc 0 T))
    (i : ι) :
    (∫ t in (0 : ℝ)..T, ∑ j, weight η ℓ t j * ℓ j t) - cumLoss ℓ i T ≤
      log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  have hS : 0 < ∑ j, exp (-(η * cumLoss ℓ j T)) := sum_pos (fun j _ => exp_pos _) univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [integral_algLoss_eq hη.ne' hT hℓ, log_div hcard.ne' hS.ne']
  have hle : exp (-(η * cumLoss ℓ i T)) ≤ ∑ j, exp (-(η * cumLoss ℓ j T)) :=
    single_le_sum (f := fun j => exp (-(η * cumLoss ℓ j T))) (fun j _ => (exp_pos _).le)
      (mem_univ i)
  have hlog := Real.log_le_log (exp_pos _) hle
  rw [Real.log_exp] at hlog
  have hL : -log (∑ j, exp (-(η * cumLoss ℓ j T))) / η ≤ cumLoss ℓ i T := by
    rw [div_le_iff₀ hη]; linarith
  calc (log (Fintype.card ι) - log (∑ j, exp (-(η * cumLoss ℓ j T)))) / η - cumLoss ℓ i T
      = log (Fintype.card ι) / η +
          (-log (∑ j, exp (-(η * cumLoss ℓ j T))) / η - cumLoss ℓ i T) := by ring
    _ ≤ log (Fintype.card ι) / η := by linarith

/-- **For one perfect expert among $n + 1$, the others losing $1$ at every time, every real rate
$\eta \ne 0$ and $T \ge 0$, the regret of exponential weights in continuous time against the perfect
expert up to $T$ is $\log((n + 1)/(1 + n e^{-\eta T})) / \eta$.** Expert $0$ loses $0$ and every
other expert loses $1$ at every time.

Source: derived here. -/
theorem regret_perfect (hη : η ≠ 0) (hT : 0 ≤ T) (n : ℕ) :
    let ℓ : Fin (n + 1) → ℝ → ℝ := fun j _ => if j = 0 then 0 else 1
    (∫ t in (0 : ℝ)..T, ∑ j, weight η ℓ t j * ℓ j t) - cumLoss ℓ 0 T =
      log ((n + 1) / (1 + n * exp (-(η * T)))) / η := by
  intro ℓ
  have hc : ∀ j, cumLoss ℓ j T = if j = 0 then 0 else T := by
    intro j
    by_cases hj : j = 0 <;> simp [cumLoss, ℓ, hj]
  have hsum : ∑ j, exp (-(η * cumLoss ℓ j T)) = 1 + n * exp (-(η * T)) := by
    rw [Fin.sum_univ_succ]
    simp [hc, Fin.succ_ne_zero]
  rw [integral_algLoss_eq hη hT (fun j => continuousOn_const), hsum, hc 0]
  simp

/-- **For one perfect expert among $n + 1$, the others losing $1$ at every time, and a rate
$\eta > 0$, the regret of exponential weights in continuous time against the perfect expert up to
$T$ tends to $\log(n + 1) / \eta$ as $T \to \infty$.** So the bound $\log n / \eta$ for $n$ experts
is attained in the limit, with $n + 1$ in place of $n$.

Source: derived here. -/
theorem tendsto_regret_perfect (hη : 0 < η) (n : ℕ) :
    let ℓ : Fin (n + 1) → ℝ → ℝ := fun j _ => if j = 0 then 0 else 1
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, ∑ j, weight η ℓ t j * ℓ j t) - cumLoss ℓ 0 T) atTop
      (𝓝 (log (n + 1) / η)) := by
  intro ℓ
  have he : Tendsto (fun T => exp (-(η * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
  have hg : ContinuousAt (fun e : ℝ => log ((n + 1) / (1 + n * e)) / η) 0 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      continuousAt_id)) (by simp)).log (by
        simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, id_eq, mul_zero, add_zero, div_one,
          ne_eq]; positivity)).div_const η
  have hlim := hg.tendsto.comp he
  simp only [mul_zero, add_zero, div_one, Function.comp_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact (regret_perfect hη.ne' hT n).symm

end Cslib.MachineLearning.HedgeContinuousTime
