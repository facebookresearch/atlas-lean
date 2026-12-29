/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import CSLibExt.MachineLearning.Variational.MeanField
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The KL-regularized pass@k optimum

A model is trained so that at least one of $k$ independent attempts is right (pass@$k$), with a
penalty $\beta$ times its relative entropy from a reference. What is the best policy, and is it
better or worse at a single attempt than the best policy for one attempt?

The best policy keeps the relative weights of the reference among the right answers and among the
wrong ones. For $k \ge 1$ its success $p_k$ is the only solution in $(0, 1)$ of
$k(1 - p)^{k-1} = \beta(\log\frac{p}{1-p} - \log\frac{r}{1-r})$, with $r$ the success of the
reference, and it lies above $r$. For one attempt it is
$q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$. The best policy for $k$ attempts is worse at a single
attempt than the best policy for one attempt, $p_k < q_1$, exactly when $k(1 - q_1)^{k-1} < 1$. As
$k \to \infty$, $p_k \to r$; as $\beta \to 0$ with $k \ge 1$ fixed, $p_k \to 1$.

**Setting.** A finite set $Y$ of answers, the right ones $C$, a reference law with positive weights
and success $0 < r < 1$, $\beta > 0$; policies are laws $\delta$ on $Y$, with the objective
$\mathrm{pass@}k(\delta(C)) - \beta\,\mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}})$.

* `passAtKObjective`: the objective.
* `existsUnique_root`: the equation of the best success has one solution in $(0, 1)$ for $k \ge 1$,
  above $r$.
* `isGreatest_passAtKObjective`: the reweighted reference is the best policy, and the only one.
* `root_one`: the solution $q_1$ for one attempt.
* `root_lt_iff`: $p_k < q_1$ exactly when $k(1 - q_1)^{k-1} < 1$, and $p_k = q_1$ exactly when
  $k(1 - q_1)^{k-1} = 1$.
* `tendsto_root_atTop`, `tendsto_root_nhdsGT_zero`: $p_k \to r$ as $k \to \infty$, and $p_k \to 1$
  as $\beta \to 0$.

**Example.** With $r = 1/5$ and $\beta = 1/2$, $q_1 = e^2/(e^2 + 4)$ and
$2(1 - q_1) = 8/(e^2 + 4) < 1$, so the best success for two attempts is below $q_1$ (see the tests).

## References

* Y. Tang, K. Zheng, G. Synnaeve and R. Munos, *Optimizing language models for inference time
  objectives using reinforcement learning*, arXiv:2503.19595 (2025).
* M. Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374 (2021).
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information
  Processing Systems (NeurIPS), 2023.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Cslib.MachineLearning.VerifiableRewards.RegularizedPassAtK

open Cslib.MachineLearning.VerifiableRewards Cslib.MachineLearning.Variational
open MathlibExt.Probability.FiniteDist

variable {Y : Type*} [Fintype Y]

/-- **The KL-regularized pass@k objective.** Let $Y$ be a finite set of answers, $C \subseteq Y$ the
set of right answers, $k \ge 0$ an integer, $\pi_{\mathrm{ref}} : Y \to \mathbb{R}$ a reference,
$\beta$ a real number and $\delta : Y \to \mathbb{R}$. The objective is $$J(\delta) =
\mathrm{pass@}k\bigl(\delta(C)\bigr) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}),$$ with
$\delta(C) = \sum_{y \in C} \delta(y)$, $\mathrm{pass@}k(q) = 1 - (1 - q)^k$ and
$\mathrm{KL}(\delta \,\|\, \pi) = \sum_{y} \delta(y)(\log \delta(y) - \log \pi(y))$, with
$\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$. For a law $\delta$ and a reference law with
positive weights, $\mathrm{pass@}k(\delta(C))$ is the probability that at least one of $k$
independent answers drawn from $\delta$ is right and $\mathrm{KL}$ is the relative entropy of
$\delta$ from $\pi_{\mathrm{ref}}$; for other functions $J(\delta)$ is only the number above.

Source: introduced here as notation; in substance, pass@$k$ as a training objective is that of Y.
Tang, K. Zheng, G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives
using reinforcement learning*, arXiv:2503.19595 (2025), and pass@$k$ that of M. Chen et al.,
*Evaluating large language models trained on code*, arXiv:2107.03374 (2021). -/
noncomputable def passAtKObjective (k : ℕ) (C : Finset Y) (πref : Y → ℝ) (β : ℝ)
    (δ : Y → ℝ) : ℝ :=
  passAtK k (∑ y ∈ C, δ y) - β * kl δ πref

/-! ### The root equation -/

-- The gap of the root equation.
private noncomputable def gap (k : ℕ) (β r p : ℝ) : ℝ :=
  k * (1 - p) ^ (k - 1) - β * (log (p / (1 - p)) - log (r / (1 - r)))

-- The log-odds increase on (0, 1).
private theorem logit_lt_logit {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    log (a / (1 - a)) < log (b / (1 - b)) := by
  apply log_lt_log (div_pos ha (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

-- The gap decreases strictly on (0, 1).
private theorem gap_strictAntiOn (k : ℕ) {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    StrictAntiOn (gap k β r) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have h1 : (1 - b) ^ (k - 1) ≤ (1 - a) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) _
  have h2 := logit_lt_logit ha.1 hab hb.2
  unfold gap
  have : (k : ℝ) * (1 - b) ^ (k - 1) ≤ k * (1 - a) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  nlinarith

-- The gap is continuous on (0, 1).
private theorem gap_continuousOn (k : ℕ) (β r : ℝ) : ContinuousOn (gap k β r) (Set.Ioo 0 1) := by
  unfold gap
  refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul continuousOn_const
    (ContinuousOn.sub (ContinuousOn.log ?_ ?_) continuousOn_const))
  · exact ContinuousOn.div continuousOn_id (by fun_prop) fun x hx ↦ by
      have := hx.2; linarith
  · intro x hx
    exact (div_pos hx.1 (by linarith [hx.2])).ne'

-- At the success of the reference the gap is positive.
private theorem gap_at_r_pos {k : ℕ} (hk : 1 ≤ k) (β : ℝ) {r : ℝ} (hr1 : r < 1) :
    0 < gap k β r r := by
  unfold gap
  simp only [sub_self, mul_zero, sub_zero]
  exact mul_pos (by exact_mod_cast hk) (pow_pos (by linarith) _)

-- Every root lies above the success of the reference.
private theorem lt_of_gap_eq_zero {k : ℕ} (hk : 1 ≤ k) {β r p : ℝ} (hβ : 0 < β) (hr0 : 0 < r)
    (hr1 : r < 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : gap k β r p = 0) : r < p := by
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hlt | heq
  · have := gap_strictAntiOn k hβ r hp ⟨hr0, hr1⟩ hlt
    linarith [gap_at_r_pos hk β hr1]
  · rw [heq] at h
    linarith [gap_at_r_pos hk β hr1]

/-- **For $k \ge 1$, $\beta > 0$ and $0 < r < 1$, the equation
$k(1 - p)^{k-1} = \beta(\log\frac{p}{1 - p} - \log\frac{r}{1 - r})$ has exactly one solution $p$ in
$(0, 1)$, and $p > r$.** Let $k \ge 1$, $\beta > 0$ and $0 < r < 1$. Then

1. exactly one $p \in (0, 1)$ satisfies
   $k(1 - p)^{k-1} = \beta\Bigl(\log\frac{p}{1 - p} - \log\frac{r}{1 - r}\Bigr)$;
2. every such $p$ satisfies $p > r$.

Source: derived here, with its proof. -/
theorem existsUnique_root {k : ℕ} (hk : 1 ≤ k) {β r : ℝ} (hβ : 0 < β) (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∃! p, p ∈ Set.Ioo (0 : ℝ) 1 ∧
      k * (1 - p) ^ (k - 1) = β * (log (p / (1 - p)) - log (r / (1 - r)))) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      k * (1 - p) ^ (k - 1) = β * (log (p / (1 - p)) - log (r / (1 - r))) → r < p := by
  refine ⟨?_, fun p hp h ↦ lt_of_gap_eq_zero hk hβ hr0 hr1 hp (by unfold gap; linarith)⟩
  -- a point where the gap is negative
  set t := log (r / (1 - r)) + (k + 1) / β with ht
  set q := exp t / (1 + exp t) with hq
  have hq0 : 0 < q := div_pos (exp_pos t) (by positivity)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hqt : log (q / (1 - q)) = t := by
    have : q / (1 - q) = exp t := by
      rw [hq]
      field_simp
      ring
    rw [this, log_exp]
  have hgq : gap k β r q < 0 := by
    unfold gap
    rw [hqt, ht]
    have : (1 - q) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have : (k : ℝ) * (1 - q) ^ (k - 1) ≤ k := by
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    field_simp
    nlinarith
  have hsub : Set.uIcc r q ⊆ Set.Ioo 0 1 :=
    Set.ordConnected_Ioo.uIcc_subset ⟨hr0, hr1⟩ ⟨hq0, hq1⟩
  have hivt := intermediate_value_uIcc ((gap_continuousOn k β r).mono hsub)
  obtain ⟨p, hp, hp0⟩ := hivt (Set.mem_uIcc.mpr (Or.inr ⟨hgq.le, (gap_at_r_pos hk β hr1).le⟩))
  refine ⟨p, ⟨hsub hp, ?_⟩, fun p' ⟨hp', h'⟩ ↦ ?_⟩
  · unfold gap at hp0; linarith
  · have h0 : gap k β r p' = gap k β r p := by unfold gap at hp0 ⊢; linarith
    exact (gap_strictAntiOn k hβ r).injOn hp' (hsub hp) h0

/-! ### The best policy -/

-- One term of the divergence from a positive weight, with its equality case.
private theorem sub_le_mul_log_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * (log a - log b) ∧ (a - b = a * (log a - log b) → a = b) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨by simp only [zero_sub, zero_mul]; linarith, fun h ↦ ?_⟩
    simp only [zero_sub, zero_mul] at h
    linarith
  · have hl : log a - log b = -log (b / a) := by
      rw [log_div hb.ne' hpos.ne']; ring
    have key := log_le_sub_one_of_pos (div_pos hb hpos)
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hl]
      have : a * (b / a - 1) = b - a := by field_simp
      nlinarith
    · by_contra hne
      have hne' : b / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hpos.ne').mp h1).symm
      have strict := log_lt_sub_one_of_pos (div_pos hb hpos) hne'
      rw [hl] at h
      have : a * (b / a - 1) = b - a := by field_simp
      nlinarith

-- The tangent line of the convex function x ↦ x ^ k at a positive point.
private theorem pow_tangent (k : ℕ) {x x₀ : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) :
    x₀ ^ k + k * x₀ ^ (k - 1) * (x - x₀) ≤ x ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := one_add_mul_le_pow (a := x / x₀ - 1) (by
    have : 0 ≤ x / x₀ := div_nonneg hx hx₀.le
    linarith) k
  have hx' : 1 + (x / x₀ - 1) = x / x₀ := by ring
  rw [hx', div_pow] at h
  have hpow : x₀ ^ k = x₀ * x₀ ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hpos : 0 < x₀ ^ k := pow_pos hx₀ k
  rw [le_div_iff₀ hpos] at h
  have : (1 + k * (x / x₀ - 1)) * x₀ ^ k = x₀ ^ k + k * x₀ ^ (k - 1) * (x - x₀) := by
    rw [hpow]; field_simp
  linarith

/-- **For a reference law with positive weights and success $0 < r < 1$ and a penalty $\beta > 0$,
the best policy for pass@$k$ with a KL penalty is the reference reweighted to success $p$ on the
right answers and $1 - p$ on the wrong ones, with $p \in (0, 1)$ a solution of
$k(1 - p)^{k-1} = \beta(\log\frac{p}{1 - p} - \log\frac{r}{1 - r})$.** Let $Y$ be a finite set of
answers, $C \subseteq Y$ the right ones, $\pi_{\mathrm{ref}}$ a law on $Y$ with
$\pi_{\mathrm{ref}}(y) > 0$ for every $y$, $r = \pi_{\mathrm{ref}}(C)$ with $0 < r < 1$, $\beta > 0$
and $k \ge 0$. Let $p \in (0, 1)$ satisfy
$k(1 - p)^{k-1} = \beta\Bigl(\log\frac{p}{1 - p} - \log\frac{r}{1 - r}\Bigr)$, and let
$\delta_p(y) = p\, \pi_{\mathrm{ref}}(y)/r$ for $y \in C$ and
$\delta_p(y) = (1 - p)\, \pi_{\mathrm{ref}}(y)/(1 - r)$ otherwise. Then

1. $\delta_p$ is a law on $Y$ with $\delta_p(C) = p$;
2. among all laws $\delta$ on $Y$, $\delta_p$ has the largest value of
   $J(\delta) = \mathrm{pass@}k(\delta(C)) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}})$;
3. it is the only law with this value.

Source: for $k = 1$, in substance the optimum of the KL-regularized reward for a reward of $0$ or
$1$, the reference reweighted by $e^{1/\beta}$ on the right answers, in R. Rafailov, A. Sharma, E.
Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model
is Secretly a Reward Model*, Advances in Neural Information Processing Systems (NeurIPS), 2023.
Derived here: the form for every $k$, with its proof. -/
theorem isGreatest_passAtKObjective [DecidableEq Y] {k : ℕ} {β r p : ℝ} (hβ : 0 < β)
    {C : Finset Y} {πref : Y → ℝ} (hpos : ∀ y, 0 < πref y) (hsum : ∑ y, πref y = 1)
    (hr : ∑ y ∈ C, πref y = r) (hr0 : 0 < r) (hr1 : r < 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : k * (1 - p) ^ (k - 1) = β * (log (p / (1 - p)) - log (r / (1 - r)))) :
    IsDist (fun y ↦ if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r)) ∧
    ∑ y ∈ C, (if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r)) = p ∧
    IsGreatest (passAtKObjective k C πref β '' {δ | IsDist δ})
      (passAtKObjective k C πref β
        (fun y ↦ if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r))) ∧
    ∀ δ, IsDist δ → passAtKObjective k C πref β δ = passAtKObjective k C πref β
        (fun y ↦ if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r)) →
      δ = fun y ↦ if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r) := by
  set δp : Y → ℝ := fun y ↦ if y ∈ C then p * πref y / r else (1 - p) * πref y / (1 - r)
    with hδp
  have h1r : 0 < 1 - r := by linarith
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hcompl : ∑ y ∈ Cᶜ, πref y = 1 - r := by
    rw [← hsum, ← sum_add_sum_compl C πref, hr]; ring
  -- the reweighted reference is positive and of mass p on the right answers
  have hδpos : ∀ y, 0 < δp y := fun y ↦ by
    simp only [hδp]
    split_ifs
    · exact div_pos (mul_pos hp.1 (hpos y)) hr0
    · exact div_pos (mul_pos h1p (hpos y)) h1r
  have hδC : ∑ y ∈ C, δp y = p := by
    rw [sum_congr rfl fun y hy ↦ (by simp only [hδp, hy, ite_true]; ring :
      δp y = p / r * πref y), ← mul_sum, hr]
    field_simp
  have hδCc : ∑ y ∈ Cᶜ, δp y = 1 - p := by
    rw [sum_congr rfl fun y hy ↦ (by
      simp only [hδp, (mem_compl.mp hy), ite_false]; ring : δp y = (1 - p) / (1 - r) * πref y),
      ← mul_sum, hcompl]
    field_simp
  have hδsum : ∑ y, δp y = 1 := by
    rw [← sum_add_sum_compl C δp, hδC, hδCc]; ring
  have hδdist : IsDist δp := ⟨fun y ↦ (hδpos y).le, hδsum⟩
  -- the log-ratio to the reference is constant on the right and on the wrong answers
  set A := log (p / r) with hA
  set B := log ((1 - p) / (1 - r)) with hB
  have hlog : ∀ y, log (δp y) - log (πref y) = if y ∈ C then A else B := fun y ↦ by
    simp only [hδp, hA, hB]
    split_ifs
    · rw [mul_div_right_comm, log_mul (div_pos hp.1 hr0).ne' (hpos y).ne']; ring
    · rw [mul_div_right_comm, log_mul (div_pos h1p h1r).ne' (hpos y).ne']; ring
  -- the divergence splits
  have hsplit : ∀ δ : Y → ℝ, IsDist δ →
      kl δ πref = kl δ δp + ((∑ y ∈ C, δ y) * A + (1 - ∑ y ∈ C, δ y) * B) := by
    intro δ hδ
    have hc : ∑ y ∈ Cᶜ, δ y = 1 - ∑ y ∈ C, δ y := by
      rw [← hδ.2, ← sum_add_sum_compl C δ]; ring
    have : kl δ πref - kl δ δp = ∑ y, δ y * (log (δp y) - log (πref y)) := by
      rw [kl, kl, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    have hs2 : ∑ y, δ y * (log (δp y) - log (πref y)) =
        (∑ y ∈ C, δ y) * A + (∑ y ∈ Cᶜ, δ y) * B := by
      rw [← sum_add_sum_compl C, sum_mul, sum_mul]
      congr 1
      · exact sum_congr rfl fun y hy ↦ by simp [hlog y, hy]
      · exact sum_congr rfl fun y hy ↦ by simp [hlog y, mem_compl.mp hy]
    rw [hs2, hc] at this
    linarith
  -- the divergence from the reweighted reference is nonnegative, and zero only there
  have hgibbs : ∀ δ : Y → ℝ, IsDist δ → 0 ≤ kl δ δp ∧ (kl δ δp = 0 → δ = δp) := by
    intro δ hδ
    have hterm := fun y ↦ sub_le_mul_log_sub (hδ.1 y) (hδpos y)
    have hle : ∑ y, (δ y - δp y) ≤ kl δ δp := sum_le_sum fun y _ ↦ (hterm y).1
    have hzero : ∑ y, (δ y - δp y) = 0 := by rw [sum_sub_distrib, hδ.2, hδsum]; ring
    refine ⟨hzero ▸ hle, fun h0 ↦ funext fun y ↦ (hterm y).2 ?_⟩
    have hall := (sum_eq_sum_iff_of_le fun y _ ↦ (hterm y).1).mp (by rw [hzero, ← h0]; rfl)
    exact hall y (mem_univ y)
  -- the value at the reweighted reference
  have hval : passAtKObjective k C πref β δp = passAtK k p - β * (p * A + (1 - p) * B) := by
    rw [passAtKObjective, hδC, hsplit δp hδdist, hδC]
    have : kl δp δp = 0 := by simp [kl]
    rw [this, zero_add]
  -- the comparison
  have hAB : A - B = log (p / (1 - p)) - log (r / (1 - r)) := by
    rw [hA, hB, log_div hp.1.ne' hr0.ne', log_div h1p.ne' h1r.ne',
      log_div hp.1.ne' h1p.ne', log_div hr0.ne' h1r.ne']
    ring
  have hcmp : ∀ δ : Y → ℝ, IsDist δ →
      passAtKObjective k C πref β δ + β * kl δ δp ≤ passAtKObjective k C πref β δp := by
    intro δ hδ
    set s := ∑ y ∈ C, δ y with hs
    have hs0 : 0 ≤ s := sum_nonneg fun y _ ↦ hδ.1 y
    have hs1 : s ≤ 1 := by
      rw [← hδ.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ C) fun y _ _ ↦ hδ.1 y
    have htan := pow_tangent k (x := 1 - s) (x₀ := 1 - p) (by linarith) h1p
    rw [hval, passAtKObjective, ← hs, hsplit δ hδ, ← hs]
    unfold passAtK
    have : (1 - s) - (1 - p) = -(s - p) := by ring
    rw [this] at htan
    have key : β * ((s - p) * (A - B)) = (s - p) * (k * (1 - p) ^ (k - 1)) := by
      rw [hAB, hroot]; ring
    nlinarith
  refine ⟨hδdist, hδC, ⟨⟨δp, hδdist, rfl⟩, ?_⟩, fun δ hδ heq ↦ ?_⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    have := hcmp δ hδ
    have := (hgibbs δ hδ).1
    nlinarith
  · have h := hcmp δ hδ
    rw [heq] at h
    have h0 : kl δ δp = 0 := le_antisymm (by nlinarith) (hgibbs δ hδ).1
    exact (hgibbs δ hδ).2 h0

/-! ### Comparison with pass@1 and limits -/

-- The success of the pass@1 optimum and its log-odds.
private theorem succ_one_spec {β r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) ∈ Set.Ioo (0 : ℝ) 1 ∧
    log (r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) / (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)))) =
      log (r / (1 - r)) + β⁻¹ := by
  have he := exp_pos β⁻¹
  have hD : 0 < r * exp β⁻¹ + (1 - r) := by nlinarith
  refine ⟨⟨div_pos (mul_pos hr0 he) hD, (div_lt_one hD).mpr (by linarith)⟩, ?_⟩
  have h1 : 1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) = (1 - r) / (r * exp β⁻¹ + (1 - r)) := by
    field_simp; ring
  rw [h1, div_div_div_cancel_right₀ hD.ne', mul_div_right_comm,
    log_mul (div_pos hr0 (by linarith)).ne' he.ne', log_exp]

/-- **For $\beta > 0$ and $0 < r < 1$, $q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$ solves the
equation of the best success for one attempt.** Let $\beta > 0$, $0 < r < 1$ and
$q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$. Then $q_1 \in (0, 1)$ and $q_1$ satisfies the
equation of the best success for $k = 1$, $$1 = \beta\Bigl(\log\frac{q_1}{1 - q_1} -
\log\frac{r}{1 - r}\Bigr),$$ so the log-odds of $q_1$ exceed those of $r$ by $1/\beta$.

Source: for a reward of $0$ or $1$ and one attempt the optimum is the reference reweighted by
$e^{1/\beta}$ on the right answers, in substance R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning,
S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward
Model*, Advances in Neural Information Processing Systems (NeurIPS), 2023. Derived here: that its
success solves the equation. -/
theorem root_one {β r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1) :
    r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ((1 : ℕ) : ℝ) * (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r))) ^ (1 - 1) =
      β * (log (r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) /
        (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)))) - log (r / (1 - r))) := by
  obtain ⟨hmem, hlog⟩ := succ_one_spec (β := β) hr0 hr1
  refine ⟨hmem, ?_⟩
  rw [hlog]
  field_simp
  simp

/-- **For $\beta > 0$ and $0 < r < 1$, the best success for $k$ attempts is below the best success
$q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$ for one attempt exactly when $k(1 - q_1)^{k-1} < 1$.**
Let $k \ge 0$, $\beta > 0$, $0 < r < 1$, $q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$ the best
success for one attempt, and let $p \in (0, 1)$ satisfy
$k(1 - p)^{k-1} = \beta\Bigl(\log\frac{p}{1 - p} - \log\frac{r}{1 - r}\Bigr)$. Then

1. $p < q_1$ exactly when $k(1 - q_1)^{k-1} < 1$;
2. $p = q_1$ exactly when $k(1 - q_1)^{k-1} = 1$.

For $k = 1$ the condition of item 2 holds and $p = q_1$; for $k = 0$ the condition of item 1 holds
and $p < q_1$.

Source: derived here, with its proof. -/
theorem root_lt_iff {k : ℕ} {β r p : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : k * (1 - p) ^ (k - 1) = β * (log (p / (1 - p)) - log (r / (1 - r)))) :
    (p < r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) ↔
      k * (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r))) ^ (k - 1) < 1) ∧
    (p = r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) ↔
      k * (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r))) ^ (k - 1) = 1) := by
  obtain ⟨hmem, hlog⟩ := succ_one_spec (β := β) hr0 hr1
  set q := r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r))
  have hgq : gap k β r q = k * (1 - q) ^ (k - 1) - 1 := by
    unfold gap
    rw [hlog]
    field_simp
    ring
  have hgp : gap k β r p = 0 := by unfold gap; linarith
  have hanti := gap_strictAntiOn k hβ r
  constructor
  · constructor
    · intro h
      have := hanti hp hmem h
      rw [hgp, hgq] at this
      linarith
    · intro h
      by_contra hge
      rcases (not_lt.mp hge).lt_or_eq with hlt | heq
      · have := hanti hmem hp hlt
        rw [hgp, hgq] at this
        linarith
      · rw [heq] at hgq h; linarith
  · constructor
    · intro h
      rw [h] at hgp
      linarith
    · intro h
      exact hanti.injOn hp hmem (by rw [hgp, hgq]; linarith)

/-- **For $\beta > 0$ and $0 < r < 1$, the best success $p_k$ tends to the success $r$ of the
reference as the number $k$ of attempts tends to infinity.** Let $\beta > 0$ and $0 < r < 1$, and
for every $k \ge 1$ let $p_k \in (0, 1)$ satisfy
$k(1 - p_k)^{k-1} = \beta(\log(p_k/(1 - p_k)) - \log(r/(1 - r)))$. Then $p_k \to r$ as
$k \to \infty$; the value $p_0$ plays no role.

Source: derived here, with its proof. -/
theorem tendsto_root_atTop {β r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1) {p : ℕ → ℝ}
    (hp : ∀ k, 1 ≤ k → p k ∈ Set.Ioo (0 : ℝ) 1 ∧
      k * (1 - p k) ^ (k - 1) = β * (log (p k / (1 - p k)) - log (r / (1 - r)))) :
    Tendsto p atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min ε ((1 - r) / 2) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have he1 : e ≤ (1 - r) / 2 := min_le_right _ _
  set x := 1 - (r + e)
  have hx0 : 0 < x := by simp only [x]; linarith
  have hx1 : x < 1 := by simp only [x]; linarith
  have hre : r + e ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set c := β * (log ((r + e) / (1 - (r + e))) - log (r / (1 - r)))
  have hc : 0 < c := mul_pos hβ (by linarith [logit_lt_logit hr0 (by linarith : r < r + e) hre.2])
  -- the first term of the gap tends to zero
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * x ^ (k - 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hx0.le hx1).div_const x
    rw [zero_div] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 c hc)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hpk, hroot⟩ := hp k hk1
  have hgp : gap k β r (p k) = 0 := by unfold gap; linarith
  have hlow := lt_of_gap_eq_zero hk1 hβ hr0 hr1 hpk hgp
  have hgre : gap k β r (r + e) < 0 := by
    unfold gap
    have := hN k (le_trans (le_max_left _ _) hk)
    simp only [x, c] at this ⊢
    linarith
  have hup : p k < r + e := by
    by_contra hge
    rcases (not_lt.mp hge).lt_or_eq with hlt | heq
    · have := gap_strictAntiOn k hβ r hre hpk hlt
      linarith
    · rw [heq] at hgre; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε ((1 - r) / 2)]

/-- **For $k \ge 1$ and $0 < r < 1$, the best success tends to $1$ as the penalty $\beta > 0$ tends
to $0$.** Let $k \ge 1$ and $0 < r < 1$, and for every $\beta > 0$ let $p_\beta \in (0, 1)$ satisfy
$k(1 - p_\beta)^{k-1} = \beta(\log(p_\beta/(1 - p_\beta)) - \log(r/(1 - r)))$. Then $p_\beta \to 1$
as $\beta \to 0$ from above.

Source: derived here, with its proof. -/
theorem tendsto_root_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {p : ℝ → ℝ} (hp : ∀ β, 0 < β → p β ∈ Set.Ioo (0 : ℝ) 1 ∧
      k * (1 - p β) ^ (k - 1) = β * (log (p β / (1 - p β)) - log (r / (1 - r)))) :
    Tendsto p (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set e := min ε ((1 - r) / 2) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have he1 : e ≤ (1 - r) / 2 := min_le_right _ _
  have hq : 1 - e ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set L := log ((1 - e) / (1 - (1 - e))) - log (r / (1 - r))
  have hL : 0 < L := by linarith [logit_lt_logit hr0 (by linarith : r < 1 - e) hq.2]
  have hA : 0 < (k : ℝ) * e ^ (k - 1) := mul_pos (by exact_mod_cast hk) (pow_pos he0 _)
  refine ⟨k * e ^ (k - 1) / L, div_pos hA hL, fun β hβ hdist ↦ ?_⟩
  have hβ0 : 0 < β := hβ
  rw [Real.dist_eq, sub_zero, abs_of_pos hβ0] at hdist
  obtain ⟨hpb, hroot⟩ := hp β hβ0
  have hgp : gap k β r (p β) = 0 := by unfold gap; linarith
  have hgq : 0 < gap k β r (1 - e) := by
    unfold gap
    have h1 : 1 - (1 - e) = e := by ring
    rw [h1]
    have : β * L < k * e ^ (k - 1) := by rwa [lt_div_iff₀ hL] at hdist
    simp only [L, h1] at this
    linarith
  have hlow : 1 - e < p β := by
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · have := gap_strictAntiOn k hβ0 r hpb hq hlt
      linarith
    · rw [heq] at hgp; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hpb.2, min_le_left ε ((1 - r) / 2)]

end Cslib.MachineLearning.VerifiableRewards.RegularizedPassAtK
