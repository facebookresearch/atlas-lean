/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.Probability.CorrelationInequalities.ContinuousFKG
import MathlibExt.InformationTheory.ConditionalKLDivergence
import MathlibExt.InformationTheory.ReferenceOutputKL
import MathlibExt.InformationTheory.ScalarGaussianKL
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A regret floor for two-armed bandits played in two batches

**Question.** A two-armed bandit is played for $n$ rounds, but the plays can be adapted to the
rewards only once: a first batch of plays is fixed in advance, and the later plays are chosen
after seeing its rewards. How small can the regret be?

A two-batch policy pulls arm 1 $t_1$ times and arm 2 $t_2$ times, with $t = t_1 + t_2 \le n$,
then arm 1 $N$ more times, $N \in [0, n - t]$ a measurable function of the $t$ first rewards,
and arm 2 in the other rounds. Each pull gives a fresh independent reward draw, with the Gaussian
law of mean $\mu_a$ and variance $1$ for arm $a$. A real-valued $N$ also covers second batches
drawn at random, through the conditional mean number of further pulls of arm 1 given the first
rewards.

* `firstBatchLaw`, `twoBatchRegret`: the law of the first rewards and the expected regret of a
  two-batch policy.
* `max_twoBatchRegret_ge`: for every two-batch policy with $t_1$ and $t_2$ first pulls fixed in
  advance and $N$ a measurable function of the first rewards, and every $\Delta \ge 0$, one of the
  mean pairs $(\Delta, 0)$ and $(0, \Delta)$ has expected regret at least
  $\frac{\Delta}{2}\bigl(t + \frac{n - t}{2} e^{-t\Delta^2/2}\bigr)$.
* `exists_le_twoBatchRegret`: for $n \ge 8$ and every such policy, some $\Delta \in (0, 1]$ and one
  of the mean pairs $(\Delta, 0)$, $(0, \Delta)$ give an expected regret at least
  $n^{2/3}/(8\sqrt{e})$.

**Reading.** In the bound of `max_twoBatchRegret_ge` the first term grows with the length $t$ of
the first batch and the second decreases with it; for $n \ge 8$ no length keeps the regret below
$n^{2/3}/(8\sqrt e)$ for every gap $\Delta \in (0, 1]$. Explore-then-commit with
$\lceil n^{2/3} \rceil$ pulls of each arm, a two-batch policy, has regret at most
$(1 + \sqrt{2/e})\, n^{2/3} + 1$ for two arms with 1-subgaussian rewards and gap at most $1$
when $2\lceil n^{2/3} \rceil \le n$ (`Cslib.MachineLearning.ETC.regret_etc_ceil_rpow_le` with two
arms).

## References

* V. Perchet, P. Rigollet, S. Chassang and E. Snowberg, *Batched Bandit Problems*, Annals of
  Statistics 44 (2016).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit.TwoBatchLowerBound

/-- **Law of the first batch.** For numbers $t_1, t_2$ of pulls of the two arms and means
$\mu_1, \mu_2 \in \mathbb{R}$: the law on $\mathbb{R}^{t_1} \times \mathbb{R}^{t_2}$ of independent
rewards, with the Gaussian law of mean $\mu_1$ and variance $1$ for each of the $t_1$ pulls of
arm 1 and of mean $\mu_2$ and variance $1$ for each of the $t_2$ pulls of arm 2.

Source: introduced here. -/
noncomputable def firstBatchLaw (t₁ t₂ : ℕ) (μ₁ μ₂ : ℝ) :
    Measure ((Fin t₁ → ℝ) × (Fin t₂ → ℝ)) :=
  (Measure.pi fun _ => gaussianReal μ₁ 1).prod (Measure.pi fun _ => gaussianReal μ₂ 1)

/-- **Expected regret of a two-batch policy.** For a horizon $n$, numbers $t_1, t_2$ of pulls of
the two arms in the first batch, a real function $N$ of the first rewards and means
$\mu_1, \mu_2 \in \mathbb{R}$: the policy pulls arm 1 $t_1$ times and arm 2 $t_2$ times, then shares
the other $n - t_1 - t_2$ rounds between the two arms, and $N$, a real number for each value of
the first rewards, is the conditional mean number of these rounds given to arm 1, given the first
rewards. Its expected regret is

$$n \max(\mu_1, \mu_2) - \mu_1 (t_1 + E[N]) - \mu_2 (n - t_1 - E[N]),$$

the expectation being under the law of the first batch: the later pulls give fresh independent
reward draws, so the expected later reward is the mean of each arm times its expected number of
pulls. The expected regret is affine in $N$. This reading needs $N$ measurable with values in
$[0, n - t_1 - t_2]$; for every other real function $N$ the number is given by the same formula,
with Lean's integral $0$ for a non-integrable $N$.

Source: introduced here. -/
noncomputable def twoBatchRegret (n t₁ t₂ : ℕ) (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ)
    (μ₁ μ₂ : ℝ) : ℝ :=
  n * max μ₁ μ₂ - (μ₁ * (t₁ + ∫ x, N x ∂firstBatchLaw t₁ t₂ μ₁ μ₂) +
    μ₂ * (n - t₁ - ∫ x, N x ∂firstBatchLaw t₁ t₂ μ₁ μ₂))

/-- **The law of the first batch is a probability measure.** For numbers $t_1, t_2$ of pulls and
means $\mu_1, \mu_2 \in \mathbb{R}$, the law of the first rewards has total mass $1$.

Source: derived here. -/
instance isProbabilityMeasure_firstBatchLaw (t₁ t₂ : ℕ) (μ₁ μ₂ : ℝ) :
    IsProbabilityMeasure (firstBatchLaw t₁ t₂ μ₁ μ₂) := by
  rw [firstBatchLaw]
  infer_instance

/-! ### Divergences of the first batch -/

-- The divergence of two product laws is the sum of the divergences of the factors.
private theorem klDiv_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_eq_add μ₁ ν₁ (Kernel.const α μ₂) (Kernel.const α ν₂),
    Measure.compProd_const, Measure.compProd_const,
    MathlibExt.InformationTheory.ReferenceOutputKL.klDiv_prod_prod_eq_klDiv]

-- Independent Gaussian draws of variance `1`: the divergence is `k (a - b)² / 2`.
private theorem klDiv_pi_gaussianReal (a b : ℝ) : ∀ k : ℕ,
    klDiv (Measure.pi fun _ : Fin k => gaussianReal a 1)
      (Measure.pi fun _ : Fin k => gaussianReal b 1) = ENNReal.ofReal (k * (a - b) ^ 2 / 2)
  | 0 => by
    have h : (Measure.pi fun _ : Fin 0 => gaussianReal a 1) =
        Measure.pi fun _ : Fin 0 => gaussianReal b 1 := by
      ext s hs
      rcases Set.eq_empty_or_nonempty s with rfl | hne
      · simp
      · have : s = Set.univ := Set.eq_univ_of_forall fun x => by
          obtain ⟨y, hy⟩ := hne
          rwa [Subsingleton.elim x y]
        simp [this]
    rw [h, klDiv_self]
    simp
  | k + 1 => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have ha := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal a 1) 0).map_eq
    have hb := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal b 1) 0).map_eq
    rw [← klDiv_map_measurableEquiv e, ha, hb, klDiv_prod_prod, klDiv_pi_gaussianReal a b k,
      MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance a b 1
        one_pos, ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    push_cast
    ring

-- The two first-batch laws of the mean pairs `(Δ, 0)` and `(0, Δ)` are `t Δ² / 2` apart.
private theorem klDiv_firstBatchLaw (t₁ t₂ : ℕ) (Δ : ℝ) :
    klDiv (firstBatchLaw t₁ t₂ Δ 0) (firstBatchLaw t₁ t₂ 0 Δ) =
      ENNReal.ofReal ((t₁ + t₂) * Δ ^ 2 / 2) := by
  rw [firstBatchLaw, firstBatchLaw, klDiv_prod_prod, klDiv_pi_gaussianReal,
    klDiv_pi_gaussianReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### The Bretagnolle–Huber inequality for functions with values in [0, 1] -/

open StatMech.Probability (unitMeasure)

-- For a law `P` and a function `g` with values in `[0, 1]`, the event `{u < g x}` has the
-- probability `E g` under `P` times the uniform law.
private theorem prod_unif_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (P.prod unitMeasure) {p | p.2 < g p.1} = ENNReal.ofReal (∫ x, g x ∂P) := by
  have hm : MeasurableSet {p : Ω × ℝ | p.2 < g p.1} :=
    measurableSet_lt measurable_snd (hg.comp measurable_fst)
  rw [Measure.prod_apply hm, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]; exact (hg01 x).2))
    (ae_of_all _ fun x => (hg01 x).1)]
  refine lintegral_congr fun x => ?_
  have hset : Prod.mk x ⁻¹' {p : Ω × ℝ | p.2 < g p.1} ∩ Set.Icc 0 1 = Set.Ico 0 (g x) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.le.trans (hg01 x).2⟩
  rw [unitMeasure, Measure.restrict_apply (measurable_prodMk_left hm), hset, Real.volume_Ico,
    sub_zero]

-- For a law `P` and a function `g` with values in `[0, 1]`, the event `{g x ≤ u}` has the
-- probability `E (1 - g)` under `P` times the uniform law.
private theorem prod_unif_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (P.prod unitMeasure) {p | p.2 < g p.1}ᶜ = ENNReal.ofReal (∫ x, (1 - g x) ∂P) := by
  have hm : MeasurableSet {p : Ω × ℝ | p.2 < g p.1} :=
    measurableSet_lt measurable_snd (hg.comp measurable_fst)
  have hint : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]; exact (hg01 x).2)
  rw [measure_compl hm (measure_ne_top _ _), measure_univ, prod_unif_lt P hg hg01,
    integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (integral_nonneg fun x => (hg01 x).1)]

-- **Bretagnolle–Huber for functions with values in `[0, 1]`:** `E_P (1 - g) + E_Q g` is at least
-- `exp (-D) / 2` when `D` is the divergence of `P` from `Q`.
private theorem exp_neg_div_two_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) {D : ℝ} (hD0 : 0 ≤ D) (hD : klDiv P Q = ENNReal.ofReal D) :
    exp (-D) / 2 ≤ ∫ x, (1 - g x) ∂P + ∫ x, g x ∂Q := by
  have hm : MeasurableSet {p : Ω × ℝ | p.2 < g p.1}ᶜ :=
    (measurableSet_lt measurable_snd (hg.comp measurable_fst)).compl
  have hBH := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl (P.prod unitMeasure)
    (Q.prod unitMeasure) hm
  rw [klDiv_prod_prod, klDiv_self, add_zero, hD, compl_compl, prod_unif_ge P hg hg01,
    prod_unif_lt Q hg hg01, EReal.coe_ennreal_ofReal, max_eq_left hD0, ← EReal.coe_neg,
    EReal.exp_coe, ← ENNReal.ofReal_add (integral_nonneg fun x => sub_nonneg.2 (hg01 x).2)
      (integral_nonneg fun x => (hg01 x).1)] at hBH
  have h2 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (exp (-D)) = ENNReal.ofReal (exp (-D) / 2) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [h2] at hBH
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg fun x => sub_nonneg.2
    (hg01 x).2) (integral_nonneg fun x => (hg01 x).1))).1 hBH

/-! ### The regret floor -/

-- The two regrets in closed form.
private theorem twoBatchRegret_left (n t₁ t₂ : ℕ) (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    twoBatchRegret n t₁ t₂ N Δ 0 = Δ * (n - t₁ - ∫ x, N x ∂firstBatchLaw t₁ t₂ Δ 0) := by
  rw [twoBatchRegret, max_eq_left hΔ]
  ring

-- The two regrets in closed form.
private theorem twoBatchRegret_right (n t₁ t₂ : ℕ) (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    twoBatchRegret n t₁ t₂ N 0 Δ = Δ * (t₁ + ∫ x, N x ∂firstBatchLaw t₁ t₂ 0 Δ) := by
  rw [twoBatchRegret, max_eq_right hΔ]
  ring

/-- **For every two-batch policy with t₁ and t₂ first pulls fixed in advance and N a measurable
function of the first rewards, on two arms with Gaussian rewards of variance 1, and every Δ ≥ 0,
one of the mean pairs (Δ, 0) and (0, Δ) has expected regret at least
(Δ/2)(t + (n − t) e^(−tΔ²/2)/2), where t = t₁ + t₂ ≤ n.** Let $n, t_1, t_2$ be natural numbers
with $t = t_1 + t_2 \le n$ and $N$ a measurable function of the first rewards with values in
$[0, n - t]$. For every $\Delta \ge 0$, the larger of the expected regrets of the two-batch policy
under the mean pairs $(\Delta, 0)$ and $(0, \Delta)$ is at least

$$\frac{\Delta}{2}\Bigl(t + \frac{n - t}{2}\, e^{-t\Delta^2/2}\Bigr).$$

A second batch drawn at random is covered by taking for $N$ the expected number of further pulls
of arm 1 given the first rewards.

Source: V. Perchet, P. Rigollet, S. Chassang and E. Snowberg, *Batched Bandit Problems*, Annals of
Statistics 44 (2016), in substance for two batches; this bound is derived here. -/
theorem max_twoBatchRegret_ge {n t₁ t₂ : ℕ} (ht : t₁ + t₂ ≤ n)
    (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ) (hNm : Measurable N)
    (hN : ∀ x, 0 ≤ N x ∧ N x ≤ n - t₁ - t₂) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Δ / 2 * (t₁ + t₂ + (n - t₁ - t₂) * exp (-((t₁ + t₂) * Δ ^ 2 / 2)) / 2) ≤
      max (twoBatchRegret n t₁ t₂ N Δ 0) (twoBatchRegret n t₁ t₂ N 0 Δ) := by
  set P := firstBatchLaw t₁ t₂ Δ 0 with hP
  set Q := firstBatchLaw t₁ t₂ 0 Δ with hQ
  set T : ℝ := n - t₁ - t₂ with hT
  have hT0 : 0 ≤ T := by
    rw [hT]
    have : ((t₁ + t₂ : ℕ) : ℝ) ≤ n := by exact_mod_cast ht
    push_cast at this
    linarith
  have hint : ∀ μ : Measure ((Fin t₁ → ℝ) × (Fin t₂ → ℝ)), IsFiniteMeasure μ → Integrable N μ :=
    fun μ _ => Integrable.of_bound hNm.aestronglyMeasurable T (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hN x).1]; exact (hN x).2)
  -- The key inequality: `E_P (T - N) + E_Q N ≥ T exp (-t Δ² / 2) / 2`.
  have key : T * exp (-((t₁ + t₂) * Δ ^ 2 / 2)) / 2 ≤ (T - ∫ x, N x ∂P) + ∫ x, N x ∂Q := by
    rcases hT0.lt_or_eq with hTpos | hTzero
    · have hg01 : ∀ x, 0 ≤ N x / T ∧ N x / T ≤ 1 := fun x =>
        ⟨div_nonneg (hN x).1 hTpos.le, (div_le_one hTpos).2 (hN x).2⟩
      have h := exp_neg_div_two_le P Q (hNm.div_const T) hg01 (by positivity)
        (klDiv_firstBatchLaw t₁ t₂ Δ)
      rw [integral_sub (integrable_const 1) ((hint P inferInstance).div_const T), integral_const,
        probReal_univ, one_smul, integral_div, integral_div] at h
      have := mul_le_mul_of_nonneg_left h hTpos.le
      have e1 : T * (1 - (∫ x, N x ∂P) / T + (∫ x, N x ∂Q) / T) =
          (T - ∫ x, N x ∂P) + ∫ x, N x ∂Q := by
        field_simp
      linarith
    · have hN0 : ∀ x, N x = 0 := fun x => le_antisymm (hTzero ▸ (hN x).2) (hN x).1
      simp [← hTzero, hN0]
  have h1 := twoBatchRegret_left n t₁ t₂ N hΔ
  have h2 := twoBatchRegret_right n t₁ t₂ N hΔ
  rw [← hP] at h1
  rw [← hQ] at h2
  have hsum : twoBatchRegret n t₁ t₂ N Δ 0 + twoBatchRegret n t₁ t₂ N 0 Δ =
      Δ * (t₁ + t₂ + ((T - ∫ x, N x ∂P) + ∫ x, N x ∂Q)) := by
    rw [h1, h2, hT]
    ring
  have hlow : Δ / 2 * (t₁ + t₂ + T * exp (-((t₁ + t₂) * Δ ^ 2 / 2)) / 2) ≤
      (twoBatchRegret n t₁ t₂ N Δ 0 + twoBatchRegret n t₁ t₂ N 0 Δ) / 2 := by
    rw [hsum]
    have := mul_le_mul_of_nonneg_left key hΔ
    linarith
  linarith [le_max_left (twoBatchRegret n t₁ t₂ N Δ 0) (twoBatchRegret n t₁ t₂ N 0 Δ),
    le_max_right (twoBatchRegret n t₁ t₂ N Δ 0) (twoBatchRegret n t₁ t₂ N 0 Δ)]

/-- **For n ≥ 8 and every two-batch policy with t₁ and t₂ first pulls fixed in advance and N a
measurable function of the first rewards, some gap Δ ∈ (0, 1] and one of the mean pairs (Δ, 0),
(0, Δ) give an expected regret at least n^(2/3)/(8√e), for Gaussian rewards of variance 1.** Let
$n \ge 8$, let $t_1, t_2$ be natural numbers with $t_1 + t_2 \le n$ and $N$ a measurable function of
the first rewards with values in $[0, n - t_1 - t_2]$. Then for some $\Delta \in (0, 1]$ the larger
of the expected regrets of the two-batch policy under the mean pairs $(\Delta, 0)$ and $(0, \Delta)$
is at least $n^{2/3}/(8\sqrt{e})$. A second batch drawn at random is covered by taking for $N$ the
expected number of further pulls of arm 1 given the first rewards.

Source: V. Perchet, P. Rigollet, S. Chassang and E. Snowberg, *Batched Bandit Problems*, Annals of
Statistics 44 (2016), in substance for two batches; the constant is derived here. -/
theorem exists_le_twoBatchRegret {n t₁ t₂ : ℕ} (hn : 8 ≤ n) (ht : t₁ + t₂ ≤ n)
    (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ) (hNm : Measurable N)
    (hN : ∀ x, 0 ≤ N x ∧ N x ≤ n - t₁ - t₂) :
    ∃ Δ, 0 < Δ ∧ Δ ≤ 1 ∧ (n : ℝ) ^ (2 / 3 : ℝ) / (8 * √(exp 1)) ≤
      max (twoBatchRegret n t₁ t₂ N Δ 0) (twoBatchRegret n t₁ t₂ N 0 Δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set q : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  have hq3 : q ^ 3 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hp : (n : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 : 2 ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ h hq0.le (by norm_num)
    linarith
  have he1 : 1 ≤ √(exp 1) := Real.one_le_sqrt.2 (Real.one_le_exp zero_le_one)
  have htn : ((t₁ : ℝ) + t₂) ≤ n := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ (t₁ : ℝ) + t₂ := by positivity
  rw [hp]
  by_cases hbig : q ^ 2 ≤ (t₁ : ℝ) + t₂
  · -- A long first batch: the gap 1.
    refine ⟨1, one_pos, le_rfl, ?_⟩
    have h := max_twoBatchRegret_ge ht N hNm hN zero_le_one
    have hpos : 0 ≤ ((n : ℝ) - t₁ - t₂) * exp (-((t₁ + t₂) * 1 ^ 2 / 2)) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (exp_pos _).le) two_pos.le
    have hq2' : q ^ 2 / (8 * √(exp 1)) ≤ q ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
    linarith
  · push Not at hbig
    rcases Nat.eq_zero_or_pos (t₁ + t₂) with h0 | hpos
    · -- No first batch: the gap 1.
      refine ⟨1, one_pos, le_rfl, ?_⟩
      have h := max_twoBatchRegret_ge ht N hNm hN zero_le_one
      have h1 : (t₁ : ℝ) = 0 := by exact_mod_cast (by omega : t₁ = 0)
      have h2 : (t₂ : ℝ) = 0 := by exact_mod_cast (by omega : t₂ = 0)
      rw [h1, h2] at h
      simp only [add_zero, zero_mul, zero_div, neg_zero, exp_zero, mul_one, sub_zero] at h
      have hqn : q ^ 2 ≤ n := by nlinarith
      have hq2' : q ^ 2 / (8 * √(exp 1)) ≤ q ^ 2 / 8 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      linarith
    · -- A short first batch of length `t ≥ 1`: the gap `1 / √t`.
      set t : ℝ := (t₁ : ℝ) + t₂ with htdef
      have ht1 : 1 ≤ t := by
        rw [htdef]
        exact_mod_cast hpos
      set s := √t with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
      have hss : s ^ 2 = t := Real.sq_sqrt ht0
      have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ht1
      have hsq : s < q := by
        rw [hs, Real.sqrt_lt' hq0]
        exact hbig
      refine ⟨1 / s, by positivity, (div_le_one hs0).2 hs1, ?_⟩
      have h := max_twoBatchRegret_ge ht N hNm hN (by positivity : 0 ≤ 1 / s)
      have hexp : -(((t₁ : ℝ) + t₂) * (1 / s) ^ 2 / 2) = -(1 / 2) := by
        rw [← htdef, div_pow, one_pow, hss]
        field_simp
      rw [hexp] at h
      have he : exp (-(1 / 2)) = 1 / √(exp 1) := by
        rw [Real.exp_neg, ← Real.exp_half]
        norm_num [one_div]
      rw [he, ← htdef] at h
      set E := √(exp 1) with hE
      have hE0 : 0 < E := by linarith
      -- The right side of `h` is at least `(n - t) / (4 s E)`.
      have hmid : ((n : ℝ) - t) / (4 * s * E) ≤ 1 / s / 2 * (t + (n - t) * (1 / E) / 2) := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 / s / 2 * (t + (n - t) * (1 / E) / 2) * (4 * s * E) = 2 * t * E + (n - t) := by
          field_simp
          ring
        rw [this]
        nlinarith
      have hfin : q ^ 2 / (8 * E) ≤ ((n : ℝ) - t) / (4 * s * E) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnt : q ^ 3 - q ^ 2 < (n : ℝ) - t := by rw [hq3]; linarith
        have h3 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < q ^ 2)
        have : q ^ 2 * s < q ^ 3 := by linarith [show q ^ 2 * q = q ^ 3 by ring]
        have hq3' : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
        have hkey : q ^ 2 * s ≤ 2 * ((n : ℝ) - t) := by linarith
        have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 4 * E)
        linarith
      have hsub : (n : ℝ) - t₁ - t₂ = n - t := by rw [htdef]; ring
      rw [hsub] at h
      linarith


end Cslib.MachineLearning.Bandit.TwoBatchLowerBound
