/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.InfinitePi
public import MathlibExt.Probability.MartingaleOrthogonality
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Variance

/-!
# Swings of a martingale with values in [0, 1]

Fix an event $S$, for instance that a solution of a problem ends right, and let $\mathcal{F}_t$ be
what is known after $t$ steps, increasing with $t$. The conditional probabilities
$P(S \mid \mathcal{F}_t)$ form a martingale with values in $[0, 1]$ (Mathlib's
`MeasureTheory.martingale_condExp`). How many steps can change this probability by a lot, and how
often is a solution that was almost won lost in the end? Here $(M_t)_{t \in \mathbb{N}}$ is a real
martingale with $0 \le M_t \le 1$ almost surely, started at a constant $p$, and $N_d(T)$ is the
number of times $t < T$ with $|M_{t+1} - M_t| \ge d$.

* `swingCount`: the number $N_d(T)$, path by path.
* `total_of_squares`: $\mathbb{E}\sum_{t<T}(M_{t+1} - M_t)^2 = \mathbb{E}(M_T - p)^2 \le p(1-p)$,
  with equality exactly when $M_T \in \{0, 1\}$ almost surely.
* `mean_number_of_swings`: for $d > 0$ and every $T$,
  $\mathbb{E}N_d(T) \le p(1-p)/d^2 \le 1/(4d^2)$.
* `many_swings_are_rare`: for $d \ge 0$ and every $T$,
  $\mathbb{E}(1 + 2d^2)^{N_d(T)} \le 1 + 4p(1-p) \le 2$, hence
  $P(N_d(T) \ge n) \le (1 + 4p(1-p))(1 + 2d^2)^{-n}$ for every $n$.
* `swings_of_a_walk`: for $d > 0$, if every step from inside $(0, 1)$ has size exactly $d$, then
  $d^2\,\mathbb{E}N_d(T) = p(1-p) - \mathbb{E}[M_T(1 - M_T)]$,
  $\mathbb{E}N_d(T) \ge p(1-p)(1 - 1/(4d^2T))/d^2$ for $T \ge 1$, and
  $\mathbb{E}N_d(T) \to p(1-p)/d^2$ as $T \to \infty$.
* `fair_walk`: for integers $m \ge 1$ and $0 \le j \le m$, fair coin tosses carry such a
  martingale with $p = j/m$ and $d = 1/m$ (a fair walk on $\{0, 1/m, \dots, 1\}$ stopped at $0$
  and $1$), for which $\mathbb{E}N_{1/m}(T) \to j(m - j) = p(1-p)/d^2$.
* `lost_leads`: for $0 < a \le 1$ and the event $A$ that $M_t \ge a$ for some $t \le T$,
  $\mathbb{E}[(1 - M_T)\mathbf{1}_A]$ is at most $(1-a)/a$ times $\mathbb{E}[M_T\mathbf{1}_A]$
  and at most $p(1-a)/a$; if $M_T \in \{0, 1\}$ almost surely, the probability that $M$ reaches
  $a$ and ends at $0$ is at most $p(1-a)/a$, and for $0 \le b < 1$ the probability that $M$ falls
  to $b$ and ends at $1$ is at most $(1-p)b/(1-b)$.

**Reading.** Let $M_t$ be the conditional probability of a fixed event, for instance that a solution
ends right, given what is known after its first $t$ steps, and suppose that $M_0$ is a constant $p$.
Then $M$ is a martingale with values in $[0, 1]$, and $M_T$ is $0$ or $1$ almost surely when the
outcome is known at time $T$. The theorems assume the martingale property; they do not give it for
estimated scores. For every $d > 0$ the mean number of steps that change $M$ by at least $d$ is at
most $1/(4d^2)$, at every fixed horizon $T$; for $d = 1/5$ it is at most $6.25$. For $d = 1/5$ the
number of such steps is at least $48$ with probability at most $2(25/27)^{48} < 0.05$, so it is at
most $47$ with probability above $95\,\%$, at every fixed horizon $T$; the bound
$(1 + 4p(1-p))(25/27)^n$ on the probability of $n$ or more such steps is below $1$ for every $p$
once $n \ge 10$, while for $p = 1/2$ and $n \le 9$ it exceeds $1$. For integers $m \ge 1$ and
$0 \le j \le m$ and the fair walk with steps $\pm 1/m$ started at $j/m$ and stopped at $0$ and $1$,
the mean number of steps of size $1/m$ tends to $j(m - j)$, which is $p(1-p)/d^2$ with $p = j/m$ and
$d = 1/m$, so for these $p$ and $d$ no smaller bound holds at all horizons. When $M_T$ is $0$ or $1$
almost surely, the probability that the solution both reaches a probability of success $9/10$ at
some time $t \le T$ and fails in the end is at most $p/9$; this is the probability of the two events
together, not the probability of failure given that $9/10$ was reached.

**Not claimed:** how to estimate these probabilities, what happens when the probabilities are
estimated or miscalibrated, and which steps of a solution are decisive.

## References

* J. Ville, *Étude critique de la notion de collectif* (1939) (not read; unverified).
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Exercise 4.8.2 (not read; unverified).
* R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021
  arXiv edition, Exercise 11.22, p. 374 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Martingale.SwingsOfBoundedMartingale

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A swing of size $d$ is a step that changes the value by at least $d$.** For real functions
$M_t$ on a set $\Omega$, $t \in \mathbb{N}$, a real number $d$, a time $T \in \mathbb{N}$ and a
point $\omega \in \Omega$, the number of swings of size $d$ before time $T$ is the number of times
$t \in \{0, \dots, T-1\}$ with $|M_{t+1}(\omega) - M_t(\omega)| \ge d$.

Source: introduced here. -/
noncomputable def swingCount (M : ℕ → Ω → ℝ) (d : ℝ) (T : ℕ) (ω : Ω) : ℕ :=
  #{t ∈ range T | d ≤ |M (t + 1) ω - M t ω|}

-- The number of swings as a sum of indicators.
private lemma swingCount_eq_sum (M : ℕ → Ω → ℝ) (d : ℝ) (T : ℕ) (ω : Ω) :
    (swingCount M d T ω : ℝ) =
      ∑ t ∈ range T, (if d ≤ |M (t + 1) ω - M t ω| then (1 : ℝ) else 0) := by
  rw [swingCount, Finset.card_filter]
  push_cast
  rfl

-- A power of the number of swings as a product.
private lemma pow_swingCount (M : ℕ → Ω → ℝ) (d c : ℝ) (T : ℕ) (ω : Ω) :
    c ^ swingCount M d T ω = ∏ t ∈ range T, (if d ≤ |M (t + 1) ω - M t ω| then c else 1) := by
  rw [swingCount, ← Finset.prod_const, Finset.prod_filter]

-- The number of swings grows by one exactly at a swing.
private lemma swingCount_succ (M : ℕ → Ω → ℝ) (d : ℝ) (T : ℕ) (ω : Ω) :
    swingCount M d (T + 1) ω =
      swingCount M d T ω + (if d ≤ |M (T + 1) ω - M T ω| then 1 else 0) := by
  simp only [swingCount, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

-- Measurability of the number of swings, for any σ-algebra.
private lemma measurable_swingCount {mΩ : MeasurableSpace Ω} {M : ℕ → Ω → ℝ} {T : ℕ}
    (hM : ∀ t ≤ T, Measurable (M t)) (d : ℝ) :
    Measurable (fun ω ↦ (swingCount M d T ω : ℝ)) := by
  simp_rw [swingCount_eq_sum]
  refine Finset.measurable_sum _ fun t ht ↦ Measurable.ite ?_ measurable_const measurable_const
  have h1 := hM (t + 1) (by simp at ht; omega)
  have h2 := hM t (by simp at ht; omega)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (h1.sub h2))

-- Measurability of a power of the number of swings, for any σ-algebra.
private lemma measurable_pow_swingCount {mΩ : MeasurableSpace Ω} {M : ℕ → Ω → ℝ} {T : ℕ}
    (hM : ∀ t ≤ T, Measurable (M t)) (d c : ℝ) :
    Measurable (fun ω ↦ c ^ swingCount M d T ω) := by
  simp_rw [pow_swingCount]
  refine Finset.measurable_prod _ fun t ht ↦ Measurable.ite ?_ measurable_const measurable_const
  have h1 := hM (t + 1) (by simp at ht; omega)
  have h2 := hM t (by simp at ht; omega)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (h1.sub h2))

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}

omit [IsProbabilityMeasure μ] in
-- Each value of the martingale is measurable.
private lemma measurable_of_martingale (hM : Martingale M ℱ μ) (t : ℕ) : Measurable (M t) :=
  ((hM.stronglyMeasurable t).mono (ℱ.le t)).measurable

omit [IsProbabilityMeasure μ] in
-- Measurable for the σ-algebra of the first `s` steps, for every `t ≤ s`.
private lemma measurable_le_of_martingale (hM : Martingale M ℱ μ) {s t : ℕ} (h : t ≤ s) :
    Measurable[ℱ s] (M t) :=
  ((hM.stronglyMeasurable t).mono (ℱ.mono h)).measurable

-- A bounded function of the martingale is integrable.
private lemma integrable_of_bound (f : Ω → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hC)

-- The squares of a martingale with values in `[0, 1]` are integrable.
private lemma integrable_sq (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (t : ℕ) : Integrable (fun ω ↦ (M t ω) ^ 2) μ := by
  refine integrable_of_bound _ ((measurable_of_martingale hM t).pow_const 2) 1 ?_
  filter_upwards [h01 t] with ω h
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [h.1, h.2]

-- The key identity: a bounded multiplier known at time `s` is orthogonal to `M t - M s`.
private lemma integral_sub_mul (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    {s t : ℕ} (hst : s ≤ t) {W : Ω → ℝ} (hW : Measurable[ℱ s] W) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, |W ω| ≤ C) : ∫ ω, (M t ω - M s ω) * W ω ∂μ = 0 := by
  refine hM.integral_sub_mul_eq_zero hst hW.stronglyMeasurable ?_ (integrable_sq hM h01)
  refine integrable_of_bound _ ((hW.mono (ℱ.le s) le_rfl).pow_const 2) (C ^ 2) ?_
  filter_upwards [hC] with ω h
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

-- The mean of the martingale stays `p`.
private lemma integral_eq (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (t : ℕ) :
    ∫ ω, M t ω ∂μ = p := by
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le t)),
    integral_congr_ae h0]
  simp

-- The mean squared distance to the start.
private lemma integral_sq_sub (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) :
    ∫ ω, (M T ω - p) ^ 2 ∂μ = ∫ ω, (M T ω) ^ 2 ∂μ - p ^ 2 := by
  have h := hM.integral_sub_sq_eq (Nat.zero_le T) (integrable_sq hM h01)
  have e1 : ∫ ω, (M T ω - p) ^ 2 ∂μ = ∫ ω, (M T ω - M 0 ω) ^ 2 ∂μ :=
    integral_congr_ae (h0.mono fun ω hω ↦ by dsimp only; rw [hω])
  have e2 : ∫ ω, (M 0 ω) ^ 2 ∂μ = p ^ 2 := by
    rw [integral_congr_ae (h0.mono fun ω (hω : M 0 ω = p) ↦ show (M 0 ω) ^ 2 = p ^ 2 by
      rw [hω])]
    simp
  rw [e1, h, e2]

-- The gap `p (1 - p) - E (M_T - p)^2 = E M_T (1 - M_T)`.
private lemma integral_gap (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) :
    p * (1 - p) - ∫ ω, (M T ω - p) ^ 2 ∂μ = ∫ ω, M T ω * (1 - M T ω) ∂μ := by
  have : ∫ ω, M T ω * (1 - M T ω) ∂μ = ∫ ω, M T ω ∂μ - ∫ ω, (M T ω) ^ 2 ∂μ := by
    rw [← integral_sub (hM.integrable T) (integrable_sq hM h01 T)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [this, integral_eq hM h0 T, integral_sq_sub hM h01 h0 T]
  ring

-- A martingale with values in `[0, 1]` stays at `0` and at `1`.
private lemma ae_stays (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1) (t : ℕ) :
    ∀ᵐ ω ∂μ, (M t ω = 0 → M (t + 1) ω = 0) ∧ (M t ω = 1 → M (t + 1) ω = 1) := by
  have hm := measurable_of_martingale hM
  have hmt := measurable_le_of_martingale hM (le_refl t)
  have hW0 : Measurable[ℱ t] (fun ω ↦ if M t ω = 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hmt measurable_const) measurable_const measurable_const
  have hW1 : Measurable[ℱ t] (fun ω ↦ if M t ω = 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hmt measurable_const) measurable_const measurable_const
  have hb : ∀ ω (c : ℝ), |(if M t ω = c then (1 : ℝ) else 0)| ≤ 1 := fun ω c ↦ by
    split_ifs <;> simp
  have h0' := integral_sub_mul hM h01 (Nat.le_succ t) hW0 1 (ae_of_all _ fun ω ↦ hb ω 0)
  have h1' := integral_sub_mul hM h01 (Nat.le_succ t) hW1 1 (ae_of_all _ fun ω ↦ hb ω 1)
  have hmeas0 : Measurable (fun ω ↦ M (t + 1) ω * (if M t ω = 0 then (1 : ℝ) else 0)) :=
    (hm (t + 1)).mul (Measurable.ite (measurableSet_eq_fun (hm t) measurable_const)
      measurable_const measurable_const)
  have hmeas1 : Measurable (fun ω ↦ (1 - M (t + 1) ω) * (if M t ω = 1 then (1 : ℝ) else 0)) :=
    (measurable_const.sub (hm (t + 1))).mul (Measurable.ite (measurableSet_eq_fun (hm t)
      measurable_const) measurable_const measurable_const)
  have e0 : ∫ ω, M (t + 1) ω * (if M t ω = 0 then (1 : ℝ) else 0) ∂μ = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans h0'
    by_cases h : M t ω = 0 <;> simp [h]
  have e1 : ∫ ω, (1 - M (t + 1) ω) * (if M t ω = 1 then (1 : ℝ) else 0) ∂μ = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans
      (show ∫ ω, -((M t.succ ω - M t ω) * (if M t ω = 1 then (1 : ℝ) else 0)) ∂μ = 0 by
        rw [integral_neg, h1', neg_zero])
    by_cases h : M t ω = 1 <;> simp [h]
  have z0 := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [h01 (t + 1)] with ω h
      exact mul_nonneg h.1 (by split_ifs <;> norm_num))
    (integrable_of_bound _ hmeas0 1 (by
      filter_upwards [h01 (t + 1)] with ω h
      rw [abs_mul]
      nlinarith [abs_nonneg (M (t + 1) ω), hb ω 0, abs_nonneg (if M t ω = 0 then (1 : ℝ) else 0),
        abs_le.2 (⟨by linarith [h.1], h.2⟩ : -1 ≤ M (t + 1) ω ∧ M (t + 1) ω ≤ 1)]))).1 e0
  have z1 := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [h01 (t + 1)] with ω h
      exact mul_nonneg (by linarith [h.2]) (by split_ifs <;> norm_num))
    (integrable_of_bound _ hmeas1 1 (by
      filter_upwards [h01 (t + 1)] with ω h
      rw [abs_mul]
      nlinarith [abs_nonneg (1 - M (t + 1) ω), hb ω 1,
        abs_nonneg (if M t ω = 1 then (1 : ℝ) else 0),
        abs_le.2 (⟨by linarith [h.2], by linarith [h.1]⟩ :
          -1 ≤ 1 - M (t + 1) ω ∧ 1 - M (t + 1) ω ≤ 1)]))).1 e1
  filter_upwards [z0, z1] with ω hz0 hz1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using hz0
  · have := hz1
    simp only [h, ite_true, mul_one, Pi.zero_apply] at this
    linarith

/-- **For a martingale with values in $[0, 1]$ started at $p$, the mean total of the squared steps
up to time $T$ equals the mean squared distance of the value at time $T$ from $p$, which is at most
$p(1 - p)$, with equality exactly when the value at time $T$ is $0$ or $1$ almost surely.** Let
$(\Omega, \mathcal{F}, P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t \in \mathbb{N}}$, let $(M_t)_{t \in \mathbb{N}}$ be a real martingale with
respect to it such that $0 \le M_t \le 1$ almost surely for every $t$, and let $p$ be a real number
with $M_0 = p$ almost surely. Write $\mathbb{E}$ for the expectation. Then for every
$T \in \mathbb{N}$:

1. $\mathbb{E}\sum_{t=0}^{T-1}(M_{t+1} - M_t)^2 = \mathbb{E}(M_T - p)^2$;
2. $\mathbb{E}(M_T - p)^2 \le p(1 - p)$;
3. $\mathbb{E}(M_T - p)^2 = p(1 - p)$ if and only if $M_T \in \{0, 1\}$ almost surely.

Source: Item 1 is the Pythagorean identity for orthogonal increments of a square-integrable
martingale; see R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press,
2019 (not read; unverified). Item 2 is the variance bound for a random variable in $[0, 1]$ with
mean $p$, as in Mathlib. The equality criterion in item 3 is derived here. -/
theorem total_of_squares (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) :
    ∫ ω, ∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2 ∂μ = ∫ ω, (M T ω - p) ^ 2 ∂μ ∧
    ∫ ω, (M T ω - p) ^ 2 ∂μ ≤ p * (1 - p) ∧
    (∫ ω, (M T ω - p) ^ 2 ∂μ = p * (1 - p) ↔ ∀ᵐ ω ∂μ, M T ω = 0 ∨ M T ω = 1) := by
  have hsq := integrable_sq hM h01
  have hint : ∀ t, Integrable (M t) μ := hM.integrable
  have hsum : ∫ ω, ∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2 ∂μ =
      ∫ ω, (M T ω) ^ 2 ∂μ - ∫ ω, (M 0 ω) ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun t _ ↦ ?_]
    · rw [Finset.sum_congr rfl fun t _ ↦ hM.integral_sub_sq_eq (Nat.le_succ t) hsq]
      exact Finset.sum_range_sub (fun t ↦ ∫ ω, (M t ω) ^ 2 ∂μ) T
    · have := (hint (t + 1)).sub (hint t)
      refine integrable_of_bound _ (((measurable_of_martingale hM (t + 1)).sub
        (measurable_of_martingale hM t)).pow_const 2) 1 ?_
      filter_upwards [h01 t, h01 (t + 1)] with ω h1 h2
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  have e0 : ∫ ω, (M 0 ω) ^ 2 ∂μ = p ^ 2 := by
    rw [integral_congr_ae (h0.mono fun ω (hω : M 0 ω = p) ↦ show (M 0 ω) ^ 2 = p ^ 2 by
      rw [hω])]
    simp
  have hkey := integral_sq_sub hM h01 h0 T
  have hgap := integral_gap hM h01 h0 T
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ M T ω * (1 - M T ω) := by
    filter_upwards [h01 T] with ω h
    exact mul_nonneg h.1 (by linarith [h.2])
  have hintg : Integrable (fun ω ↦ M T ω * (1 - M T ω)) μ := by
    have := (hint T).sub (hsq T)
    exact this.congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  refine ⟨by rw [hsum, e0, hkey], ?_, ?_⟩
  · have hv := variance_le_sub_mul_sub (h01 T) (measurable_of_martingale hM T).aemeasurable
    rw [variance_eq_integral (measurable_of_martingale hM T).aemeasurable,
      integral_eq hM h0 T] at hv
    linarith
  · constructor
    · intro h
      have h' : ∫ ω, M T ω * (1 - M T ω) ∂μ = 0 := by linarith
      have := (integral_eq_zero_iff_of_nonneg_ae hnn hintg).1 h'
      filter_upwards [this] with ω hω
      simp only [Pi.zero_apply, mul_eq_zero] at hω
      rcases hω with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    · intro h
      have : ∫ ω, M T ω * (1 - M T ω) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h] with ω hω
        rcases hω with hω | hω <;> simp [hω]
      linarith

/-- **For a martingale with values in $[0, 1]$ started at $p$ and every $d > 0$, the mean number of
steps of size at least $d$ up to any time is at most $p(1 - p)/d^2$, which is at most $1/(4d^2)$.**
Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t \in \mathbb{N}}$, let $(M_t)_{t \in \mathbb{N}}$ be a real martingale with
respect to it such that $0 \le M_t \le 1$ almost surely for every $t$, and let $p$ be a real number
with $M_0 = p$ almost surely. Write $\mathbb{E}$ for the expectation. Let $d > 0$. For
$T \in \mathbb{N}$ let $N_d(T)$ be the number of times $t \in \{0, \dots, T-1\}$ with
$|M_{t+1} - M_t| \ge d$. Then for every $T \in \mathbb{N}$

$$\mathbb{E}N_d(T) \le \frac{p(1-p)}{d^2} \le \frac{1}{4d^2}.$$

Source: derived here. -/
theorem mean_number_of_swings (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) {d : ℝ} (hd : 0 < d) :
    ∫ ω, (swingCount M d T ω : ℝ) ∂μ ≤ p * (1 - p) / d ^ 2 ∧
    p * (1 - p) / d ^ 2 ≤ 1 / (4 * d ^ 2) := by
  have hd2 : 0 < d ^ 2 := by positivity
  obtain ⟨h1, h2, -⟩ := total_of_squares hM h01 h0 T
  have hbound : ∀ ω, (swingCount M d T ω : ℝ) ≤
      (∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2) / d ^ 2 := by
    intro ω
    rw [swingCount_eq_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with h
    · rw [le_div_iff₀ hd2, one_mul]
      calc d ^ 2 ≤ |M (t + 1) ω - M t ω| ^ 2 := pow_le_pow_left₀ hd.le h 2
        _ = (M (t + 1) ω - M t ω) ^ 2 := sq_abs _
    · positivity
  have hintS : Integrable (fun ω ↦ (∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2) / d ^ 2) μ := by
    refine (integrable_finsetSum _ fun t _ ↦ ?_).div_const _
    refine integrable_of_bound _ (((measurable_of_martingale hM (t + 1)).sub
      (measurable_of_martingale hM t)).pow_const 2) 1 ?_
    filter_upwards [h01 t, h01 (t + 1)] with ω h1 h2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨?_, ?_⟩
  · calc ∫ ω, (swingCount M d T ω : ℝ) ∂μ
        ≤ ∫ ω, (∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2) / d ^ 2 ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω ↦ Nat.cast_nonneg _) hintS
            (ae_of_all _ hbound)
      _ = (∫ ω, (M T ω - p) ^ 2 ∂μ) / d ^ 2 := by rw [integral_div, h1]
      _ ≤ p * (1 - p) / d ^ 2 := div_le_div_of_nonneg_right h2 hd2.le
  · rw [div_le_div_iff₀ hd2 (by positivity)]
    nlinarith [sq_nonneg (2 * p - 1)]

omit [IsProbabilityMeasure μ] in
-- At most `T` swings in `T` steps.
private lemma swingCount_le (M : ℕ → Ω → ℝ) (d : ℝ) (T : ℕ) (ω : Ω) : swingCount M d T ω ≤ T := by
  rw [swingCount]
  exact (card_filter_le _ _).trans (card_range T).le

-- The power of the number of swings is integrable.
private lemma integrable_pow_swingCount (hM : Martingale M ℱ μ) {c : ℝ} (hc : 1 ≤ c) (d : ℝ)
    (T : ℕ) : Integrable (fun ω ↦ c ^ swingCount M d T ω) μ := by
  refine integrable_of_bound _ (measurable_pow_swingCount
    (fun t _ ↦ measurable_of_martingale hM t) d c) (c ^ T) (ae_of_all _ fun ω ↦ ?_)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ hc (swingCount_le M d T ω)

-- The power of the number of swings times a bounded function of the martingale.
private lemma integrable_pow_mul (hM : Martingale M ℱ μ) {c : ℝ} (hc : 1 ≤ c) (d : ℝ)
    (T : ℕ) {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ᵐ ω ∂μ, |g ω| ≤ C) :
    Integrable (fun ω ↦ c ^ swingCount M d T ω * g ω) μ := by
  refine integrable_of_bound _ ((measurable_pow_swingCount
    (fun t _ ↦ measurable_of_martingale hM t) d c).mul hg) (c ^ T * C) ?_
  filter_upwards [hC] with ω h
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ hc (swingCount_le M d T ω)) h (abs_nonneg _)
    (by positivity)

-- One step of the supermartingale `(1 + 2 d²)^{N_t} (1 + 4 M_t (1 - M_t))`.
private lemma integral_step (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    {d : ℝ} (hd : 0 ≤ d) (t : ℕ) :
    ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d (t + 1) ω * (1 + 4 * M (t + 1) ω * (1 - M (t + 1) ω)) ∂μ
      ≤ ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) ∂μ := by
  have hc : (1 : ℝ) ≤ 1 + 2 * d ^ 2 := by nlinarith [sq_nonneg d]
  have hm := measurable_of_martingale hM
  -- the multiplier known after `t` steps
  have hW : Measurable[ℱ t] (fun ω ↦ (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 - 2 * M t ω)) :=
    (measurable_pow_swingCount (mΩ := ℱ t) (fun s hs ↦ measurable_le_of_martingale hM hs) d _).mul
      (measurable_const.sub (measurable_const.mul (measurable_le_of_martingale hM le_rfl)))
  have horth := integral_sub_mul hM h01 (Nat.le_succ t) hW ((1 + 2 * d ^ 2) ^ t) (by
    filter_upwards [h01 t] with ω h
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 + 2 * d ^ 2) ^ swingCount M d t ω * |1 - 2 * M t ω|
        ≤ (1 + 2 * d ^ 2) ^ t * 1 :=
          mul_le_mul (pow_le_pow_right₀ hc (swingCount_le M d t ω))
            (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩) (abs_nonneg _) (by positivity)
      _ = (1 + 2 * d ^ 2) ^ t := mul_one _)
  have hφ : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → |1 + 4 * x * (1 - x)| ≤ 2 := fun x hx ↦ by
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (2 * x - 1)]
  have hI1 := integrable_pow_mul hM hc d t (g := fun ω ↦ 1 + 4 * M t ω * (1 - M t ω))
    (by have := hm t; fun_prop) 2
    (by
      filter_upwards [h01 t] with ω h; exact hφ _ h)
  have hI2 := integrable_pow_mul hM hc d t (g := fun ω ↦ (1 - 2 * M t ω) * (M (t + 1) ω - M t ω))
    ((measurable_const.sub (measurable_const.mul (hm t))).mul ((hm (t + 1)).sub (hm t))) 2 (by
      filter_upwards [h01 t, h01 (t + 1)] with ω h h'
      have ha : |1 - 2 * M t ω| ≤ 1 := abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
      have hb : |M (t + 1) ω - M t ω| ≤ 1 :=
        abs_le.2 ⟨by linarith [h.2, h'.1], by linarith [h.1, h'.2]⟩
      rw [abs_mul]
      nlinarith [abs_nonneg (1 - 2 * M t ω), abs_nonneg (M (t + 1) ω - M t ω)])
  have hI0 := integrable_pow_mul hM hc d (t + 1)
    (g := fun ω ↦ 1 + 4 * M (t + 1) ω * (1 - M (t + 1) ω)) (by have := hm (t + 1); fun_prop) 2
    (by
      filter_upwards [h01 (t + 1)] with ω h; exact hφ _ h)
  have hpt : ∀ᵐ ω ∂μ, (1 + 2 * d ^ 2) ^ swingCount M d (t + 1) ω *
      (1 + 4 * M (t + 1) ω * (1 - M (t + 1) ω)) ≤
      (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) +
        4 * ((1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 - 2 * M t ω) *
          (M (t + 1) ω - M t ω)) := by
    filter_upwards [h01 t, h01 (t + 1)] with ω h h'
    set x := M t ω
    set y := M (t + 1) ω
    have hpos : 0 ≤ (1 + 2 * d ^ 2) ^ swingCount M d t ω := by positivity
    have key : (1 + 2 * d ^ 2) ^ (if d ≤ |y - x| then 1 else 0) * (1 + 4 * y * (1 - y)) ≤
        (1 + 4 * x * (1 - x)) + 4 * ((1 - 2 * x) * (y - x)) := by
      split_ifs with hs
      · have hd2 : d ^ 2 ≤ (y - x) ^ 2 := by
          calc d ^ 2 ≤ |y - x| ^ 2 := pow_le_pow_left₀ hd hs 2
            _ = (y - x) ^ 2 := sq_abs _
        have hy : 1 + 4 * y * (1 - y) ≤ 2 := by nlinarith [sq_nonneg (2 * y - 1)]
        nlinarith [sq_nonneg d]
      · nlinarith [sq_nonneg (y - x)]
    rw [swingCount_succ, pow_add]
    calc (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 2 * d ^ 2) ^ (if d ≤ |y - x| then 1 else 0) *
          (1 + 4 * y * (1 - y))
        = (1 + 2 * d ^ 2) ^ swingCount M d t ω *
          ((1 + 2 * d ^ 2) ^ (if d ≤ |y - x| then 1 else 0) * (1 + 4 * y * (1 - y))) := by ring
      _ ≤ (1 + 2 * d ^ 2) ^ swingCount M d t ω *
          ((1 + 4 * x * (1 - x)) + 4 * ((1 - 2 * x) * (y - x))) :=
          mul_le_mul_of_nonneg_left key hpos
      _ = _ := by ring
  calc _ ≤ ∫ ω, ((1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) +
        4 * ((1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 - 2 * M t ω) *
          (M (t + 1) ω - M t ω))) ∂μ := by
        refine integral_mono_ae hI0 ((hI1.add (hI2.const_mul 4)).congr (ae_of_all _ fun ω ↦ ?_))
          hpt
        simp only [Pi.add_apply]
        ring
    _ = ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) ∂μ := by
      have e : ∀ ω, (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) +
          4 * ((1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 - 2 * M t ω) * (M (t + 1) ω - M t ω)) =
          (1 + 2 * d ^ 2) ^ swingCount M d t ω * (1 + 4 * M t ω * (1 - M t ω)) +
          4 * ((1 + 2 * d ^ 2) ^ swingCount M d t ω * ((1 - 2 * M t ω) * (M (t + 1) ω - M t ω)))
          := fun ω ↦ by ring
      simp_rw [e]
      rw [integral_add hI1 (hI2.const_mul 4), integral_const_mul]
      have : ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d t ω * ((1 - 2 * M t ω) *
          (M (t + 1) ω - M t ω)) ∂μ = 0 := by
        rw [← horth]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [this, mul_zero, add_zero]

/-- **For a martingale with values in $[0, 1]$ started at $p$ and every $d \ge 0$, the number $N$ of
steps of size at least $d$ up to any time satisfies
$\mathbb{E}(1 + 2d^2)^N \le 1 + 4p(1 - p) \le 2$, so that $N \ge n$ has probability at most
$(1 + 4p(1 - p))(1 + 2d^2)^{-n}$.** Let $(\Omega, \mathcal{F}, P)$ be a probability space with a
filtration $(\mathcal{F}_t)_{t \in \mathbb{N}}$, let $(M_t)_{t \in \mathbb{N}}$ be a real martingale
with respect to it such that $0 \le M_t \le 1$ almost surely for every $t$, and let $p$ be a real
number with $M_0 = p$ almost surely. Write $\mathbb{E}$ for the expectation. Let $d \ge 0$. For
$T \in \mathbb{N}$ let $N_d(T)$ be the number of times $t \in \{0, \dots, T-1\}$ with
$|M_{t+1} - M_t| \ge d$. Then for every $T \in \mathbb{N}$:

1. $\mathbb{E}(1 + 2d^2)^{N_d(T)} \le 1 + 4p(1 - p)$;
2. $1 + 4p(1 - p) \le 2$;
3. for every $n \in \mathbb{N}$, $P(N_d(T) \ge n) \le (1 + 4p(1 - p))/(1 + 2d^2)^n$.

For $d = 0$ the base $1 + 2d^2$ is $1$, and the bound of item 3 is at least $1$.

Source: derived here. -/
theorem many_swings_are_rare (hM : Martingale M ℱ μ)
    (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1) (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) {d : ℝ}
    (hd : 0 ≤ d) :
    ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d T ω ∂μ ≤ 1 + 4 * p * (1 - p) ∧
    1 + 4 * p * (1 - p) ≤ 2 ∧
    ∀ n : ℕ, μ.real {ω | n ≤ swingCount M d T ω} ≤ (1 + 4 * p * (1 - p)) / (1 + 2 * d ^ 2) ^ n := by
  have hc : (1 : ℝ) ≤ 1 + 2 * d ^ 2 := by nlinarith [sq_nonneg d]
  have hm := measurable_of_martingale hM
  -- the supermartingale bound
  have hZ : ∀ T : ℕ, ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d T ω *
      (1 + 4 * M T ω * (1 - M T ω)) ∂μ ≤ 1 + 4 * p * (1 - p) := by
    intro T
    induction T with
    | zero =>
      rw [integral_congr_ae (h0.mono fun ω (hω : M 0 ω = p) ↦ show
        (1 + 2 * d ^ 2) ^ swingCount M d 0 ω * (1 + 4 * M 0 ω * (1 - M 0 ω)) =
          1 + 4 * p * (1 - p) by simp [swingCount, hω])]
      simp
    | succ T ih => exact (integral_step hM h01 hd T).trans ih
  have hint := integrable_pow_swingCount hM hc d T
  have hkey : ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d T ω ∂μ ≤ 1 + 4 * p * (1 - p) := by
    refine (integral_mono_ae hint (integrable_pow_mul hM hc d T
      (g := fun ω ↦ 1 + 4 * M T ω * (1 - M T ω)) (by have := hm T; fun_prop) 2 ?_) ?_).trans
      (hZ T)
    · filter_upwards [h01 T] with ω h
      rw [abs_le]; constructor <;> nlinarith [h.1, h.2, sq_nonneg (2 * M T ω - 1)]
    · filter_upwards [h01 T] with ω h
      have : 1 ≤ 1 + 4 * M T ω * (1 - M T ω) := by nlinarith [h.1, h.2]
      have hpos : 0 ≤ (1 + 2 * d ^ 2) ^ swingCount M d T ω := by positivity
      nlinarith
  refine ⟨hkey, by nlinarith [sq_nonneg (2 * p - 1)], fun n ↦ ?_⟩
  have hcn : 0 < (1 + 2 * d ^ 2) ^ n := by positivity
  rw [le_div_iff₀ hcn, mul_comm]
  calc (1 + 2 * d ^ 2) ^ n * μ.real {ω | n ≤ swingCount M d T ω}
      ≤ (1 + 2 * d ^ 2) ^ n *
          μ.real {ω | (1 + 2 * d ^ 2) ^ n ≤ (1 + 2 * d ^ 2) ^ swingCount M d T ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono fun ω (h : n ≤ swingCount M d T ω) ↦
          pow_le_pow_right₀ hc h) hcn.le
    _ ≤ ∫ ω, (1 + 2 * d ^ 2) ^ swingCount M d T ω ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by positivity) hint _
    _ ≤ 1 + 4 * p * (1 - p) := hkey

/-- **For a martingale with values in $[0, 1]$ started at $p$ whose steps from inside $(0, 1)$ have
size exactly $d > 0$, the mean number $\mathbb{E}N$ of steps of size at least $d$ up to time $T$
satisfies $d^2\,\mathbb{E}N = p(1 - p) - \mathbb{E}[M_T(1 - M_T)]$ and, for $T \ge 1$,
$\mathbb{E}N \ge p(1 - p)(1 - 1/(4d^2T))/d^2$; if this holds at all times, $\mathbb{E}N$ tends to
$p(1 - p)/d^2$ as $T \to \infty$.** Let $(\Omega, \mathcal{F}, P)$ be a probability space with a
filtration $(\mathcal{F}_t)_{t \in \mathbb{N}}$, let $(M_t)_{t \in \mathbb{N}}$ be a real martingale
with respect to it such that $0 \le M_t \le 1$ almost surely for every $t$, and let $p$ be a real
number with $M_0 = p$ almost surely. Write $\mathbb{E}$ for the expectation. Let $d > 0$. For
$T \in \mathbb{N}$ let $N_d(T)$ be the number of times $t \in \{0, \dots, T-1\}$ with
$|M_{t+1} - M_t| \ge d$.

1. Let $T \in \mathbb{N}$, and suppose that for every $t < T$, almost surely, $0 < M_t < 1$ implies
   $|M_{t+1} - M_t| = d$. Then $d^2\,\mathbb{E}N_d(T) = p(1 - p) - \mathbb{E}[M_T(1 - M_T)]$, and,
   if moreover $T \ge 1$, then $\mathbb{E}N_d(T) \ge p(1 - p)(1 - 1/(4d^2T))/d^2$.
2. Suppose that for every $t \in \mathbb{N}$, almost surely, $0 < M_t < 1$ implies
   $|M_{t+1} - M_t| = d$. Then $\mathbb{E}N_d(T) \to p(1 - p)/d^2$ as $T \to \infty$.

Source: derived here, except that for the fair walk on $\{0, 1/m, \dots, 1\}$ started at $j/m$ and
stopped at $0$ and $1$, with integers $m \ge 1$ and $0 \le j \le m$ and with $d = 1/m$, the number
$N_d(T)$ is the number of steps before the walk stops, cut at $T$ (this identification is not
formalized), and the value $p(1 - p)/d^2 = j(m - j)$ of the limit in item 2 is the mean exit time of
this walk: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Exercise 11.22, p. 374, for the walk from the origin with barriers −d₁ and d₂,
d₁, d₂ ∈ ℕ (not read; unverified), with $d_1 = j$ and $d_2 = m - j$, after translation and scaling
by $m$. -/
theorem swings_of_a_walk (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) {d : ℝ} (hd : 0 < d) :
    (∀ T : ℕ, (∀ t < T, ∀ᵐ ω ∂μ, 0 < M t ω → M t ω < 1 → |M (t + 1) ω - M t ω| = d) →
      d ^ 2 * ∫ ω, (swingCount M d T ω : ℝ) ∂μ = p * (1 - p) - ∫ ω, M T ω * (1 - M T ω) ∂μ ∧
      (1 ≤ T → p * (1 - p) / d ^ 2 * (1 - 1 / (4 * d ^ 2 * T)) ≤
        ∫ ω, (swingCount M d T ω : ℝ) ∂μ)) ∧
    ((∀ t, ∀ᵐ ω ∂μ, 0 < M t ω → M t ω < 1 → |M (t + 1) ω - M t ω| = d) →
      Tendsto (fun T : ℕ ↦ ∫ ω, (swingCount M d T ω : ℝ) ∂μ) atTop (𝓝 (p * (1 - p) / d ^ 2))) := by
  have hm := measurable_of_martingale hM
  have hd2 : 0 < d ^ 2 := by positivity
  have hpart : ∀ T : ℕ, (∀ t < T, ∀ᵐ ω ∂μ, 0 < M t ω → M t ω < 1 → |M (t + 1) ω - M t ω| = d) →
      d ^ 2 * ∫ ω, (swingCount M d T ω : ℝ) ∂μ = p * (1 - p) - ∫ ω, M T ω * (1 - M T ω) ∂μ ∧
      (1 ≤ T → p * (1 - p) / d ^ 2 * (1 - 1 / (4 * d ^ 2 * T)) ≤
        ∫ ω, (swingCount M d T ω : ℝ) ∂μ) := by
    intro T hstep
    -- the almost sure facts used
    have hall : ∀ᵐ ω ∂μ, (∀ t, M t ω ∈ Set.Icc 0 1) ∧
        (∀ t, (M t ω = 0 → M (t + 1) ω = 0) ∧ (M t ω = 1 → M (t + 1) ω = 1)) ∧
        (∀ t < T, 0 < M t ω → M t ω < 1 → |M (t + 1) ω - M t ω| = d) := by
      have hs : ∀ᵐ ω ∂μ, ∀ t, t < T →
          (0 < M t ω → M t ω < 1 → |M (t + 1) ω - M t ω| = d) := by
        rw [ae_all_iff]; intro t
        by_cases ht : t < T
        · filter_upwards [hstep t ht] with ω h _ using h
        · exact ae_of_all _ fun ω h ↦ absurd h ht
      filter_upwards [ae_all_iff.2 h01, ae_all_iff.2 (ae_stays hM h01), hs] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    -- swings are the steps from inside `(0, 1)`
    have hswing : ∀ᵐ ω ∂μ, ∀ t < T, (d ≤ |M (t + 1) ω - M t ω| ↔ 0 < M t ω ∧ M t ω < 1) ∧
        (if d ≤ |M (t + 1) ω - M t ω| then d ^ 2 else 0) = (M (t + 1) ω - M t ω) ^ 2 := by
      filter_upwards [hall] with ω ⟨h1, h2, h3⟩ t ht
      by_cases hin : 0 < M t ω ∧ M t ω < 1
      · have hst := h3 t ht hin.1 hin.2
        refine ⟨⟨fun _ ↦ hin, fun _ ↦ hst.ge⟩, ?_⟩
        rw [ite_eq_left hst.ge, ← hst, sq_abs]
      · have hb : M t ω = 0 ∨ M t ω = 1 := by
          rcases (h1 t) with ⟨ha, hb⟩
          by_contra hc; push Not at hc
          exact hin ⟨lt_of_le_of_ne ha (Ne.symm hc.1), lt_of_le_of_ne hb hc.2⟩
        have hzero : M (t + 1) ω - M t ω = 0 := by
          rcases hb with hb | hb
          · rw [(h2 t).1 hb, hb, sub_self]
          · rw [(h2 t).2 hb, hb, sub_self]
        rw [hzero, abs_zero]
        refine ⟨⟨fun h ↦ absurd h (not_le.2 hd), fun h ↦ absurd h hin⟩, ?_⟩
        rw [ite_eq_right (not_le.2 hd)]; ring
    have hint : Integrable (fun ω ↦ (swingCount M d T ω : ℝ)) μ :=
      integrable_of_bound _ (measurable_swingCount (fun t _ ↦ hm t) d) T (ae_of_all _ fun ω ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast swingCount_le M d T ω)
    have hid : d ^ 2 * ∫ ω, (swingCount M d T ω : ℝ) ∂μ =
        p * (1 - p) - ∫ ω, M T ω * (1 - M T ω) ∂μ := by
      have e : d ^ 2 * ∫ ω, (swingCount M d T ω : ℝ) ∂μ =
          ∫ ω, ∑ t ∈ range T, (M (t + 1) ω - M t ω) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hswing] with ω hω
        rw [swingCount_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← (hω t (Finset.mem_range.1 ht)).2]
        split_ifs <;> ring
      rw [e, (total_of_squares hM h01 h0 T).1]
      linarith [integral_gap hM h01 h0 T]
    refine ⟨hid, fun hT ↦ ?_⟩
    -- the indicator of being inside `(0, 1)` at time `T`
    set A : Ω → ℝ := fun ω ↦ if 0 < M T ω ∧ M T ω < 1 then 1 else 0 with hA
    have hAm : Measurable A := Measurable.ite ((measurableSet_lt measurable_const (hm T)).inter
      (measurableSet_lt (hm T) measurable_const)) measurable_const measurable_const
    have hAint : Integrable A μ := integrable_of_bound _ hAm 1 (ae_of_all _ fun ω ↦ by
      simp only [hA]; split_ifs <;> simp)
    -- inside at time `T` means inside at every earlier time
    have hinside : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < M T ω ∧ M T ω < 1 → 0 < M t ω ∧ M t ω < 1 := by
      filter_upwards [hall] with ω h
      obtain ⟨h1, h2, -⟩ := h
      intro t ht hT'
      by_contra hc
      have hb : M t ω = 0 ∨ M t ω = 1 := by
        rcases (h1 t) with ⟨ha, hb⟩
        by_contra hc'; push Not at hc'
        exact hc ⟨lt_of_le_of_ne ha (Ne.symm hc'.1), lt_of_le_of_ne hb hc'.2⟩
      have : ∀ k, M (t + k) ω = M t ω := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rcases hb with hb | hb
          · rw [← add_assoc, (h2 (t + k)).1 (ih.trans hb), hb]
          · rw [← add_assoc, (h2 (t + k)).2 (ih.trans hb), hb]
      have hT2 := this (T - t)
      rw [Nat.add_sub_cancel' ht] at hT2
      rcases hb with hb | hb <;> rw [hT2, hb] at hT' <;> linarith [hT'.1, hT'.2]
    have h1 : (T : ℝ) * ∫ ω, A ω ∂μ ≤ ∫ ω, (swingCount M d T ω : ℝ) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hAint.const_mul _) hint ?_
      filter_upwards [hswing, hinside] with ω hω hin
      rw [swingCount_eq_sum]
      simp only [hA]
      split_ifs with h
      · rw [mul_one]
        calc (T : ℝ) = ∑ t ∈ range T, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun t ht ↦ by
            rw [ite_eq_left ((hω t (Finset.mem_range.1 ht)).1.2
              (hin t (Finset.mem_range.1 ht).le h))]
      · rw [mul_zero]
        exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num
    have h2 : ∫ ω, M T ω * (1 - M T ω) ∂μ ≤ (1 / 4) * ∫ ω, A ω ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae ?_ (hAint.const_mul _) ?_
      · exact integrable_of_bound _ ((hm T).mul (measurable_const.sub (hm T))) 1 (by
          filter_upwards [h01 T] with ω h
          rw [abs_of_nonneg (mul_nonneg h.1 (by linarith [h.2]))]
          nlinarith [h.1, h.2])
      · filter_upwards [h01 T] with ω h
        simp only [hA]
        split_ifs with hc
        · nlinarith [sq_nonneg (2 * M T ω - 1)]
        · have hb : M T ω = 0 ∨ M T ω = 1 := by
            by_contra hc'; push Not at hc'
            exact hc ⟨lt_of_le_of_ne h.1 (Ne.symm hc'.1), lt_of_le_of_ne h.2 hc'.2⟩
          rcases hb with hb | hb <;> simp [hb]
    have h3 := (mean_number_of_swings hM h01 h0 T hd).1
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hgap : ∫ ω, M T ω * (1 - M T ω) ∂μ ≤ p * (1 - p) / (4 * d ^ 2 * T) := by
      rw [le_div_iff₀ (by positivity)]
      have : (T : ℝ) * ∫ ω, A ω ∂μ ≤ p * (1 - p) / d ^ 2 := h1.trans h3
      rw [le_div_iff₀ hd2] at this
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * d ^ 2 * T)]
    have key : p * (1 - p) - p * (1 - p) / (4 * d ^ 2 * T) ≤
        d ^ 2 * ∫ ω, (swingCount M d T ω : ℝ) ∂μ := by rw [hid]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hd2]
    have e : p * (1 - p) * (1 - 1 / (4 * d ^ 2 * T)) =
        p * (1 - p) - p * (1 - p) / (4 * d ^ 2 * T) := by ring
    rw [e]
    linarith
  refine ⟨hpart, fun hstep ↦ ?_⟩
  have hlow : Tendsto (fun T : ℕ ↦ p * (1 - p) / d ^ 2 * (1 - 1 / (4 * d ^ 2 * T))) atTop
      (𝓝 (p * (1 - p) / d ^ 2)) := by
    have : Tendsto (fun T : ℕ ↦ 1 / (4 * d ^ 2 * (T : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have h := (tendsto_const_nhds (x := p * (1 - p) / d ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub this)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun T ↦ (mean_number_of_swings hM h01 h0 T hd).1)
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (hpart T fun t _ ↦ hstep t).2 hT

/-! ### The fair walk on a grid -/

-- The fair walk on `{0, …, m}` driven by the coins `ω 1, ω 2, …`, stopped at `0` and `m`.
private def walkNat (m j : ℕ) : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => j
  | t + 1, ω => if 0 < walkNat m j t ω ∧ walkNat m j t ω < m then
      (if ω (t + 1) then walkNat m j t ω + 1 else walkNat m j t ω - 1) else walkNat m j t ω

-- The walk stays in `{0, …, m}`.
private lemma walkNat_le {m j : ℕ} (hj : j ≤ m) (t : ℕ) (ω : ℕ → Bool) : walkNat m j t ω ≤ m := by
  induction t with
  | zero => exact hj
  | succ t ih =>
    simp only [walkNat]
    split_ifs <;> omega

-- The walk after `t` steps depends on the first `t` coins.
private lemma measurable_walkNat (m j t : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) t] (walkNat m j t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hc : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) (t + 1)]
        (fun ω : ℕ → Bool ↦ ω (t + 1)) := by
      change Measurable[MeasurableSpace.pi.comap (Preorder.restrictLe (t + 1))] _
      have hev : Measurable (fun x : Set.Iic (t + 1) → Bool ↦ x ⟨t + 1, Set.mem_Iic.2 le_rfl⟩) :=
        measurable_pi_apply _
      exact hev.comp (comap_measurable _)
    have hk := ih.mono ((Filtration.piLE (X := fun _ : ℕ ↦ Bool)).mono (Nat.le_succ t)) le_rfl
    let G : ℕ × Bool → ℕ := fun x ↦ if 0 < x.1 ∧ x.1 < m then
      (if x.2 then x.1 + 1 else x.1 - 1) else x.1
    have : walkNat m j (t + 1) = fun ω ↦ G (walkNat m j t ω, ω (t + 1)) := by
      funext ω; rfl
    rw [this]
    exact (measurable_of_countable G).comp (hk.prodMk hc)

-- The coin `t + 1` is independent of the first `t` coins.
private lemma indep_coin (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance)
      (Filtration.piLE (X := fun _ : ℕ ↦ Bool) t)
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) := by
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)).indepFun_finset {t + 1} (Finset.Iic t)
    (by simp) (fun i ↦ measurable_pi_apply i)
  rw [IndepFun_iff_Indep] at h
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine indep_of_indep_of_le_left h ?_
  have : (fun ω : ℕ → Bool ↦ ω (t + 1)) =
      (fun x : ({t + 1} : Finset ℕ) → Bool ↦ x ⟨t + 1, Finset.mem_singleton_self _⟩) ∘
        (fun ω (i : ({t + 1} : Finset ℕ)) ↦ id (ω i)) := by
    funext ω; rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

-- The sign of a fair coin has mean zero.
private lemma integral_sign (t : ℕ) :
    ∫ ω, (if ω (t + 1) then (1 : ℝ) else -1)
      ∂(Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) = 0 := by
  have h : ∫ ω, (if ω (t + 1) then (1 : ℝ) else -1)
      ∂(Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) =
      ∫ b, (if b then (1 : ℝ) else -1) ∂((Measure.infinitePi fun _ : ℕ ↦
        uniformOn (Set.univ : Set Bool)).map (fun ω ↦ ω (t + 1))) :=
    (integral_map (φ := fun ω : ℕ → Bool ↦ ω (t + 1)) (measurable_pi_apply (t + 1)).aemeasurable
      (measurable_of_countable
        (fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable).symm
  rw [h, Measure.infinitePi_map_eval, integral_fintype .of_finite, Fintype.sum_bool,
    measureReal_def, measureReal_def, uniformOn_univ, uniformOn_univ]
  simp

-- One step of the walk on the grid `{0, 1/m, …, 1}`.
private lemma walk_succ {m : ℕ} (hm : 1 ≤ m) (j t : ℕ) (ω : ℕ → Bool) :
    (walkNat m j (t + 1) ω : ℝ) / m = (walkNat m j t ω : ℝ) / m +
      (if 0 < walkNat m j t ω ∧ walkNat m j t ω < m then 1 / (m : ℝ) else 0) *
        (if ω (t + 1) then 1 else -1) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [walkNat]
  split_ifs with h1 h2
  · push_cast; field_simp
  · rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  all_goals simp

/-- **For integers $m \ge 1$ and $0 \le j \le m$, fair coin tosses carry a martingale with values in
$[0, 1]$, started at $j/m$, whose steps from inside $(0, 1)$ have size exactly $1/m$, and whose mean
number of steps of size at least $1/m$ up to time $T$ tends to $j(m - j)$ as $T \to \infty$.** Let
$\Omega$ be the set of sequences $\omega = (\omega_0, \omega_1, \dots)$ with values in a set of two
elements, with the product of the uniform laws (independent fair coin tosses), and let
$\mathcal{F}_t$ be the $\sigma$-algebra of the events that depend on $\omega_0, \dots, \omega_t$
only. Then there is a process $(W_t)_{t \in \mathbb{N}}$ on $\Omega$ such that:

1. $(W_t)$ is a martingale with respect to $(\mathcal{F}_t)$;
2. $0 \le W_t(\omega) \le 1$ for every $t$ and every $\omega$;
3. $W_0(\omega) = j/m$ for every $\omega$;
4. for every $t$ and every $\omega$, $0 < W_t(\omega) < 1$ implies
   $|W_{t+1}(\omega) - W_t(\omega)| = 1/m$;
5. if $N(T)$ is the number of times $t \in \{0, \dots, T-1\}$ with $|W_{t+1} - W_t| \ge 1/m$, then
   $\mathbb{E}N(T) \to j(m - j)$ as $T \to \infty$.

Source: derived here, except that the value $j(m - j)$ of the limit in item 5 is the mean exit time
of the fair walk on $\{0, 1/m, \dots, 1\}$ started at $j/m$ and stopped at $0$ and $1$, the process
constructed here, for which $N(T)$ is the number of steps before the walk stops, cut at $T$ (this
identification is not formalized): R. O'Donnell, [*Analysis of Boolean
Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 11.22, p. 374, for
the walk from the origin with barriers −d₁ and d₂, d₁, d₂ ∈ ℕ (not read; unverified), with $d_1 = j$
and $d_2 = m - j$, after translation and scaling by $m$. -/
theorem fair_walk (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    ∃ W : ℕ → (ℕ → Bool) → ℝ,
      Martingale W (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) ∧
      (∀ t ω, W t ω ∈ Set.Icc 0 1) ∧ (∀ ω, W 0 ω = j / m) ∧
      (∀ t ω, 0 < W t ω → W t ω < 1 → |W (t + 1) ω - W t ω| = 1 / m) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, (swingCount W (1 / m) T ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
        uniformOn (Set.univ : Set Bool))) atTop (𝓝 (j * (m - j))) := by
  set μ₀ := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool) with hμ₀
  set ℱ₀ := Filtration.piLE (X := fun _ : ℕ ↦ Bool) with hℱ₀
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set W : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦ (walkNat m j t ω : ℝ) / m with hW
  have hWm : ∀ t, Measurable[ℱ₀ t] (W t) := fun t ↦
    (measurable_from_nat.comp (measurable_walkNat m j t)).div_const _
  have h01 : ∀ t ω, W t ω ∈ Set.Icc 0 1 := fun t ω ↦
    ⟨by positivity, (div_le_one hm').2 (by exact_mod_cast walkNat_le hj t ω)⟩
  have hint : ∀ t, Integrable (W t) μ₀ := fun t ↦
    Integrable.of_bound ((hWm t).mono (ℱ₀.le t) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 t ω).1]; exact (h01 t ω).2)
  -- the martingale property
  have hmart : Martingale W ℱ₀ μ₀ := by
    refine martingale_nat (fun t ↦ (hWm t).stronglyMeasurable) hint fun t ↦ ?_
    set g : (ℕ → Bool) → ℝ := fun ω ↦
      if 0 < walkNat m j t ω ∧ walkNat m j t ω < m then 1 / (m : ℝ) else 0 with hg
    set sg : (ℕ → Bool) → ℝ := fun ω ↦ if ω (t + 1) then 1 else -1 with hsg
    have hset : MeasurableSet[ℱ₀ t] {ω | 0 < walkNat m j t ω ∧ walkNat m j t ω < m} :=
      (measurable_walkNat m j t) (MeasurableSet.of_discrete (s := {k : ℕ | 0 < k ∧ k < m}))
    have hgm : Measurable[ℱ₀ t] g := Measurable.ite hset measurable_const measurable_const
    have hsplit : W (t + 1) = W t + g * sg := funext fun ω ↦ by
      simp only [hW, hg, hsg, Pi.add_apply, Pi.mul_apply]
      exact walk_succ hm j t ω
    have hle1 : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance ≤
        MeasurableSpace.pi := (measurable_pi_apply (t + 1)).comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1))
        inferInstance] sg :=
      ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (comap_measurable (fun ω : ℕ → Bool ↦ ω (t + 1)))).stronglyMeasurable
    have hcs := condExp_indep_eq hle1 (ℱ₀.le t) hsm (indep_coin t)
    have hsint : Integrable sg μ₀ := Integrable.of_bound (hsm.mono hle1).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simp only [hsg]; split_ifs <;> simp)
    have hgb : ∀ᵐ ω ∂μ₀, ‖g ω‖ ≤ 1 / m := ae_of_all _ fun ω ↦ by
      simp only [hg]; split_ifs <;> simp
    have hgs : Integrable (g * sg) μ₀ := by
      refine Integrable.of_bound ((hgm.mono (ℱ₀.le t) le_rfl).mul
        (hsm.mono hle1).measurable).aestronglyMeasurable (1 / m) (ae_of_all _ fun ω ↦ ?_)
      simp only [hg, hsg, Pi.mul_apply]
      split_ifs <;> simp
    have hmul := condExp_stronglyMeasurable_mul_of_bound (ℱ₀.le t) hgm.stronglyMeasurable hsint
      (1 / m) hgb
    have hadd := condExp_add (m := ℱ₀ t) (hint t) hgs
    have hWt := condExp_of_stronglyMeasurable (ℱ₀.le t) (hWm t).stronglyMeasurable (hint t)
    rw [hsplit]
    filter_upwards [hadd, hmul, hcs] with ω h1 h2 h3
    rw [h1, hWt, Pi.add_apply, h2, Pi.mul_apply, h3]
    have : μ₀[sg] = 0 := integral_sign t
    rw [this, mul_zero, add_zero]
  have hstep : ∀ t ω, 0 < W t ω → W t ω < 1 → |W (t + 1) ω - W t ω| = 1 / m := by
    intro t ω h1 h2
    have hk1 : 0 < walkNat m j t ω := by
      have : (0 : ℝ) < walkNat m j t ω := by
        simpa [hW, div_pos_iff, hm', not_lt.2 hm'.le] using h1
      exact_mod_cast this
    have hk2 : walkNat m j t ω < m := by
      have : (walkNat m j t ω : ℝ) < m := by
        rw [hW] at h2; exact (div_lt_one hm').1 h2
      exact_mod_cast this
    simp only [hW]
    rw [walk_succ hm j t ω, ite_eq_left (show 0 < walkNat m j t ω ∧ walkNat m j t ω < m from
      ⟨hk1, hk2⟩)]
    split_ifs <;> simp [abs_of_pos hm']
  refine ⟨W, hmart, h01, fun ω ↦ by simp [hW, walkNat], hstep, ?_⟩
  have hlim := (swings_of_a_walk hmart (fun t ↦ ae_of_all _ (h01 t))
    (ae_of_all _ fun ω ↦ show W 0 ω = j / m by simp [hW, walkNat])
    (d := 1 / m) (by positivity)).2 (fun t ↦ ae_of_all _ (hstep t))
  convert hlim using 2
  field_simp

omit [IsProbabilityMeasure μ] in
-- The indicators of the first time at or above `a` add up to the indicator of reaching `a`.
private lemma sum_firstPassage (x : ℕ → ℝ) (a : ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), (if a ≤ x t ∧ ∀ s < t, x s < a then (1 : ℝ) else 0) =
      if ∃ t ≤ T, a ≤ x t then 1 else 0 := by
  classical
  split_ifs with h
  · have hex : ∃ t, a ≤ x t := ⟨h.choose, h.choose_spec.2⟩
    set t₀ := Nat.find hex with ht₀
    have ht₀T : t₀ ≤ T := (Nat.find_min' hex h.choose_spec.2).trans h.choose_spec.1
    rw [Finset.sum_eq_single_of_mem t₀ (Finset.mem_range.2 (Nat.lt_succ_of_le ht₀T))]
    · rw [ite_eq_left ⟨Nat.find_spec hex, fun s hs ↦ not_le.1 (Nat.find_min hex hs)⟩]
    · intro t _ ht
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact absurd h1 (not_le.2 (by simpa using Nat.find_min hex ht))
      · exact absurd (Nat.find_spec hex) (not_le.2 (h2 t₀ ht))
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact h ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 ht), h1⟩

omit [IsProbabilityMeasure μ] in
-- The set of paths that reach `a` before `T` is measurable.
private lemma measurableSet_reach (hM : Martingale M ℱ μ) (T : ℕ) (a : ℝ) :
    MeasurableSet {ω | ∃ t ≤ T, a ≤ M t ω} := by
  have : {ω | ∃ t ≤ T, a ≤ M t ω} = ⋃ t ∈ range (T + 1), {ω | a ≤ M t ω} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun t _ ↦
    measurableSet_le measurable_const (measurable_of_martingale hM t)

-- The lost leads, for a martingale with values in `[0, 1]`.
private lemma lost_lead_aux (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, (1 - M T ω) ∂μ ≤
      (1 - a) / a * ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, M T ω ∂μ ∧
    ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, (1 - M T ω) ∂μ ≤ p * (1 - a) / a ∧
    ((∀ᵐ ω ∂μ, M T ω = 0 ∨ M T ω = 1) →
      μ.real ({ω | ∃ t ≤ T, a ≤ M t ω} ∩ {ω | M T ω = 0}) ≤ p * (1 - a) / a) := by
  have hm := measurable_of_martingale hM
  set A := {ω | ∃ t ≤ T, a ≤ M t ω} with hA
  have hAm : MeasurableSet A := measurableSet_reach hM T a
  -- first passage at `t`
  set F : ℕ → Ω → ℝ := fun t ω ↦ if a ≤ M t ω ∧ ∀ s < t, M s ω < a then 1 else 0 with hF
  have hFm : ∀ t, Measurable[ℱ t] (F t) := fun t ↦ by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {ω | a ≤ M t ω ∧ ∀ s < t, M s ω < a} =
        {ω | a ≤ M t ω} ∩ ⋂ s ∈ range t, {ω | M s ω < a} := by
      ext ω; simp
    rw [this]
    exact (measurableSet_le measurable_const (measurable_le_of_martingale hM le_rfl)).inter
      (Finset.measurableSet_biInter _ fun s hs ↦ measurableSet_lt
        (measurable_le_of_martingale hM (Finset.mem_range.1 hs).le) measurable_const)
  have hFb : ∀ t ω, |F t ω| ≤ 1 := fun t ω ↦ by simp only [hF]; split_ifs <;> simp
  -- set integrals over `A` as sums over the first passage times
  have hset : ∀ g : Ω → ℝ, Measurable g → (∀ᵐ ω ∂μ, |g ω| ≤ 1) →
      ∫ ω in A, g ω ∂μ = ∑ t ∈ range (T + 1), ∫ ω, F t ω * g ω ∂μ := by
    intro g hg hgb
    rw [← integral_indicator hAm, ← integral_finsetSum _ fun t _ ↦ ?_]
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      change A.indicator g ω = ∑ t ∈ range (T + 1), F t ω * g ω
      rw [← Finset.sum_mul, hF]
      simp only
      rw [sum_firstPassage (fun t ↦ M t ω) a T]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, ite_eq_left (show ∃ t ≤ T, a ≤ M t ω from hω), one_mul]
      · rw [Set.indicator_of_notMem hω, ite_eq_right (show ¬∃ t ≤ T, a ≤ M t ω from hω),
          zero_mul]
    · refine integrable_of_bound _ (((hFm t).mono (ℱ.le t) le_rfl).mul hg) 1 ?_
      filter_upwards [hgb] with ω h
      rw [abs_mul]
      nlinarith [hFb t ω, abs_nonneg (F t ω), abs_nonneg (g ω)]
  -- the step at each first passage time
  have hper : ∀ t ≤ T, ∫ ω, F t ω * (1 - M T ω) ∂μ ≤ (1 - a) / a * ∫ ω, F t ω * M T ω ∂μ := by
    intro t ht
    have horth := integral_sub_mul hM h01 ht (hFm t) 1 (ae_of_all _ (hFb t))
    have hI : ∀ k : ℕ, Integrable (fun ω ↦ F t ω * M k ω) μ := fun k ↦
      integrable_of_bound _ (((hFm t).mono (ℱ.le t) le_rfl).mul (hm k)) 1 (by
        filter_upwards [h01 k] with ω h
        rw [abs_mul, abs_of_nonneg h.1]
        nlinarith [hFb t ω, abs_nonneg (F t ω), h.2])
    have hI1 : Integrable (fun ω ↦ F t ω) μ :=
      integrable_of_bound _ ((hFm t).mono (ℱ.le t) le_rfl) 1 (ae_of_all _ (hFb t))
    have e1 : ∫ ω, F t ω * (1 - M T ω) ∂μ = ∫ ω, F t ω ∂μ - ∫ ω, F t ω * M t ω ∂μ := by
      have : ∫ ω, F t ω * M T ω ∂μ = ∫ ω, F t ω * M t ω ∂μ := by
        have := horth
        rw [show (fun ω ↦ (M T ω - M t ω) * F t ω) =
          fun ω ↦ F t ω * M T ω - F t ω * M t ω from funext fun ω ↦ by ring,
          integral_sub (hI T) (hI t)] at this
        linarith
      rw [← this, ← integral_sub hI1 (hI T)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have e2 : ∫ ω, F t ω * M T ω ∂μ = ∫ ω, F t ω * M t ω ∂μ := by
      have := horth
      rw [show (fun ω ↦ (M T ω - M t ω) * F t ω) =
        fun ω ↦ F t ω * M T ω - F t ω * M t ω from funext fun ω ↦ by ring,
        integral_sub (hI T) (hI t)] at this
      linarith
    rw [e1, e2, ← integral_sub hI1 (hI t), ← integral_const_mul]
    refine integral_mono_ae (hI1.sub (hI t)) ((hI t).const_mul _) (ae_of_all _ fun ω ↦ ?_)
    simp only [hF]
    split_ifs with h
    · simp only [one_mul]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [h.1]
    · simp
  have hb1 : ∀ᵐ ω ∂μ, |1 - M T ω| ≤ 1 := by
    filter_upwards [h01 T] with ω h
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have hb2 : ∀ᵐ ω ∂μ, |M T ω| ≤ 1 := by
    filter_upwards [h01 T] with ω h
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have item1 : ∫ ω in A, (1 - M T ω) ∂μ ≤ (1 - a) / a * ∫ ω in A, M T ω ∂μ := by
    rw [hset (fun ω ↦ 1 - M T ω) (measurable_const.sub (hm T)) hb1, hset _ (hm T) hb2,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ hper t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
  have hca : 0 ≤ (1 - a) / a := div_nonneg (by linarith) ha.le
  have item2 : ∫ ω in A, (1 - M T ω) ∂μ ≤ p * (1 - a) / a := by
    have hle : ∫ ω in A, M T ω ∂μ ≤ p := by
      rw [← integral_eq hM h0 T]
      exact setIntegral_le_integral (hM.integrable T) (by
        filter_upwards [h01 T] with ω h; exact h.1)
    calc _ ≤ (1 - a) / a * ∫ ω in A, M T ω ∂μ := item1
      _ ≤ (1 - a) / a * p := mul_le_mul_of_nonneg_left hle hca
      _ = p * (1 - a) / a := by ring
  refine ⟨item1, item2, fun h01T ↦ ?_⟩
  have hB : MeasurableSet {ω | M T ω = 0} := measurableSet_eq_fun (hm T) measurable_const
  have : μ.real (A ∩ {ω | M T ω = 0}) = ∫ ω in A, (1 - M T ω) ∂μ := by
    rw [setIntegral_congr_ae hAm (h01T.mono fun ω hω _ ↦ show 1 - M T ω =
      Set.indicator {ω | M T ω = 0} (1 : Ω → ℝ) ω by
        rcases hω with hω | hω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | M T ω = 0} from hω)]; simp [hω]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | M T ω = 0} by simp [hω])]; simp [hω])]
    rw [integral_indicator_one hB, measureReal_restrict_apply hB, Set.inter_comm]
  rw [this]
  exact item2

/-- **For a martingale with values in $[0, 1]$ started at $p$, a time $T$, a level $0 < a \le 1$ and
the event $A$ that the martingale reaches $a$ by time $T$, the mean of $(1 - M_T)\mathbf{1}_A$ is at
most $(1 - a)/a$ times the mean of $M_T\mathbf{1}_A$ and at most $p(1 - a)/a$; if $M_T \in \{0, 1\}$
almost surely, the martingale reaches $a$ and ends at $0$ with probability at most $p(1 - a)/a$, and
for $0 \le b < 1$ it falls to $b$ by time $T$ and ends at $1$ with probability at most
$(1 - p)b/(1 - b)$.** Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t \in \mathbb{N}}$, let $(M_t)_{t \in \mathbb{N}}$ be a real martingale with
respect to it such that $0 \le M_t \le 1$ almost surely for every $t$, and let $p$ be a real number
with $M_0 = p$ almost surely. Write $\mathbb{E}$ for the expectation. Let $T \in \mathbb{N}$, let
$0 < a \le 1$ and let $A$ be the event that $M_t \ge a$ for some $t \le T$. Then:

1. $\mathbb{E}[(1 - M_T)\mathbf{1}_A] \le \frac{1 - a}{a}\,\mathbb{E}[M_T\mathbf{1}_A]$;
2. $\mathbb{E}[(1 - M_T)\mathbf{1}_A] \le p(1 - a)/a$;
3. if $M_T \in \{0, 1\}$ almost surely, then $P(A \cap \{M_T = 0\}) \le p(1 - a)/a$ and, for every
   $0 \le b < 1$, the event $B$ that $M_t \le b$ for some $t \le T$ satisfies
   $P(B \cap \{M_T = 1\}) \le (1 - p)b/(1 - b)$.

Source: Item 1 is Doob's maximal inequality for nonnegative submartingales, $a\,P(A) \le
\mathbb{E}[M_T\mathbf{1}_A]$, rearranged for this martingale; see R. Durrett, *Probability: Theory
and Examples*, 5th ed., Cambridge University Press, 2019 (not read; unverified). Item 2 follows
using $\mathbb{E}[M_T\mathbf{1}_A] \le p$. Item 3 also follows from the maximal inequality for
nonnegative supermartingales, $a\,P(A) \le p$, since under its terminal-value hypothesis $P(A \cap
\{M_T = 0\}) = P(A) - p$, and from the same inequality for $1 - M$: J. Ville, *Étude critique de la
notion de collectif* (1939) (not read; unverified); R. Durrett, *Probability: Theory and Examples*,
5th ed., Cambridge University Press, 2019, Exercise 4.8.2 (not read; unverified). -/
theorem lost_leads (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, (1 - M T ω) ∂μ ≤
      (1 - a) / a * ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, M T ω ∂μ ∧
    ∫ ω in {ω | ∃ t ≤ T, a ≤ M t ω}, (1 - M T ω) ∂μ ≤ p * (1 - a) / a ∧
    ((∀ᵐ ω ∂μ, M T ω = 0 ∨ M T ω = 1) →
      μ.real ({ω | ∃ t ≤ T, a ≤ M t ω} ∩ {ω | M T ω = 0}) ≤ p * (1 - a) / a ∧
      ∀ b : ℝ, 0 ≤ b → b < 1 →
        μ.real ({ω | ∃ t ≤ T, M t ω ≤ b} ∩ {ω | M T ω = 1}) ≤ (1 - p) * b / (1 - b)) := by
  obtain ⟨i1, i2, i3⟩ := lost_lead_aux hM h01 h0 T ha ha1
  refine ⟨i1, i2, fun h01T ↦ ⟨i3 h01T, fun b hb hb1 ↦ ?_⟩⟩
  -- the same bound for `1 - M` at the level `1 - b`
  have hM' : Martingale (fun t ω ↦ 1 - M t ω) ℱ μ := (martingale_const ℱ μ (1 : ℝ)).sub hM
  have h01' : ∀ t, ∀ᵐ ω ∂μ, 1 - M t ω ∈ Set.Icc 0 1 := fun t ↦ by
    filter_upwards [h01 t] with ω h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have h0' : ∀ᵐ ω ∂μ, 1 - M 0 ω = 1 - p := by
    filter_upwards [h0] with ω h; rw [h]
  have h3 := (lost_lead_aux (p := 1 - p) hM' h01' h0' T (a := 1 - b) (by linarith)
    (by linarith)).2.2 (by
      filter_upwards [h01T] with ω h
      rcases h with h | h
      · exact Or.inr (by rw [h]; ring)
      · exact Or.inl (by rw [h]; ring))
  have e1 : {ω | ∃ t ≤ T, 1 - b ≤ 1 - M t ω} ∩ {ω | 1 - M T ω = 0} =
      {ω | ∃ t ≤ T, M t ω ≤ b} ∩ {ω | M T ω = 1} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_le_sub_iff_left, sub_eq_zero]
    exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩
  rw [e1] at h3
  calc _ ≤ (1 - p) * (1 - (1 - b)) / (1 - b) := h3
    _ = (1 - p) * b / (1 - b) := by ring

end MathlibExt.Probability.Martingale.SwingsOfBoundedMartingale
