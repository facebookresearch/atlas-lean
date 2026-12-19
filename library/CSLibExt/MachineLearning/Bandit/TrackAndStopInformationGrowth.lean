/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopAllocation
public import CSLibExt.MachineLearning.Bandit.TrackAndStopStatistic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Growth of the Bernoulli pair statistic near the target proportions

Let $\mu$ be an interior Bernoulli instance with a unique best arm $a^*$ and let $w$ be sampling
proportions giving every arm positive weight. If every empirical mean is close to the
corresponding success probability and every arm's share of the $t$ samples is close to its
proportion under $w$, then every pair statistic of $a^*$ against another arm exceeds $t r$, for
any fixed $r$ below the information rate of $w$. At the optimal proportions the rate is the
reciprocal of the characteristic time.

* `exists_pos_lt_pairStatistic`: the statement for proportions with positive weights.
* `exists_pos_lt_pairStatistic_optimalAllocation`: the statement at the optimal proportions.

Source: A. Garivier and E. Kaufmann, Optimal Best Arm Identification with Fixed Confidence,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Theorem 14 (PDF p. 13) and
its proof in Appendix D.1 (PDF pp. 28–29: writes the stopping statistic as
$t\, g(\hat\mu(t), N(t)/t)$ on p. 28, and uses the continuity of $g$ and the definition of
$w^*(\mu)$ to get $\lim_{\epsilon \to 0} C^*_\epsilon(\mu) = T^*(\mu)^{-1}$ on p. 29); the explicit
neighbourhood for a single time $t$ is derived here.
-/

@[expose] public section

open Filter Topology
open MathlibExt.InformationTheory

namespace Cslib.MachineLearning.Bandit.TrackAndStop

/-! ### The real binary divergence and the pooled pair value -/

/-- The two-term binary divergence, written with `x * log x` terms. -/
private noncomputable def klr (x m : ℝ) : ℝ :=
  x * Real.log x - x * Real.log m + ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - m))

/-- The pooled pair value `u d(x, M) + v d(y, M)` at the pooled mean `M`. -/
private noncomputable def pairValue (x y u v : ℝ) : ℝ :=
  u * max (klr x ((u * x + v * y) / (u + v))) 0 + v * max (klr y ((u * x + v * y) / (u + v))) 0

private lemma coe_em (s f : ℕ) : (empiricalMean s f : ℝ) = s / ((s : ℝ) + f) := rfl

private lemma mul_log_div_eq (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.log_div hx hy]
    ring

private lemma toReal_bre (q m : unitInterval) (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    (binaryRelativeEntropy q m).toReal = max (klr q m) 0 := by
  have h0 : m = 0 → q = 0 := fun h => by
    subst h
    norm_num at hm0
  have h1 : m = 1 → q = 1 := fun h => by
    subst h
    norm_num at hm1
  rw [binaryRelativeEntropy_eq_ofReal q m h0 h1, ENNReal.toReal_ofReal', klr,
    mul_log_div_eq _ hm0.ne', mul_log_div_eq _ (sub_pos.2 hm1).ne']

private lemma pooled_mem_Ioo {x y u v : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hy1 : y < 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (u * x + v * y) / (u + v) ∧ (u * x + v * y) / (u + v) < 1 := by
  have huv : 0 < u + v := add_pos hu hv
  refine ⟨div_pos (add_pos (mul_pos hu hx0) (mul_pos hv hy0)) huv, (div_lt_one huv).2 ?_⟩
  nlinarith [mul_lt_mul_of_pos_left hx1 hu, mul_lt_mul_of_pos_left hy1 hv]

private lemma continuousAt_klr {X : Type*} [TopologicalSpace X] {g m : X → ℝ} {p : X}
    (hg : ContinuousAt g p) (hm : ContinuousAt m p) (hm0 : m p ≠ 0) (hm1 : 1 - m p ≠ 0) :
    ContinuousAt (fun q => klr (g q) (m q)) p := by
  have h1 : ContinuousAt (fun q => g q * Real.log (g q)) p :=
    Real.continuous_mul_log.continuousAt.comp hg
  have h2 : ContinuousAt (fun q => g q * Real.log (m q)) p := hg.mul (hm.log hm0)
  have h3 : ContinuousAt (fun q => (1 - g q) * Real.log (1 - g q)) p :=
    Real.continuous_mul_log.continuousAt.comp (continuousAt_const.sub hg)
  have h4 : ContinuousAt (fun q => (1 - g q) * Real.log (1 - m q)) p :=
    (continuousAt_const.sub hg).mul ((continuousAt_const.sub hm).log hm1)
  unfold klr
  exact (h1.sub h2).add (h3.sub h4)

private lemma continuousAt_pairValue {p : ℝ × ℝ × ℝ × ℝ} (huv : p.2.2.1 + p.2.2.2 ≠ 0)
    (hm0 : (p.2.2.1 * p.1 + p.2.2.2 * p.2.1) / (p.2.2.1 + p.2.2.2) ≠ 0)
    (hm1 : 1 - (p.2.2.1 * p.1 + p.2.2.2 * p.2.1) / (p.2.2.1 + p.2.2.2) ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => pairValue q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  have hM : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      (q.2.2.1 * q.1 + q.2.2.2 * q.2.1) / (q.2.2.1 + q.2.2.2)) p :=
    ContinuousAt.div₀ (by fun_prop) (by fun_prop) huv
  have hx : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.1) p := by fun_prop
  have hy : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.1) p := by fun_prop
  have hu : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) p := by fun_prop
  have hv : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) p := by fun_prop
  have k1 := continuousAt_klr hx hM hm0 hm1
  have k2 := continuousAt_klr hy hM hm0 hm1
  unfold pairValue
  exact (hu.mul (k1.max continuousAt_const)).add (hv.mul (k2.max continuousAt_const))

/-! ### A neighbourhood for one pair of arms -/

private lemma exists_pos_lt_pairStatistic_two {x₀ y₀ u₀ v₀ r : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < 1)
    (hy₀ : 0 < y₀) (hy₁ : y₀ < 1) (hyx : y₀ < x₀) (hu : 0 < u₀) (hv : 0 < v₀)
    (hr : r < pairValue x₀ y₀ u₀ v₀) :
    ∃ η > 0, ∀ s₁ f₁ s₂ f₂ t : ℕ, |(empiricalMean s₁ f₁ : ℝ) - x₀| < η →
      |(empiricalMean s₂ f₂ : ℝ) - y₀| < η → |((s₁ + f₁ : ℕ) : ℝ) / t - u₀| < η →
      |((s₂ + f₂ : ℕ) : ℝ) / t - v₀| < η → (t : ℝ) * r < pairStatistic s₁ f₁ s₂ f₂ := by
  obtain ⟨hM0, hM1⟩ := pooled_mem_Ioo hx₀ hx₁ hy₀ hy₁ hu hv
  have hcont := continuousAt_pairValue (p := (x₀, y₀, u₀, v₀)) (add_pos hu hv).ne' hM0.ne'
    (sub_pos.2 hM1).ne'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont (Ioi_mem_nhds hr))
  obtain ⟨η, hη0, hηε, hηg, hηu, hηv⟩ :
      ∃ η, 0 < η ∧ η ≤ ε ∧ η ≤ (x₀ - y₀) / 2 ∧ η ≤ u₀ ∧ η ≤ v₀ :=
    ⟨min ε (min ((x₀ - y₀) / 2) (min u₀ v₀)),
      lt_min hε (lt_min (by linarith) (lt_min hu hv)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨η, hη0, fun s₁ f₁ s₂ f₂ t h1 h2 h3 h4 => ?_⟩
  rw [abs_lt] at h1 h2 h3 h4
  push_cast at h3 h4
  have hq1 : 0 < ((s₁ : ℝ) + f₁) / t := by linarith [h3.1]
  have hq2 : 0 < ((s₂ : ℝ) + f₂) / t := by linarith [h4.1]
  have ht : (0 : ℝ) < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, Nat.cast_zero, div_zero] at hq1
      exact absurd hq1 (lt_irrefl 0)
    · exact_mod_cast h
  have hn₁ : (0 : ℝ) < s₁ + f₁ := (div_pos_iff_of_pos_right ht).1 hq1
  have hn₂ : (0 : ℝ) < s₂ + f₂ := (div_pos_iff_of_pos_right ht).1 hq2
  have hlt : (empiricalMean s₂ f₂ : ℝ) < empiricalMean s₁ f₁ := by linarith [h1.1, h2.2]
  have hs₁ : (0 : ℝ) < s₁ := by
    rcases Nat.eq_zero_or_pos s₁ with h | h
    · exfalso
      have e : (empiricalMean s₁ f₁ : ℝ) = 0 := by rw [coe_em, h, Nat.cast_zero, zero_div]
      linarith [unitInterval.nonneg (empiricalMean s₂ f₂)]
    · exact_mod_cast h
  have hf₂ : (0 : ℝ) < f₂ := by
    rcases Nat.eq_zero_or_pos f₂ with h | h
    · exfalso
      rw [h, Nat.cast_zero, add_zero] at hn₂
      have e : (empiricalMean s₂ f₂ : ℝ) = 1 := by
        rw [coe_em, h, Nat.cast_zero, add_zero, div_self hn₂.ne']
      linarith [unitInterval.le_one (empiricalMean s₁ f₁)]
    · exact_mod_cast h
  have hS : (0 : ℝ) < (s₁ : ℝ) + s₂ := add_pos_of_pos_of_nonneg hs₁ (Nat.cast_nonneg _)
  have hN : (0 : ℝ) < (s₁ : ℝ) + s₂ + ((f₁ : ℝ) + f₂) := by linarith
  have hm0 : 0 < (empiricalMean (s₁ + s₂) (f₁ + f₂) : ℝ) := by
    rw [coe_em]
    push_cast
    exact div_pos hS hN
  have hm1 : (empiricalMean (s₁ + s₂) (f₁ + f₂) : ℝ) < 1 := by
    rw [coe_em]
    push_cast
    rw [div_lt_one hN]
    linarith [(Nat.cast_nonneg f₁ : (0 : ℝ) ≤ f₁)]
  have hn : ¬(s₁ + f₁ = 0 ∨ s₂ + f₂ = 0) := by
    rintro (h | h)
    · have e : ((s₁ + f₁ : ℕ) : ℝ) = 0 := by rw [h, Nat.cast_zero]
      push_cast at e
      linarith
    · have e : ((s₂ + f₂ : ℕ) : ℝ) = 0 := by rw [h, Nat.cast_zero]
      push_cast at e
      linarith
  rw [pairStatistic, ite_eq_right hn, ite_eq_left hlt.le, one_mul, toReal_bre _ _ hm0 hm1,
    toReal_bre _ _ hm0 hm1]
  have hq : ((empiricalMean s₁ f₁ : ℝ), (empiricalMean s₂ f₂ : ℝ), ((s₁ : ℝ) + f₁) / t,
      ((s₂ : ℝ) + f₂) / t) ∈ Metric.ball (x₀, y₀, u₀, v₀) ε := by
    rw [Metric.mem_ball]
    simp only [Prod.dist_eq, Real.dist_eq]
    refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (max_lt (abs_lt.2 ⟨by linarith,
      by linarith⟩) (max_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩)))
  have hF : r < pairValue (empiricalMean s₁ f₁ : ℝ) (empiricalMean s₂ f₂ : ℝ)
      (((s₁ : ℝ) + f₁) / t) (((s₂ : ℝ) + f₂) / t) := hball hq
  have hM : (((s₁ : ℝ) + f₁) / t * (empiricalMean s₁ f₁ : ℝ) +
      ((s₂ : ℝ) + f₂) / t * (empiricalMean s₂ f₂ : ℝ)) /
        (((s₁ : ℝ) + f₁) / t + ((s₂ : ℝ) + f₂) / t) =
      (empiricalMean (s₁ + s₂) (f₁ + f₂) : ℝ) := by
    have ht' := ht.ne'
    have hn₁' := hn₁.ne'
    have hn₂' := hn₂.ne'
    have hN' := hN.ne'
    have hn12 : (s₁ : ℝ) + f₁ + ((s₂ : ℝ) + f₂) ≠ 0 := (add_pos hn₁ hn₂).ne'
    rw [coe_em, coe_em, coe_em]
    push_cast
    field_simp
    ring
  rw [pairValue, hM] at hF
  calc (t : ℝ) * r
      < t * (((s₁ : ℝ) + f₁) / t *
            max (klr (empiricalMean s₁ f₁) (empiricalMean (s₁ + s₂) (f₁ + f₂))) 0 +
          ((s₂ : ℝ) + f₂) / t *
            max (klr (empiricalMean s₂ f₂) (empiricalMean (s₁ + s₂) (f₁ + f₂))) 0) :=
        mul_lt_mul_of_pos_left hF ht
    _ = ((s₁ : ℝ) + f₁) *
            max (klr (empiricalMean s₁ f₁) (empiricalMean (s₁ + s₂) (f₁ + f₂))) 0 +
          ((s₂ : ℝ) + f₂) *
            max (klr (empiricalMean s₂ f₂) (empiricalMean (s₁ + s₂) (f₁ + f₂))) 0 := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ ht.ne',
          mul_div_cancel₀ _ ht.ne']

/-! ### The pooled pair terms of the information rate -/

private lemma pooledMean_mem {k : ℕ} (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (hw : ∀ a, 0 < w a) (b : Fin k) :
    0 < (μ.pooledMean w b : ℝ) ∧ (μ.pooledMean w b : ℝ) < 1 := by
  rw [μ.coe_pooledMean w b]
  exact pooled_mem_Ioo (μ.interior μ.best).1 (μ.interior μ.best).2 (μ.interior b).1
    (μ.interior b).2 (ENNReal.toReal_pos (hw μ.best).ne' (PMF.apply_ne_top _ _))
    (ENNReal.toReal_pos (hw b).ne' (PMF.apply_ne_top _ _))

private lemma pairTerm_ne_top {k : ℕ} (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (hw : ∀ a, 0 < w a) (b : Fin k) :
    w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w b) +
        w b * binaryRelativeEntropy (μ.prob b) (μ.pooledMean w b) ≠ ⊤ := by
  obtain ⟨hm0, hm1⟩ := pooledMean_mem μ w hw b
  have hfin : ∀ q : unitInterval, binaryRelativeEntropy q (μ.pooledMean w b) ≠ ⊤ := fun q => by
    have h0 : μ.pooledMean w b = 0 → q = 0 := fun h => by
      rw [h] at hm0
      norm_num at hm0
    have h1 : μ.pooledMean w b = 1 → q = 1 := fun h => by
      rw [h] at hm1
      norm_num at hm1
    rw [binaryRelativeEntropy_eq_ofReal q _ h0 h1]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hfin _),
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hfin _)⟩

private lemma toReal_pairTerm {k : ℕ} (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (hw : ∀ a, 0 < w a) (b : Fin k) :
    (w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w b) +
        w b * binaryRelativeEntropy (μ.prob b) (μ.pooledMean w b)).toReal =
      pairValue (μ.prob μ.best) (μ.prob b) (w μ.best).toReal (w b).toReal := by
  obtain ⟨hm0, hm1⟩ := pooledMean_mem μ w hw b
  have hsum := pairTerm_ne_top μ w hw b
  rw [ENNReal.add_ne_top] at hsum
  rw [ENNReal.toReal_add hsum.1 hsum.2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_bre _ _ hm0 hm1, toReal_bre _ _ hm0 hm1, μ.coe_pooledMean w b, pairValue]

private lemma toReal_allocationRate_le {k : ℕ} (μ : BernoulliIdentificationInstance k)
    (w : PMF (Fin k)) (hw : ∀ a, 0 < w a) {b : Fin k} (hb : b ≠ μ.best) :
    (μ.allocationRate w).toReal ≤
      pairValue (μ.prob μ.best) (μ.prob b) (w μ.best).toReal (w b).toReal := by
  rw [← toReal_pairTerm μ w hw b]
  refine ENNReal.toReal_mono (pairTerm_ne_top μ w hw b) ?_
  rw [μ.allocationRate_eq_iInf_pooledMean w]
  exact iInf_le (fun a : {a : Fin k // a ≠ μ.best} =>
    w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w a) +
      w a * binaryRelativeEntropy (μ.prob a) (μ.pooledMean w a)) ⟨b, hb⟩

/-! ### Main results -/

/-- **Growth of the pair statistics near positive proportions.** Let $\mu$ be a Bernoulli
instance with success probabilities $\mu_a \in (0, 1)$ and unique best arm $a^*$, let $w$ be
sampling proportions with $w_a > 0$ for every arm $a$, and let $r$ be a real number below the
information rate of $w$ (`allocationRate`). There is $\eta > 0$ with the following property.
Take successes $s_a$ and failures $f_a$ for each arm and a natural number $t$ with
$|\hat\mu_a - \mu_a| < \eta$ and $|(s_a + f_a)/t - w_a| < \eta$ for every arm $a$, where
$\hat\mu_a$ is the empirical mean of $s_a$ successes and $f_a$ failures (`empiricalMean`) and
$x/0 = 0$. Then for every arm $b \ne a^*$ the pair statistic of the counts of $a^*$ and $b$
(`pairStatistic`) is larger than $t r$.

Source: A. Garivier and E. Kaufmann, Optimal Best Arm Identification with Fixed Confidence,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix D.1, proof of
Theorem 14 (PDF p. 28: the stopping statistic equals $t\, g(\hat\mu(t), N(t)/t)$; PDF p. 29: the
continuity of $g$); the explicit neighbourhood for proportions with positive weights is derived
here. -/
theorem exists_pos_lt_pairStatistic {k : ℕ} (μ : BernoulliIdentificationInstance k)
    (w : PMF (Fin k)) (hw : ∀ a, 0 < w a) {r : ℝ} (hr : r < (μ.allocationRate w).toReal) :
    ∃ η > 0, ∀ (s f : Fin k → ℕ) (t : ℕ),
      (∀ a, |(empiricalMean (s a) (f a) : ℝ) - μ.prob a| < η) →
      (∀ a, |((s a + f a : ℕ) : ℝ) / t - (w a).toReal| < η) →
      ∀ b, b ≠ μ.best → (t : ℝ) * r < pairStatistic (s μ.best) (f μ.best) (s b) (f b) := by
  have key : ∀ b, b ≠ μ.best → ∃ η > 0, ∀ s₁ f₁ s₂ f₂ t : ℕ,
      |(empiricalMean s₁ f₁ : ℝ) - μ.prob μ.best| < η →
      |(empiricalMean s₂ f₂ : ℝ) - μ.prob b| < η →
      |((s₁ + f₁ : ℕ) : ℝ) / t - (w μ.best).toReal| < η →
      |((s₂ + f₂ : ℕ) : ℝ) / t - (w b).toReal| < η →
      (t : ℝ) * r < pairStatistic s₁ f₁ s₂ f₂ := fun b hb =>
    exists_pos_lt_pairStatistic_two (μ.interior μ.best).1 (μ.interior μ.best).2
      (μ.interior b).1 (μ.interior b).2 (Subtype.coe_lt_coe.2 (μ.uniqueBest b hb))
      (ENNReal.toReal_pos (hw μ.best).ne' (PMF.apply_ne_top _ _))
      (ENNReal.toReal_pos (hw b).ne' (PMF.apply_ne_top _ _))
      (hr.trans_le (toReal_allocationRate_le μ w hw hb))
  choose! η hη hηP using key
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨μ.best, Finset.mem_univ _⟩
  have hg : ∀ b, 0 < (if b = μ.best then (1 : ℝ) else η b) := fun b => by
    split_ifs with h
    exacts [one_pos, hη b h]
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf' hne
    (fun b => if b = μ.best then (1 : ℝ) else η b)
  refine ⟨Finset.univ.inf' hne (fun b => if b = μ.best then (1 : ℝ) else η b), ?_,
    fun s f t hs hf b hb => ?_⟩
  · rw [hc]
    exact hg c
  · have hle : Finset.univ.inf' hne (fun b => if b = μ.best then (1 : ℝ) else η b) ≤ η b :=
      (Finset.inf'_le (fun b => if b = μ.best then (1 : ℝ) else η b)
        (Finset.mem_univ b)).trans_eq (ite_eq_right hb)
    exact hηP b hb (s μ.best) (f μ.best) (s b) (f b) t ((hs _).trans_le hle)
      ((hs b).trans_le hle) ((hf _).trans_le hle) ((hf b).trans_le hle)

/-- **Growth of the pair statistics near the optimal proportions.** Let $\mu$ be a Bernoulli
instance with success probabilities $\mu_a \in (0, 1)$ and unique best arm $a^*$, with optimal
proportions $w^*$ (`optimalAllocation`) and characteristic time $T^*$ (`characteristicTime`),
and let $r < 1/T^*$, where $1/T^*$ is computed as a real number. There is $\eta > 0$ with the
following property. Take successes $s_a$ and failures $f_a$ for each arm and a natural number
$t$ with $|\hat\mu_a - \mu_a| < \eta$ and $|(s_a + f_a)/t - w^*_a| < \eta$ for every arm $a$,
where $\hat\mu_a$ is the empirical mean of $s_a$ successes and $f_a$ failures (`empiricalMean`)
and $x/0 = 0$. Then for every arm $b \ne a^*$ the pair statistic of the counts of $a^*$ and
$b$ (`pairStatistic`) is larger than $t r$.

Source: A. Garivier and E. Kaufmann, Optimal Best Arm Identification with Fixed Confidence,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix D.1, proof of
Theorem 14 (PDF p. 29: by continuity of $g$ and the definition of $w^*$,
$\lim_{\epsilon \to 0} C^*_\epsilon(\mu) = T^*(\mu)^{-1}$); the explicit neighbourhood for a single
time $t$ is derived here. -/
theorem exists_pos_lt_pairStatistic_optimalAllocation {k : ℕ}
    (μ : BernoulliIdentificationInstance k) {r : ℝ} (hr : r < μ.characteristicTime.toReal⁻¹) :
    ∃ η > 0, ∀ (s f : Fin k → ℕ) (t : ℕ),
      (∀ a, |(empiricalMean (s a) (f a) : ℝ) - μ.prob a| < η) →
      (∀ a, |((s a + f a : ℕ) : ℝ) / t - (μ.optimalAllocation a).toReal| < η) →
      ∀ b, b ≠ μ.best → (t : ℝ) * r < pairStatistic (s μ.best) (f μ.best) (s b) (f b) := by
  refine exists_pos_lt_pairStatistic μ μ.optimalAllocation μ.optimalAllocation_pos ?_
  rwa [μ.characteristicTime_eq_inv_allocationRate_optimalAllocation, ENNReal.toReal_inv,
    inv_inv] at hr

end Cslib.MachineLearning.Bandit.TrackAndStop
