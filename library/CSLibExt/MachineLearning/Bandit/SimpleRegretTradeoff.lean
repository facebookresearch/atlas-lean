/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SimpleRegret.Basic
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior

/-!
# Simple regret against cumulative regret

A forecaster for a stochastic bandit pulls arms and then recommends one. Its cumulative regret
counts the rewards lost while pulling, and its simple regret the gap of the recommended arm. A
forecaster whose cumulative regret is small cannot have a small simple regret on every bandit: on
one of two bandits that differ by the exchange of two arms, its simple regret is at least
$(\Delta/2) q^{R/\mu_l}$, where $R$ is its cumulative regret on a third bandit in which these two
arms always pay $0$.

## Main statements

* `max_simpleRegret_ge`: the bound for reward laws with an atom of mass at least $q$ at $0$ on
  the two exchanged arms.
* `max_simpleRegret_bernoulli_ge`: the bound for Bernoulli arms, with $q = 1 - \mu_i$, the form
  $(\Delta/2) e^{-D \varepsilon}$ when the cumulative regret is at most $C \varepsilon$, and an
  exponential lower bound in the number of rounds for every forecaster.

## References

* [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
  bandits* (Section 3: Theorem 1, Corollary 1 and the proof of Theorem 1, pp. 6–10)][pure2011bubeck]
  (read: Section 3)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace Cslib.MachineLearning.SimpleRegret

variable {k : ℕ}

/-! ### Domination of canonical laws -/

-- If every reward law of `ν` dominates `c a` times that of `ν₀`, the canonical law of `ν`
-- dominates that of `ν₀` weighted by the product of the factors of the arms pulled.
private theorem lintegral_mul_prod_le {ν ν₀ : StochasticBandit k} (π : Policy k)
    (c : Fin k → ℝ≥0∞) (hc : ∀ a, c a • ν₀.law a ≤ ν.law a) (n : ℕ) :
    ∀ f : History k n → ℝ≥0∞, Measurable f →
      ∫⁻ h, f h * ∏ t, c (h t).1 ∂canonicalLaw ν₀ π n ≤ ∫⁻ h, f h ∂canonicalLaw ν π n := by
  have hcm : Measurable c := measurable_of_finite c
  have hw : ∀ m, Measurable fun h : History k m ↦ ∏ t, c (h t).1 := fun m ↦
    Finset.measurable_prod _ fun t _ ↦ hcm.comp (measurable_pi_apply t).fst
  have hfw : ∀ m (g : History k m → ℝ≥0∞), Measurable g →
      Measurable fun h ↦ g h * ∏ t, c (h t).1 := fun m g hg ↦ hg.mul (hw m)
  induction n with
  | zero =>
    intro f hf
    rw [canonicalLaw_zero, canonicalLaw_zero, lintegral_dirac' _ (hfw 0 f hf),
      lintegral_dirac' _ hf]
    simp
  | succ n ih =>
    intro f hf
    have hs := History.measurable_snoc (k := k) n
    have hfs : Measurable fun p : (History k n × Fin k) × ℝ ↦ f (Fin.snoc p.1.1 (p.1.2, p.2)) :=
      hf.comp hs
    have hfws : Measurable fun p : (History k n × Fin k) × ℝ ↦
        f (Fin.snoc p.1.1 (p.1.2, p.2)) *
          ∏ t, c ((Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1)) t).1 :=
      (hfw (n + 1) f hf).comp hs
    have hinner : Measurable fun p : History k n × Fin k ↦
        ∫⁻ x, f (Fin.snoc p.1 (p.2, x)) ∂ν.rewardKernel n p :=
      hfs.lintegral_kernel_prod_right'
    have hinner₀ : Measurable fun p : History k n × Fin k ↦
        ∫⁻ x, f (Fin.snoc p.1 (p.2, x)) *
          ∏ t, c ((Fin.snoc p.1 (p.2, x) : History k (n + 1)) t).1 ∂ν₀.rewardKernel n p :=
      hfws.lintegral_kernel_prod_right'
    let G : History k n → ℝ≥0∞ := fun h ↦
      ∫⁻ a, ∫⁻ x, f (Fin.snoc h (a, x)) ∂ν.rewardKernel n (h, a) ∂π.kernel n h
    have hG : Measurable G := hinner.lintegral_kernel_prod_right'
    have hR : ∫⁻ h, f h ∂canonicalLaw ν π (n + 1) = ∫⁻ h, G h ∂canonicalLaw ν π n := by
      rw [canonicalLaw_succ, lintegral_map hf hs, Measure.lintegral_compProd hfs,
        Measure.lintegral_compProd hinner]
    have hL : ∫⁻ h, f h * ∏ t, c (h t).1 ∂canonicalLaw ν₀ π (n + 1) =
        ∫⁻ h, ∫⁻ a, ∫⁻ x, f (Fin.snoc h (a, x)) * ((∏ t, c (h t).1) * c a)
          ∂ν₀.rewardKernel n (h, a) ∂π.kernel n h ∂canonicalLaw ν₀ π n := by
      rw [canonicalLaw_succ, lintegral_map (hfw (n + 1) f hf) hs,
        Measure.lintegral_compProd hfws, Measure.lintegral_compProd hinner₀]
      refine lintegral_congr fun h ↦ lintegral_congr fun a ↦ lintegral_congr fun x ↦ ?_
      simp [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hR, hL]
    calc _ ≤ ∫⁻ h, G h * ∏ t, c (h t).1 ∂canonicalLaw ν₀ π n := by
          refine lintegral_mono fun h ↦ ?_
          calc ∫⁻ a, ∫⁻ x, f (Fin.snoc h (a, x)) * ((∏ t, c (h t).1) * c a)
                ∂ν₀.rewardKernel n (h, a) ∂π.kernel n h
              ≤ ∫⁻ a, (∫⁻ x, f (Fin.snoc h (a, x)) ∂ν.rewardKernel n (h, a)) *
                  ∏ t, c (h t).1 ∂π.kernel n h := by
                refine lintegral_mono fun a ↦ ?_
                have hm : Measurable fun x : ℝ ↦ f (Fin.snoc h (a, x)) :=
                  hfs.comp (measurable_prodMk_left (x := ((h, a) : History k n × Fin k)))
                rw [lintegral_mul_const _ hm]
                simp only [StochasticBandit.rewardKernel_apply]
                calc (∫⁻ x, f (Fin.snoc h (a, x)) ∂ν₀.law a) * ((∏ t, c (h t).1) * c a)
                    = (c a * ∫⁻ x, f (Fin.snoc h (a, x)) ∂ν₀.law a) * ∏ t, c (h t).1 := by
                      ring
                  _ ≤ (∫⁻ x, f (Fin.snoc h (a, x)) ∂ν.law a) * ∏ t, c (h t).1 := by
                      gcongr
                      rw [← smul_eq_mul, ← lintegral_smul_measure]
                      exact lintegral_mono' (hc a) le_rfl
            _ = G h * ∏ t, c (h t).1 := lintegral_mul_const _ (measurable_of_countable _)
      _ ≤ ∫⁻ h, G h ∂canonicalLaw ν π n := ih G hG


/-! ### Auxiliary facts -/

-- With the factor `q` on the arms `i` and `j` and `1` on the others, the weight of a history is
-- `q` to the number of pulls of `i` and `j`.
private theorem prod_weight {i j : Fin k} (hij : i ≠ j) (q : ℝ≥0∞) {n : ℕ} (h : History k n) :
    ∏ t, (if (h t).1 = i ∨ (h t).1 = j then q else 1) = q ^ (pullCount i h + pullCount j h) := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_or, card_union_of_disjoint]
  · rfl
  · rw [disjoint_filter]
    intro t _ h1 h2
    exact hij (h1.symm.trans h2)

-- A measure with mass at least `q` at `0` dominates `q` times the point mass at `0`.
private theorem smul_dirac_le {μ : Measure ℝ} {q : ℝ} (hq : q ≤ μ.real {0}) :
    ENNReal.ofReal q • Measure.dirac (0 : ℝ) ≤ μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    calc ENNReal.ofReal q ≤ μ {0} := ENNReal.ofReal_le_of_le_toReal hq
      _ ≤ μ s := measure_mono (Set.singleton_subset_iff.2 h0)
  · rw [Set.indicator_of_notMem h0, mul_zero]
    exact bot_le

-- Jensen's inequality for `t ↦ q ^ t` with `0 ≤ q ≤ 1` and a bounded nonnegative variable.
private theorem rpow_integral_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω) {B : ℝ}
    (hTB : ∀ ω, T ω ≤ B) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ (∫ ω, T ω ∂P) ≤ ∫ ω, q ^ T ω ∂P := by
  have hTi : Integrable T P := Integrable.of_mem_Icc 0 B hT.aemeasurable
    (ae_of_all _ fun ω ↦ ⟨hT0 ω, hTB ω⟩)
  have hpm : Measurable fun ω ↦ q ^ T ω := (measurable_const.pow hT)
  have hpi : Integrable (fun ω ↦ q ^ T ω) P := Integrable.of_mem_Icc 0 1 hpm.aemeasurable
    (ae_of_all _ fun ω ↦ ⟨Real.rpow_nonneg hq0 _, Real.rpow_le_one hq0 hq1 (hT0 ω)⟩)
  rcases hq0.eq_or_lt with rfl | hq
  · by_cases hE : ∫ ω, T ω ∂P = 0
    · have hae : T =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hT0 hTi).1 hE
      rw [hE, Real.rpow_zero]
      have : (fun ω ↦ (0 : ℝ) ^ T ω) =ᵐ[P] fun _ ↦ 1 := by
        filter_upwards [hae] with ω hω
        rw [hω, Pi.zero_apply, Real.rpow_zero]
      rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
    · have hpos : 0 < ∫ ω, T ω ∂P := lt_of_le_of_ne (integral_nonneg hT0) (Ne.symm hE)
      rw [Real.zero_rpow hpos.ne']
      exact integral_nonneg fun ω ↦ Real.rpow_nonneg le_rfl _
  · set a := (∫ ω, T ω ∂P) * Real.log q
    have hpt : ∀ ω, Real.exp a * (1 + (T ω * Real.log q - a)) ≤ q ^ T ω := by
      intro ω
      rw [Real.rpow_def_of_pos hq, mul_comm (Real.log q)]
      have := Real.add_one_le_exp (T ω * Real.log q - a)
      rw [Real.exp_sub] at this
      have hea := Real.exp_pos a
      rw [le_div_iff₀ hea] at this
      linarith
    have hfun : (fun ω ↦ Real.exp a * (1 + (T ω * Real.log q - a))) =
        fun ω ↦ (Real.exp a * Real.log q) * T ω + Real.exp a * (1 - a) := by
      ext ω
      ring
    have hI : ∫ ω, Real.exp a * (1 + (T ω * Real.log q - a)) ∂P = Real.exp a := by
      rw [hfun, integral_add (hTi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      simp only [a]
      ring
    calc q ^ (∫ ω, T ω ∂P) = ∫ ω, Real.exp a * (1 + (T ω * Real.log q - a)) ∂P := by
          rw [hI, Real.rpow_def_of_pos hq, mul_comm (Real.log q)]
      _ ≤ ∫ ω, q ^ T ω ∂P := by
          refine integral_mono ?_ hpi hpt
          rw [hfun]
          exact (hTi.const_mul _).add (integrable_const _)

/-! ### Simple regret -/

-- The expected simple regret is at least `Δ` times the probability that the recommended arm is
-- not `i`, when every other arm has a mean at most `μ_i - Δ`.
private theorem mul_toReal_le_integral_simpleRegret [NeZero k] (ν : StochasticBandit k)
    (F : Forecaster k) (n : ℕ) {i : Fin k} {Δ : ℝ} (hΔ : ∀ a ≠ i, ν.mean a ≤ ν.mean i - Δ) :
    Δ * (∫⁻ h, F.recommendation n h {i}ᶜ ∂canonicalLaw ν F.allocation n).toReal ≤
      ∫ x, simpleRegret ν x ∂forecastLaw ν F n := by
  have hS : MeasurableSet {x : History k n × Fin k | x.2 ≠ i} :=
    measurable_snd (measurableSet_singleton i).compl
  have hP : forecastLaw ν F n {x | x.2 ≠ i} =
      ∫⁻ h, F.recommendation n h {i}ᶜ ∂canonicalLaw ν F.allocation n := by
    rw [forecastLaw, Measure.compProd_apply hS]
    rfl
  rw [← hP, ← measureReal_def, ← integral_indicator_one hS, ← integral_const_mul]
  refine integral_mono (((integrable_const (1 : ℝ)).indicator hS).const_mul Δ)
    (integrable_simpleRegret ν _) fun x ↦ ?_
  by_cases hx : x.2 = i
  · have hx' : x ∉ {x : History k n × Fin k | x.2 ≠ i} := fun h ↦ h hx
    rw [Set.indicator_of_notMem hx', mul_zero]
    exact simpleRegret_nonneg ν x
  · have hx' : x ∈ {x : History k n × Fin k | x.2 ≠ i} := hx
    rw [Set.indicator_of_mem hx', Pi.one_apply, mul_one, simpleRegret]
    linarith [hΔ x.2 hx, ν.mean_le_maxMean i]


/-! ### The trade-off -/

/-- **A forecaster with small cumulative regret has a large simple regret on one of two orderings of
the arms.** Let $k$ arms be given, numbered $0, \dots, k - 1$, arm $a$ with a reward law $P_a$ on
$\mathbb{R}$ of finite mean $\mu_a$, and let $i$, $j$ and $l$ be three distinct arms with
$\mu_l > 0$. Let $\Delta$ be a real number with $\mu_a \le \mu_i - \Delta$ for every arm $a \ne i$,
and let $q \ge 0$ with $P_i(\{0\}) \ge q$ and $P_j(\{0\}) \ge q$. Besides the bandit $\nu$ with the
laws $P_a$, consider the bandit $\nu'$ in which the laws of $i$ and $j$ are exchanged, and the
bandit $\nu^0$ in which $i$ and $j$ always pay $0$ and every other arm $a$ keeps the law $P_a$. A
forecaster pulls in each round an arm drawn from a law that depends on the earlier arms and rewards,
and after $n \ge 0$ rounds recommends an arm $J_n$, drawn from a probability distribution that
depends on the history of the $n$ rounds. Let $r_n$ and $r'_n$ be its expected simple regrets
$\mathbb{E}[\mu^* - \mu_{J_n}]$ on $\nu$ and on $\nu'$, where $\mu^*$ is the largest mean of the
bandit, and let $R_n^0 = n \mu^{0*} - \mathbb{E}[\sum_{t \le n} X_t]$ be the cumulative regret of
its pulls on $\nu^0$, where $\mu^{0*}$ is the largest mean of $\nu^0$ and $X_t$ the reward of round
$t$. Then

$$ \max(r_n, r'_n) \ge \frac{\Delta}{2} \, q^{R_n^0 / \mu_l}. $$

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
bandits* (Theorem 1 and its proof, pp. 6–10)][pure2011bubeck] (read: Section 3), for Bernoulli laws,
with the best and the worst arm in place of $i$ and $j$ and all the orderings of the arms. The proof
uses the ideas of that proof: the change of measure on the histories in which an arm only pays $0$
(Step 4), Jensen's inequality and the bound of the number of pulls by the regret (Steps 3 and 4),
and the pairing of two orderings (Step 5). It compares each of $\nu$ and $\nu'$ once with $\nu^0$.
Two steps there are not used, since they can fail when the number of pulls of an arm is random: Step
2 (p. 8) replaces the law of the history, given that an arm has only paid $0$, by its law when this
arm always pays $0$, and Step 3 (p. 9) computes the probability that an arm only pays $0$ as if the
number of pulls of this arm did not depend on its rewards. Derived here: the bound for any laws with
an atom at $0$, with two orderings. -/
theorem max_simpleRegret_ge [NeZero k] {ν ν' ν₀ : StochasticBandit k} (hν : ν.HasFiniteMeans)
    {i j l : Fin k} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (h' : ∀ a, ν'.law a = ν.law (Equiv.swap i j a))
    (h₀ : ∀ a, ν₀.law a = if a = i ∨ a = j then Measure.dirac 0 else ν.law a)
    {Δ q : ℝ} (hΔ : ∀ a ≠ i, ν.mean a ≤ ν.mean i - Δ) (hq : 0 ≤ q)
    (hqi : q ≤ (ν.law i).real {0}) (hqj : q ≤ (ν.law j).real {0}) (hl : 0 < ν.mean l)
    (F : Forecaster k) (n : ℕ) :
    Δ / 2 * q ^ (regret ν₀ F.allocation n / ν.mean l) ≤
      max (∫ x, simpleRegret ν x ∂forecastLaw ν F n)
        (∫ x, simpleRegret ν' x ∂forecastLaw ν' F n) := by
  classical
  have hS : 0 ≤ ∫ x, simpleRegret ν x ∂forecastLaw ν F n :=
    integral_nonneg fun x ↦ simpleRegret_nonneg ν x
  have hS' : 0 ≤ ∫ x, simpleRegret ν' x ∂forecastLaw ν' F n :=
    integral_nonneg fun x ↦ simpleRegret_nonneg ν' x
  rcases lt_or_ge Δ 0 with hΔ0 | hΔ0
  · have : Δ / 2 * q ^ (regret ν₀ F.allocation n / ν.mean l) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hq _)
    exact this.trans (hS.trans (le_max_left _ _))
  set π := F.allocation
  set κ := F.recommendation n
  have hq1 : q ≤ 1 := hqi.trans measureReal_le_one
  -- the means of the exchanged bandit
  have hmean' : ∀ a, ν'.mean a = ν.mean (Equiv.swap i j a) := fun a ↦ by
    simp only [StochasticBandit.mean, h' a]
  have hΔ' : ∀ a ≠ j, ν'.mean a ≤ ν'.mean j - Δ := by
    intro a ha
    rw [hmean', hmean', Equiv.swap_apply_right]
    refine hΔ _ fun h ↦ ha ?_
    rw [← (Equiv.swap i j).apply_symm_apply a, Equiv.symm_swap, h, Equiv.swap_apply_left]
  -- the factors of the change of measure
  let c : Fin k → ℝ≥0∞ := fun a ↦ if a = i ∨ a = j then ENNReal.ofReal q else 1
  have hc : ∀ a, c a • ν₀.law a ≤ ν.law a := by
    intro a
    by_cases ha : a = i ∨ a = j
    · simp only [c, h₀ a, ha, ↓reduceIte]
      rcases ha with rfl | rfl
      · exact smul_dirac_le hqi
      · exact smul_dirac_le hqj
    · simp [c, h₀ a, ha]
  have hc' : ∀ a, c a • ν₀.law a ≤ ν'.law a := by
    intro a
    by_cases ha : a = i ∨ a = j
    · simp only [c, h₀ a, ha, ↓reduceIte, h' a]
      rcases ha with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact smul_dirac_le hqj
      · rw [Equiv.swap_apply_right]
        exact smul_dirac_le hqi
    · push Not at ha
      simp [c, h₀ a, h' a, ha.1, ha.2, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  -- the weight is `q` to the number of pulls of `i` and `j`
  let N : History k n → ℕ := fun h ↦ pullCount i h + pullCount j h
  have hw : ∀ h : History k n, ∏ t, c (h t).1 = ENNReal.ofReal (q ^ N h) := fun h ↦ by
    rw [prod_weight hij, ENNReal.ofReal_pow hq]
  have hNm : Measurable N := (measurable_pullCount i).add (measurable_pullCount j)
  have hNle : ∀ h, (N h : ℝ) ≤ 2 * n := fun h ↦ by
    have := pullCount_le i h
    have := pullCount_le j h
    simp only [N]
    push_cast
    linarith [(Nat.cast_le (α := ℝ)).2 (pullCount_le i h),
      (Nat.cast_le (α := ℝ)).2 (pullCount_le j h)]
  -- the two probabilities of not recommending the best arm
  have hκi : Measurable fun h ↦ κ h {i}ᶜ := κ.measurable_coe (measurableSet_singleton i).compl
  have hκj : Measurable fun h ↦ κ h {j}ᶜ := κ.measurable_coe (measurableSet_singleton j).compl
  have hA := lintegral_mul_prod_le π c hc n _ hκi
  have hA' := lintegral_mul_prod_le π c hc' n _ hκj
  set A := ∫⁻ h, κ h {i}ᶜ ∂canonicalLaw ν π n
  set A' := ∫⁻ h, κ h {j}ᶜ ∂canonicalLaw ν' π n
  have hAfin : A ≠ ∞ := ne_top_of_le_ne_top (b := ∫⁻ _h, 1 ∂canonicalLaw ν π n)
    (by simp) (lintegral_mono fun h ↦ prob_le_one)
  have hA'fin : A' ≠ ∞ := ne_top_of_le_ne_top (b := ∫⁻ _h, 1 ∂canonicalLaw ν' π n)
    (by simp) (lintegral_mono fun h ↦ prob_le_one)
  have hsum : ∫⁻ h, ENNReal.ofReal (q ^ N h) ∂canonicalLaw ν₀ π n ≤ A + A' := by
    calc ∫⁻ h, ENNReal.ofReal (q ^ N h) ∂canonicalLaw ν₀ π n
        ≤ ∫⁻ h, κ h {i}ᶜ * ∏ t, c (h t).1 + κ h {j}ᶜ * ∏ t, c (h t).1
            ∂canonicalLaw ν₀ π n := by
          refine lintegral_mono fun h ↦ ?_
          rw [← add_mul, hw]
          have h1 : (1 : ℝ≥0∞) ≤ κ h {i}ᶜ + κ h {j}ᶜ := by
            calc (1 : ℝ≥0∞) = κ h ({i}ᶜ ∪ {j}ᶜ) := by
                  rw [← Set.compl_inter, Set.singleton_inter_eq_empty.2 hij, Set.compl_empty,
                    measure_univ]
              _ ≤ κ h {i}ᶜ + κ h {j}ᶜ := measure_union_le _ _
          calc ENNReal.ofReal (q ^ N h) = 1 * ENNReal.ofReal (q ^ N h) := (one_mul _).symm
            _ ≤ _ := by gcongr
      _ = ∫⁻ h, κ h {i}ᶜ * ∏ t, c (h t).1 ∂canonicalLaw ν₀ π n +
            ∫⁻ h, κ h {j}ᶜ * ∏ t, c (h t).1 ∂canonicalLaw ν₀ π n :=
          lintegral_add_left (hκi.mul (Finset.measurable_prod _ fun t _ ↦
            (measurable_of_finite c).comp (measurable_pi_apply t).fst)) _
      _ ≤ A + A' := add_le_add hA hA'
  -- in real numbers
  have hint : ∫ h, q ^ N h ∂canonicalLaw ν₀ π n ≤ A.toReal + A'.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h ↦ pow_nonneg hq _)
      (measurable_const.pow hNm).aestronglyMeasurable, ← ENNReal.toReal_add hAfin hA'fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin, hA'fin⟩) hsum
  have hSA := mul_toReal_le_integral_simpleRegret ν F n hΔ
  have hSA' := mul_toReal_le_integral_simpleRegret ν' F n hΔ'
  -- Jensen's inequality
  have hJ := rpow_integral_le_integral_rpow (P := canonicalLaw ν₀ π n)
    (T := fun h ↦ (N h : ℝ)) (measurable_from_nat.comp hNm) (fun h ↦ Nat.cast_nonneg _)
    hNle hq hq1
  simp only [Real.rpow_natCast] at hJ
  -- the expected number of pulls of `i` and `j` under `ν₀` is at most the regret over `μ_l`
  have hfin₀ : ν₀.HasFiniteMeans := fun a ↦ by
    rw [h₀ a]
    split_ifs
    · exact integrable_dirac (by simp)
    · exact hν a
  have hmean₀ : ∀ a, a = i ∨ a = j → ν₀.mean a = 0 := fun a ha ↦ by
    simp [StochasticBandit.mean, h₀ a, ha]
  have hmean₀l : ν₀.mean l = ν.mean l := by
    simp [StochasticBandit.mean, h₀ l, hli, hlj]
  have hEN : ∫ h, (N h : ℝ) ∂canonicalLaw ν₀ π n ≤ regret ν₀ π n / ν.mean l := by
    rw [le_div_iff₀ hl, regret_eq_sum_sub_mul_integral_pullCount ν₀ π hfin₀ n]
    have hgap : ∀ a, 0 ≤ (ν₀.maxMean - ν₀.mean a) *
        ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν₀ π n := fun a ↦
      mul_nonneg (sub_nonneg.2 (ν₀.mean_le_maxMean a)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    have hsub : ∑ a ∈ {i, j}, (ν₀.maxMean - ν₀.mean a) *
        ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν₀ π n ≤
        ∑ a, (ν₀.maxMean - ν₀.mean a) * ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν₀ π n :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ ↦ hgap a
    rw [sum_pair hij, hmean₀ i (Or.inl rfl), hmean₀ j (Or.inr rfl), sub_zero] at hsub
    have hl0 : ν.mean l ≤ ν₀.maxMean := hmean₀l ▸ ν₀.mean_le_maxMean l
    have hsplit : ∫ h, (N h : ℝ) ∂canonicalLaw ν₀ π n =
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν₀ π n +
          ∫ h, (pullCount j h : ℝ) ∂canonicalLaw ν₀ π n := by
      rw [← integral_add (integrable_pullCount _ i) (integrable_pullCount _ j)]
      simp [N]
    have hEi : 0 ≤ ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν₀ π n :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hEj : 0 ≤ ∫ h, (pullCount j h : ℝ) ∂canonicalLaw ν₀ π n :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    rw [hsplit]
    nlinarith
  have hmono : q ^ (regret ν₀ π n / ν.mean l) ≤ q ^ (∫ h, (N h : ℝ) ∂canonicalLaw ν₀ π n) :=
    Real.rpow_le_rpow_of_exponent_ge' hq hq1 (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hEN
  -- conclusion
  have hfinal : Δ * q ^ (regret ν₀ π n / ν.mean l) ≤
      ∫ x, simpleRegret ν x ∂forecastLaw ν F n + ∫ x, simpleRegret ν' x ∂forecastLaw ν' F n := by
    calc Δ * q ^ (regret ν₀ π n / ν.mean l)
        ≤ Δ * (A.toReal + A'.toReal) :=
          mul_le_mul_of_nonneg_left (hmono.trans (hJ.trans hint)) hΔ0
      _ ≤ _ := by rw [mul_add]; exact add_le_add hSA hSA'
  have hmax := add_le_add (le_max_left (∫ x, simpleRegret ν x ∂forecastLaw ν F n)
    (∫ x, simpleRegret ν' x ∂forecastLaw ν' F n)) (le_max_right
    (∫ x, simpleRegret ν x ∂forecastLaw ν F n) (∫ x, simpleRegret ν' x ∂forecastLaw ν' F n))
  linarith


/-! ### Bernoulli arms -/

/-- **With Bernoulli arms, a forecaster whose cumulative regret grows slowly has a simple regret
that decreases slowly on one of two orderings of the arms.** Let $k$ arms be given, numbered
$0, \dots, k - 1$, arm $a$ paying $1$ with probability $\mu_a \in [0, 1]$ and $0$ otherwise, and let
$i$, $j$ and $l$ be three distinct arms with $\mu_l > 0$. Let $\Delta$ be a real number with
$\mu_a \le \mu_i - \Delta$ for every arm $a \ne i$. Let $\mu'$ be $\mu$ with the values at $i$ and
$j$ exchanged, and $\mu^0$ be $\mu$ with both values replaced by $0$. A forecaster pulls in each
round an arm drawn from a law that depends on the earlier arms and rewards, and after $n \ge 0$
rounds recommends an arm $J_n$, drawn from a probability distribution that depends on the history of
the $n$ rounds. Let $r_n$ and $r'_n$ be its expected simple regrets $\mathbb{E}[\mu^* - \mu_{J_n}]$
on the Bernoulli bandits with means $\mu$ and $\mu'$, where $\mu^*$ is the largest mean, let
$S = \max(r_n, r'_n)$, and let $R_n^0 = n \mu^{0*} - \mathbb{E}[\sum_{t \le n} X_t]$ be the
cumulative regret of its pulls on the Bernoulli bandit with means $\mu^0$, where
$\mu^{0*} = \max_a \mu^0_a$ and $X_t$ is the reward of round $t$.

1. $S \ge (\Delta / 2)(1 - \mu_i)^{R_n^0 / \mu_l}$.
2. If $\mu_i < 1$ and $R_n^0 \le C \varepsilon$ for real numbers $C$ and $\varepsilon$, then
   $S \ge (\Delta / 2) e^{-D \varepsilon}$, where $D = C \log(1 / (1 - \mu_i)) / \mu_l$.
3. $S \ge (\Delta / 2)(1 - \mu_i)^{n / \mu_l}$.

The bounds hold for every $n$, with $D$ independent of $n$; which of the two orderings has the
larger simple regret may depend on $n$.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
bandits* (Theorem 1, p. 6, Corollary 1, p. 7, and the proof of Theorem 1, pp. 7–10)][pure2011bubeck]
(read: Section 3). Their Theorem 1 is the form of item 2, for a function $\varepsilon(n)$ that
bounds, up to a constant, the cumulative regret of the forecaster on every Bernoulli bandit, for
distinct parameters different from $1$, with $\Delta = \mu_i - \max_{a \ne i} \mu_a$ for the best
arm $i$, another constant $D$, and an ordering among all the orderings of the arms; their Corollary
1 is the exponential bound of item 3. Both statements read as one ordering for all $n$, which fails
for forecasters whose recommendation cycles through the arms; their proof bounds, for each $n$, the
largest simple regret over the orderings, the meaning kept here. The proof here uses their change of
measure (Step 4), Jensen's inequality, the bound of the number of pulls by the regret (Steps 3 and
4) and the pairing of two orderings (Step 5), in one comparison of each of the two bandits with the
bandit with means $\mu^0$. Two steps there are not used, since they can fail when the number of
pulls of an arm is random: Step 2 (p. 8) replaces the law of the history, given that an arm has only
paid $0$, by its law when this arm always pays $0$, and Step 3 (p. 9) computes the probability that
an arm only pays $0$ as if the number of pulls of this arm did not depend on its rewards. Derived
here: the three bounds with these constants, with two orderings and $j$ any arm other than $i$. -/
theorem max_simpleRegret_bernoulli_ge [NeZero k] (p : Fin k → unitInterval) {i j l : Fin k}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) {Δ : ℝ} (hΔ : ∀ a ≠ i, (p a : ℝ) ≤ p i - Δ)
    (hl : 0 < (p l : ℝ)) (F : Forecaster k) (n : ℕ) :
    let ν := bernoulliEnvironment fun a ↦ (p a : ℝ)
    let ν' := bernoulliEnvironment fun a ↦ (p (Equiv.swap i j a) : ℝ)
    let ν₀ := bernoulliEnvironment fun a ↦ ((if a = i ∨ a = j then 0 else p a : unitInterval) : ℝ)
    let S := max (∫ x, simpleRegret ν x ∂forecastLaw ν F n)
      (∫ x, simpleRegret ν' x ∂forecastLaw ν' F n)
    let R := regret ν₀ F.allocation n
    Δ / 2 * (1 - p i) ^ (R / p l) ≤ S ∧
    (∀ C ε : ℝ, (p i : ℝ) < 1 → R ≤ C * ε →
      Δ / 2 * Real.exp (-(C * Real.log (1 / (1 - p i)) / p l) * ε) ≤ S) ∧
    Δ / 2 * (1 - p i) ^ ((n : ℝ) / p l) ≤ S := by
  intro ν ν' ν₀ S R
  classical
  have hS0 : 0 ≤ S := (integral_nonneg fun x ↦ simpleRegret_nonneg ν x).trans (le_max_left _ _)
  have hpi1 : (p i : ℝ) ≤ 1 := (p i).2.2
  have hq0 : (0 : ℝ) ≤ 1 - p i := by linarith
  have hq1 : 1 - (p i : ℝ) ≤ 1 := by linarith [(p i).2.1]
  rcases lt_or_ge Δ 0 with hΔ0 | hΔ0
  · have h1 : ∀ y : ℝ, 0 ≤ y → Δ / 2 * y ≤ S := fun y hy ↦
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy).trans hS0
    exact ⟨h1 _ (Real.rpow_nonneg hq0 _), fun C ε _ _ ↦ h1 _ (Real.exp_pos _).le,
      h1 _ (Real.rpow_nonneg hq0 _)⟩
  let p₀ : Fin k → unitInterval := fun a ↦ if a = i ∨ a = j then 0 else p a
  have hlaw : ∀ a, (ν.law a).real {0} = 1 - p a := fun a ↦ by
    rw [bernoulliEnvironment_law_eq_map_binomial, map_cast_binomial_real_zero, pow_one]
  have hmean : ∀ a, ν.mean a = p a := bernoulliEnvironment_mean p
  have hmean₀ : ∀ a, ν₀.mean a = p₀ a := bernoulliEnvironment_mean p₀
  have h₀ : ∀ a, ν₀.law a = if a = i ∨ a = j then Measure.dirac 0 else ν.law a := by
    intro a
    rw [show ν₀.law a = (binomial 1 (p₀ a)).map Nat.cast from
      bernoulliEnvironment_law_eq_map_binomial p₀ a]
    by_cases ha : a = i ∨ a = j
    · simp only [p₀, ha, ↓reduceIte]
      rw [binomial_one_eq_bernoulliMeasure, bernoulliMeasure_zero,
        Measure.map_dirac, Nat.cast_zero]
    · simp only [p₀, ha, ↓reduceIte]
      exact (bernoulliEnvironment_law_eq_map_binomial p a).symm
  have hfin₀ : ν₀.HasFiniteMeans := bernoulliEnvironment_hasFiniteMeans p₀
  have hA := max_simpleRegret_ge (ν := ν) (ν' := ν') (ν₀ := ν₀)
    (bernoulliEnvironment_hasFiniteMeans p) hij hli hlj (fun a ↦ rfl) h₀ (Δ := Δ)
    (q := 1 - p i) (fun a ha ↦ by rw [hmean, hmean]; exact hΔ a ha) hq0 (by rw [hlaw])
    (by rw [hlaw]; linarith [hΔ j hij.symm]) (by rw [hmean]; exact hl) F n
  rw [hmean] at hA
  have hR0 : 0 ≤ R := regret_nonneg ν₀ F.allocation hfin₀ n
  refine ⟨hA, fun C ε hpi hRC ↦ ?_, ?_⟩
  · have hq : 0 < 1 - (p i : ℝ) := by linarith
    have hexp : Real.exp (-(C * Real.log (1 / (1 - p i)) / p l) * ε) =
        (1 - p i) ^ (C * ε / p l) := by
      rw [Real.rpow_def_of_pos hq, one_div, Real.log_inv]
      congr 1
      field_simp
    have hle : (1 - (p i : ℝ)) ^ (C * ε / p l) ≤ (1 - p i) ^ (R / p l) :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1 (div_le_div_of_nonneg_right hRC hl.le)
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hA
  · have hRn : R ≤ n := by
      change regret ν₀ F.allocation n ≤ n
      rw [regret_eq_sum_sub_mul_integral_pullCount ν₀ F.allocation hfin₀ n]
      have hmax : ν₀.maxMean ≤ 1 := Finset.sup'_le _ _ fun a _ ↦ by rw [hmean₀]; exact (p₀ a).2.2
      calc ∑ a, (ν₀.maxMean - ν₀.mean a) * ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν₀ F.allocation n
          ≤ ∑ a, 1 * ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν₀ F.allocation n := by
            refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_
              (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
            rw [hmean₀]
            linarith [(p₀ a).2.1]
        _ = n := by
            simp only [one_mul]
            rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount _ a]
            simp_rw [← Nat.cast_sum, sum_pullCount]
            simp
    have hle : (1 - (p i : ℝ)) ^ ((n : ℝ) / p l) ≤ (1 - p i) ^ (R / p l) :=
      Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 (div_nonneg hR0 hl.le)
        (div_le_div_of_nonneg_right hRn hl.le)
    exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hA

end Cslib.MachineLearning.SimpleRegret
