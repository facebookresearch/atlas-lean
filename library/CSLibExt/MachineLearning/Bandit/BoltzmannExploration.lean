/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges
public import CSLibExt.MachineLearning.UCB.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Lower bounds for the regret of Boltzmann exploration

Boltzmann exploration plays each arm with probability proportional to $e^{\eta_t \hat\mu_a}$, where
$\hat\mu_a$ is the empirical mean of arm $a$ and the inverse temperature $\eta_t$ grows with time.
It ignores how uncertain each empirical mean is. For two arms and a schedule fixed in advance, this
module gives two lower bounds: a slow schedule, with $\eta_t \le c \log t$, pays a power of $n$
when the gap is small, and a fast schedule, for which $\sum_t e^{-\eta_t/2}$ converges, can lock
onto the worse arm.

* `boltzmann η`: the rule on two arms, as a policy of the canonical bandit model; it plays arm $0$
  first, then arm $1$, then arm $a$ with probability
  $e^{\eta_t m_a} / (e^{\eta_t m_0} + e^{\eta_t m_1})$ after $t$ rounds.
* `boltzmann_regret_slow`: on deterministic rewards $1$ and $1 - \Delta$ the regret after $n$
  rounds is exactly $\Delta (1 + \sum_{t=2}^{n-1} 1/(1 + e^{\eta_t \Delta}))$; if
  $\eta_t \le c \log t$ and $2 c \Delta \le 1$, it is at least $\Delta \sqrt n / 2$.
* `boltzmann_regret_fast`: when arm $0$ gives $1/2$ and arm $1$ is Bernoulli with mean $3/4$,
  the regret is at least $\frac{n-1}{16} \exp(-\sum_{t=2}^{n-1} e^{-\eta_t/2})$, which is linear in
  $n$ when $\sum_t e^{-\eta_t/2}$ converges.

For $\eta_t = c \log t$ the first bound applies with $\Delta = \min(1, 1/(2c))$ for every $c > 0$,
so that no such schedule has regret of order $\log n$ on every bandit with rewards in $[0, 1]$; the
second bound applies when $c > 2$. The tests prove both consequences. Schedules that satisfy
neither condition are not treated.

## Implementation notes

The probability of the event that round $s$ lands in a set $C_s$ for every $s < n$ is computed
one round at a time from the recursive construction of the canonical law: the next round multiplies
the probability by the chance that the policy picks an arm $a$ and the reward law of $a$ puts the
pair in $C_n$. With deterministic rewards, the event that round $0$ plays arm $0$, round $1$
plays arm $1$ and every reward is the reward of its arm has probability one; on it the empirical
means are $1$ and $1 - \Delta$, so the policy plays arm $1$ with probability
$1/(1 + e^{\eta_t \Delta})$ after $t \ge 2$ rounds, and the regret decomposition gives the exact
regret. The bound $e^{\eta_t \Delta} \le \sqrt t$ and
$\sqrt{t + 1} - \sqrt t \le 1/(1 + \sqrt t)$ make the sum telescope. In the Bernoulli case, the
event that round $1$ sees the reward $0$ of arm $1$ and every other round plays arm $0$ has
probability $\frac14 \prod_{t=2}^{n-1} \sigma(\eta_t / 2)$, with
$\sigma(x) = 1/(1 + e^{-x}) \ge \exp(-e^{-x})$, since on it the empirical means stay $1/2$ and
$0$; on it arm $0$, of gap $1/4$, is played $n - 1$ times.

## Conventions

Arms are $0$ and $1$ and rounds are counted from $0$, as in the canonical bandit model; $\eta_t$
is the inverse temperature used after $t$ rounds, and only the values for $t \ge 2$ matter. The
empirical mean of an arm is the sum of its rewards divided by its number of plays. The schedule
is deterministic; the rule is started with one play of each arm.

## References

* N. Cesa-Bianchi, C. Gentile, G. Lugosi and G. Neu, *Boltzmann Exploration Done Right*,
  NeurIPS 2017 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.Boltzmann

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open Real (sigmoid)
open scoped ENNReal

/-! ### The policy -/

-- The probability that the Boltzmann rule plays arm `1` after the history `h` of `t` rounds:
-- `0` at round `0`, `1` at round `1`, and `σ(η_t (m_1 - m_0))` later, where `m_a` is the mean of
-- the rewards of arm `a` in `h`.
@[nolint docBlame]
noncomputable def armOneProb (η : ℕ → ℝ) {t : ℕ} (h : History 2 t) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else
    sigmoid (η t * (UCB.rewardSum 1 h / pullCount 1 h - UCB.rewardSum 0 h / pullCount 0 h))

-- The law on the two arms that plays arm `1` with probability `q` and arm `0` otherwise.
@[nolint docBlame]
noncomputable def armLaw (q : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

-- The probability of arm `1` lies in `[0, 1]`.
private lemma armOneProb_mem (η : ℕ → ℝ) {t : ℕ} (h : History 2 t) :
    0 ≤ armOneProb η h ∧ armOneProb η h ≤ 1 := by
  unfold armOneProb
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩

-- The probability of arm `1` is a measurable function of the history.
private lemma measurable_armOneProb (η : ℕ → ℝ) (t : ℕ) :
    Measurable fun h : History 2 t => armOneProb η h := by
  have hm : ∀ a : Fin 2, Measurable fun h : History 2 t =>
      UCB.rewardSum a h / (pullCount a h : ℝ) := fun a =>
    (UCB.measurable_rewardSum a).div
      ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (measurable_pullCount a))
  unfold armOneProb
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact continuous_sigmoid.measurable.comp (measurable_const.mul ((hm 1).sub (hm 0)))

-- The mass of arm `0`.
private lemma armLaw_zero (q : ℝ) : armLaw q {0} = ENNReal.ofReal (1 - q) := by
  simp [armLaw]

-- The mass of arm `1`.
private lemma armLaw_one (q : ℝ) : armLaw q {1} = ENNReal.ofReal q := by
  simp [armLaw]

/-- **Boltzmann exploration on two arms.** For a schedule $\eta_t$ of inverse temperatures, the
policy plays arm $0$ in the first round and arm $1$ in the second; in every later round
$t + 1$ (after $t \ge 2$ rounds) it plays arm $a$ with probability
$e^{\eta_t m_a} / (e^{\eta_t m_0} + e^{\eta_t m_1})$, where $m_a$ is the mean of the rewards of
arm $a$ in the first $t$ rounds.

Source: introduced here, on two arms, for the rule that draws the arm from the softmax law of the
empirical means. Background: N. Cesa-Bianchi, C. Gentile, G. Lugosi and G. Neu, *Boltzmann
Exploration Done Right*, NeurIPS 2017 (not read; unverified). -/
noncomputable def boltzmann (η : ℕ → ℝ) : Policy 2 where
  kernel t := ⟨fun h => armLaw (armOneProb η h), by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [armLaw, add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub
      (measurable_armOneProb η t))).mul measurable_const).add
      ((ENNReal.measurable_ofReal.comp (measurable_armOneProb η t)).mul measurable_const)⟩
  isMarkovKernel_kernel t := ⟨fun h => ⟨by
    have hq : 0 ≤ armOneProb η h ∧ armOneProb η h ≤ 1 := by
      unfold armOneProb
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
    change armLaw (armOneProb η h) Set.univ = 1
    simp only [armLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hq.1]
    simp⟩⟩

-- The kernel of the rule after `t` rounds.
private lemma boltzmann_kernel_apply (η : ℕ → ℝ) {t : ℕ} (h : History 2 t) :
    (boltzmann η).kernel t h = armLaw (armOneProb η h) := rfl

/-! ### Events on all rounds -/

section Events

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

-- The event that round `s` lands in the set `C s` for every round `s`, as a set of histories.
private lemma measurableSet_forall_mem (C : ℕ → Set (Fin k × ℝ)) (hC : ∀ s, MeasurableSet (C s))
    (n : ℕ) : MeasurableSet {h : History k n | ∀ s : Fin n, h s ∈ C s} := by
  have e : {h : History k n | ∀ s : Fin n, h s ∈ C s} =
      ⋂ s : Fin n, (fun h : History k n => h s) ⁻¹' C s := by
    ext h
    simp
  rw [e]
  exact MeasurableSet.iInter fun s => measurable_pi_apply (s : Fin n) (hC s)

-- The canonical law of such an event, one round at a time.
private lemma canonicalLaw_forall_mem (C : ℕ → Set (Fin k × ℝ)) (hC : ∀ s, MeasurableSet (C s))
    (n : ℕ) :
    canonicalLaw ν π (n + 1) {h | ∀ s : Fin (n + 1), h s ∈ C s} =
      ∫⁻ h in {h : History k n | ∀ s : Fin n, h s ∈ C s},
        ∑ a, π.kernel n h {a} * ν.law a {x | (a, x) ∈ C n} ∂canonicalLaw ν π n := by
  set E := {h : History k n | ∀ s : Fin n, h s ∈ C s} with hE
  have hEm : MeasurableSet E := measurableSet_forall_mem C hC n
  rw [canonicalLaw_succ, Measure.map_apply (History.measurable_snoc n)
    (measurableSet_forall_mem C hC (n + 1))]
  have hpre : (fun p : (History k n × Fin k) × ℝ => (Fin.snoc p.1.1 (p.1.2, p.2) :
      History k (n + 1))) ⁻¹' {h | ∀ s : Fin (n + 1), h s ∈ C s} =
      {p | p.1.1 ∈ E ∧ (p.1.2, p.2) ∈ C n} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last, hE, Fin.val_castSucc, Fin.val_last]
  have hSm : MeasurableSet {p : (History k n × Fin k) × ℝ | p.1.1 ∈ E ∧ (p.1.2, p.2) ∈ C n} :=
    (measurable_fst.fst hEm).inter ((measurable_fst.snd.prodMk measurable_snd) (hC n))
  rw [hpre, Measure.compProd_apply hSm]
  have hint : ∀ p : History k n × Fin k,
      ν.rewardKernel n p (Prod.mk p ⁻¹' {q | q.1.1 ∈ E ∧ (q.1.2, q.2) ∈ C n}) =
        E.indicator 1 p.1 * ν.law p.2 {x | (p.2, x) ∈ C n} := by
    intro p
    rw [StochasticBandit.rewardKernel_apply]
    by_cases hp : p.1 ∈ E
    · simp [hp, Set.preimage]
    · simp [hp, Set.preimage]
  simp_rw [hint]
  have hf : Measurable fun p : History k n × Fin k =>
      E.indicator 1 p.1 * ν.law p.2 {x | (p.2, x) ∈ C n} :=
    ((measurable_one.indicator hEm).comp measurable_fst).mul
      ((measurable_of_countable fun a : Fin k => ν.law a {x | (a, x) ∈ C n}).comp measurable_snd)
  rw [Measure.lintegral_compProd hf, ← lintegral_indicator hEm]
  refine lintegral_congr fun h => ?_
  rw [lintegral_fintype]
  by_cases hh : h ∈ E
  · simp only [Set.indicator_of_mem hh, Pi.one_apply, one_mul]
    exact sum_congr rfl fun a _ => mul_comm _ _
  · simp [Set.indicator_of_notMem hh]

end Events

/-! ### Facts about histories -/

-- If every round of `h` that plays arm `a` has the reward `c`, the rewards of `a` sum to `c`
-- times its number of plays.
private lemma rewardSum_eq_mul {t : ℕ} (h : History 2 t) (a : Fin 2) (c : ℝ)
    (H : ∀ s, (h s).1 = a → (h s).2 = c) : UCB.rewardSum a h = c * pullCount a h := by
  rw [UCB.rewardSum, pullCount_eq_sum, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : (h s).1 = a
  · simp [hs, H s hs]
  · simp [hs]

-- The probability of arm `1` after `t ≥ 2` rounds when the rewards of each arm are constant and
-- each arm has been played.
private lemma armOneProb_of_const (η : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t) (h : History 2 t)
    (r : Fin 2 → ℝ) (H : ∀ s, (h s).2 = r (h s).1) (h0 : pullCount 0 h ≠ 0)
    (h1 : pullCount 1 h ≠ 0) : armOneProb η h = sigmoid (η t * (r 1 - r 0)) := by
  have e0 := rewardSum_eq_mul h 0 (r 0) fun s hs => by rw [H s, hs]
  have e1 := rewardSum_eq_mul h 1 (r 1) fun s hs => by rw [H s, hs]
  have h0' : (pullCount 0 h : ℝ) ≠ 0 := by exact_mod_cast h0
  have h1' : (pullCount 1 h : ℝ) ≠ 0 := by exact_mod_cast h1
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  simp only [armOneProb, ht0, ht1, ↓reduceIte, e0, e1, mul_div_cancel_right₀ _ h0',
    mul_div_cancel_right₀ _ h1']

-- An event of probability one holds almost surely.
private lemma ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) (h : μ S = 1) :
    ∀ᵐ x ∂μ, x ∈ S := by
  rw [ae_iff]
  change μ Sᶜ = 0
  rw [measure_compl hS (measure_ne_top μ S), h, measure_univ, tsub_self]

/-! ### Deterministic rewards -/

section Slow

variable {ν : StochasticBandit 2} {Δ : ℝ}

-- The rounds of a history of the Boltzmann rule on deterministic rewards `r`: round `0` plays arm
-- `0`, round `1` plays arm `1`, and every reward is that of its arm.
private def detRound (r : Fin 2 → ℝ) (s : ℕ) : Set (Fin 2 × ℝ) :=
  {p | p.2 = r p.1 ∧ (s = 0 → p.1 = 0) ∧ (s = 1 → p.1 = 1)}

-- These rounds form measurable sets.
private lemma measurableSet_detRound (r : Fin 2 → ℝ) (s : ℕ) : MeasurableSet (detRound r s) := by
  have hr : Measurable fun p : Fin 2 × ℝ => r p.1 := (measurable_of_countable r).comp measurable_fst
  change MeasurableSet ({p : Fin 2 × ℝ | p.2 = r p.1} ∩
    ({p : Fin 2 × ℝ | s = 0 → p.1 = 0} ∩ {p : Fin 2 × ℝ | s = 1 → p.1 = 1}))
  refine (measurableSet_eq_fun measurable_snd hr).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · by_cases hs : s = 0
    · simp only [hs, true_implies]
      exact measurable_fst (measurableSet_singleton 0)
    · simp [hs]
  · by_cases hs : s = 1
    · simp only [hs, true_implies]
      exact measurable_fst (measurableSet_singleton 1)
    · simp [hs]

-- With deterministic rewards, the Boltzmann rule produces such histories with probability one.
private lemma canonicalLaw_detRound (η : ℕ → ℝ) (r : Fin 2 → ℝ)
    (hν : ∀ a, ν.law a = Measure.dirac (r a)) (n : ℕ) :
    canonicalLaw ν (boltzmann η) n {h | ∀ s : Fin n, h s ∈ detRound r s} = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [canonicalLaw_forall_mem ν (boltzmann η) (detRound r) (measurableSet_detRound r) n]
    have hval : ∀ h : History 2 n, ∑ a, (boltzmann η).kernel n h {a} *
        ν.law a {x | (a, x) ∈ detRound r n} = 1 := by
      intro h
      have hlaw : ∀ a, ν.law a {x | (a, x) ∈ detRound r n} =
          if (n = 0 → a = 0) ∧ (n = 1 → a = 1) then 1 else 0 := by
        intro a
        rw [hν a]
        by_cases hc : (n = 0 → a = 0) ∧ (n = 1 → a = 1)
        · simp only [eq_true hc, ite_true]
          exact Measure.dirac_apply_of_mem ⟨rfl, hc⟩
        · simp only [eq_false hc, ite_false]
          have he : {x | (a, x) ∈ detRound r n} = ∅ := by
            ext x
            simp only [detRound, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun hx => hc hx.2
          rw [he, measure_empty]
      simp only [hlaw, Fin.sum_univ_two, boltzmann_kernel_apply, armLaw_zero, armLaw_one,
        mul_ite, mul_one, mul_zero]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp [armOneProb]
      · have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        simp only [hn0, hn1, false_implies, and_self, ↓reduceIte]
        have hq := armOneProb_mem η h
        rw [← ENNReal.ofReal_add (by linarith) hq.1]
        simp
    simp_rw [hval]
    rw [setLIntegral_const, one_mul, ih]

-- With deterministic rewards `r`, the probability of arm `1` after `t` rounds is a function of `t`
-- on the histories of probability one.
private lemma armOneProb_detRound (η : ℕ → ℝ) (r : Fin 2 → ℝ) {t : ℕ} (h : History 2 t)
    (hh : ∀ s : Fin t, h s ∈ detRound r s) :
    armOneProb η h = if t = 0 then 0 else if t = 1 then 1 else sigmoid (η t * (r 1 - r 0)) := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · interval_cases t <;> simp [armOneProb]
  · have ht0 : t ≠ 0 := by omega
    have ht1 : t ≠ 1 := by omega
    simp only [ht0, ht1, ↓reduceIte]
    have h0 : pullCount 0 h ≠ 0 := by
      refine (Finset.card_pos.2 ⟨⟨0, by omega⟩, ?_⟩).ne'
      simpa using (hh ⟨0, by omega⟩).2.1 rfl
    have h1 : pullCount 1 h ≠ 0 := by
      refine (Finset.card_pos.2 ⟨⟨1, by omega⟩, ?_⟩).ne'
      simpa using (hh ⟨1, by omega⟩).2.2 rfl
    exact armOneProb_of_const η ht h r (fun s => (hh s).1) h0 h1

-- With deterministic rewards `r`, the expected number of plays of arm `1` in `n` rounds.
private lemma integral_pullCount_one_det (η : ℕ → ℝ) (r : Fin 2 → ℝ)
    (hν : ∀ a, ν.law a = Measure.dirac (r a)) (n : ℕ) :
    ∫ h, (pullCount 1 h : ℝ) ∂canonicalLaw ν (boltzmann η) n =
      ∑ t ∈ range n, if t = 0 then 0 else if t = 1 then 1 else sigmoid (η t * (r 1 - r 0)) := by
  set w : ℕ → ℝ := fun t => if t = 0 then 0 else if t = 1 then 1 else sigmoid (η t * (r 1 - r 0))
    with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    simp only [hw]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact (Real.sigmoid_pos _).le
  have hlint : ∀ t : ℕ, ∫⁻ h, (boltzmann η).kernel t h {1} ∂canonicalLaw ν (boltzmann η) t =
      ENNReal.ofReal (w t) := by
    intro t
    have hae := ae_mem_of_measure_eq_one
      (measurableSet_forall_mem (detRound r) (measurableSet_detRound r) t)
      (canonicalLaw_detRound η r hν t)
    rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (w t)), lintegral_const, measure_univ,
      mul_one]
    filter_upwards [hae] with h hh
    rw [boltzmann_kernel_apply, armLaw_one, armOneProb_detRound η r h hh]
  have hT := lintegral_pullCount_eq_sum_policy_singleton ν (boltzmann η) (T := n) 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h => Nat.cast_nonneg _)
    ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (measurable_pullCount 1)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [hT]
  simp_rw [hlint]
  rw [ENNReal.toReal_sum (fun t _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hw0 _)]
  exact Fin.sum_univ_eq_sum_range w n

-- The bandit with deterministic rewards `1` and `1 - Δ` has finite means `1` and `1 - Δ`, and its
-- largest mean is `1`.
private lemma det_means (hΔ : 0 < Δ) (h0 : ν.law 0 = Measure.dirac 1)
    (h1 : ν.law 1 = Measure.dirac (1 - Δ)) :
    ν.HasFiniteMeans ∧ ν.mean 0 = 1 ∧ ν.mean 1 = 1 - Δ ∧ ν.maxMean = 1 := by
  have hm0 : ν.mean 0 = 1 := by simp [StochasticBandit.mean, h0]
  have hm1 : ν.mean 1 = 1 - Δ := by simp [StochasticBandit.mean, h1]
  refine ⟨fun a => ?_, hm0, hm1, ?_⟩
  · fin_cases a
    · simp only [Fin.zero_eta, h0]
      exact integrable_dirac (by simp)
    · simp only [Fin.mk_one, h1]
      exact integrable_dirac (by simp)
  · refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (hm0 ▸ ν.mean_le_maxMean 0)
    fin_cases a
    · simp [hm0]
    · simp only [Fin.mk_one, hm1]
      linarith

-- The regret on deterministic rewards `1` and `1 - Δ`, round by round.
private lemma regret_det (hΔ : 0 < Δ) (h0 : ν.law 0 = Measure.dirac 1)
    (h1 : ν.law 1 = Measure.dirac (1 - Δ)) (η : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    regret ν (boltzmann η) n = Δ * (1 + ∑ t ∈ Ico 2 n, 1 / (1 + Real.exp (η t * Δ))) := by
  obtain ⟨hfin, hm0, hm1, hmax⟩ := det_means hΔ h0 h1
  set r : Fin 2 → ℝ := ![1, 1 - Δ] with hr
  have hν : ∀ a, ν.law a = Measure.dirac (r a) := fun a => by
    fin_cases a
    · simp [hr, h0]
    · simp [hr, h1]
  rw [regret_eq_sum_sub_mul_integral_pullCount ν (boltzmann η) hfin n, Fin.sum_univ_two,
    integral_pullCount_one_det η r hν n, hm0, hmax, hm1, sub_self, zero_mul, zero_add,
    sub_sub_cancel, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 2) hn]
  congr 2
  · simp [Finset.sum_range_succ]
  · refine sum_congr rfl fun t ht => ?_
    have ht2 : 2 ≤ t := (mem_Ico.1 ht).1
    have ht0 : t ≠ 0 := by omega
    have ht1 : t ≠ 1 := by omega
    simp only [ht0, ht1, ↓reduceIte, hr, Real.sigmoid_def, one_div]
    congr 3
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

end Slow

/-! ### A Bernoulli arm -/

section Fast

variable {ν : StochasticBandit 2}

-- The pair (arm, reward) of round `s` on the unlucky histories: round `1` plays arm `1` and sees
-- the reward `0`, and every other round plays arm `0` and sees the reward `1/2`.
private noncomputable def badPair (s : ℕ) : Fin 2 × ℝ := if s = 1 then (1, 0) else (0, 1 / 2)

-- The probability of extending an unlucky history by one round.
private noncomputable def badStep (η : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 1 else if t = 1 then 1 / 4 else sigmoid (η t / 2)

-- The step probabilities are nonnegative.
private lemma badStep_nonneg (η : ℕ → ℝ) (t : ℕ) : 0 ≤ badStep η t := by
  unfold badStep
  split_ifs
  · exact zero_le_one
  · norm_num
  · exact (Real.sigmoid_pos _).le

-- The rewards of the arms with the reward `x` in the set of round `s`.
private lemma setOf_badPair (a : Fin 2) (s : ℕ) :
    {x : ℝ | (a, x) ∈ ({badPair s} : Set (Fin 2 × ℝ))} =
      if a = (badPair s).1 then {(badPair s).2} else ∅ := by
  ext x
  by_cases ha : a = (badPair s).1
  · subst ha
    simp [Prod.ext_iff]
  · simp only [ha, ↓reduceIte, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    intro hx
    exact ha (congrArg Prod.fst hx)

-- The probability of the unlucky histories of `n` rounds is the product of the step
-- probabilities.
private lemma canonicalLaw_bad (h0 : ν.law 0 = Measure.dirac (1 / 2))
    (h1 : ν.law 1 = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1)
    (η : ℕ → ℝ) (n : ℕ) :
    (canonicalLaw ν (boltzmann η) n {h | ∀ s : Fin n, h s ∈ ({badPair s} : Set _)}).toReal =
      ∏ t ∈ range n, badStep η t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [canonicalLaw_forall_mem ν (boltzmann η) (fun s => {badPair s})
      (fun s => measurableSet_singleton _) n, prod_range_succ, ← ih]
    have hval : ∀ h ∈ {h : History 2 n | ∀ s : Fin n, h s ∈ ({badPair s} : Set _)},
        ∑ a, (boltzmann η).kernel n h {a} * ν.law a {x | (a, x) ∈ ({badPair n} : Set _)} =
          ENNReal.ofReal (badStep η n) := by
      intro h hh
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hh
      simp only [setOf_badPair, Fin.sum_univ_two, boltzmann_kernel_apply, armLaw_zero,
        armLaw_one]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · simp [badPair, badStep, armOneProb, h0]
        · simp [badPair, badStep, armOneProb, h1]
      · have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        have hr : ∀ s, (h s).2 = (![1 / 2, 0] : Fin 2 → ℝ) (h s).1 := fun s => by
          rw [hh s]
          unfold badPair
          split_ifs <;> simp
        have hp0 : pullCount 0 h ≠ 0 := by
          refine (Finset.card_pos.2 ⟨⟨0, by omega⟩, ?_⟩).ne'
          simp [hh, badPair]
        have hp1 : pullCount 1 h ≠ 0 := by
          refine (Finset.card_pos.2 ⟨⟨1, by omega⟩, ?_⟩).ne'
          simp [hh, badPair]
        rw [armOneProb_of_const η hn h _ hr hp0 hp1]
        simp only [badPair, hn1, ↓reduceIte, badStep, hn0, h0, Measure.dirac_apply_of_mem
          (Set.mem_singleton _), mul_one, Fin.isValue, one_ne_zero, measure_empty, mul_zero,
          add_zero]
        congr 1
        have e : η n * ((![1 / 2, 0] : Fin 2 → ℝ) 1 - (![1 / 2, 0] : Fin 2 → ℝ) 0) =
            -(η n / 2) := by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [e, Real.sigmoid_neg]
        ring
    rw [setLIntegral_congr_fun (measurableSet_forall_mem _ (fun s => measurableSet_singleton _) n)
      hval, setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (badStep_nonneg η n),
      mul_comm]

-- The bandit with the reward `1/2` and a Bernoulli reward of mean `3/4` has finite means `1/2`
-- and `3/4`, and its largest mean is `3/4`.
private lemma bernoulli_means (h0 : ν.law 0 = Measure.dirac (1 / 2))
    (h1 : ν.law 1 = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1) :
    ν.HasFiniteMeans ∧ ν.mean 0 = 1 / 2 ∧ ν.mean 1 = 3 / 4 ∧ ν.maxMean = 3 / 4 := by
  have hi0 : Integrable (fun x : ℝ => x) (Measure.dirac 0) := integrable_dirac (by simp)
  have hi1 : Integrable (fun x : ℝ => x) (Measure.dirac 1) := integrable_dirac (by simp)
  have h14 : (1 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hm0 : ν.mean 0 = 1 / 2 := by simp [StochasticBandit.mean, h0]
  have hm1 : ν.mean 1 = 3 / 4 := by
    rw [StochasticBandit.mean, h1, integral_add_measure (hi0.smul_measure h14)
      (hi1.smul_measure h34), integral_smul_measure, integral_smul_measure]
    simp only [integral_dirac, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [ENNReal.toReal_div]
    norm_num
  refine ⟨fun a => ?_, hm0, hm1, ?_⟩
  · fin_cases a
    · simp only [Fin.zero_eta, h0]
      exact integrable_dirac (by simp)
    · simp only [Fin.mk_one, h1]
      exact (hi0.smul_measure h14).add_measure (hi1.smul_measure h34)
  · refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (hm1 ▸ ν.mean_le_maxMean 1)
    fin_cases a
    · simp only [Fin.zero_eta, hm0]
      norm_num
    · simp [hm1]

-- `σ(x) ≥ exp(-e^{-x})`.
private lemma exp_neg_exp_neg_le_sigmoid (x : ℝ) : Real.exp (-Real.exp (-x)) ≤ sigmoid x := by
  rw [Real.sigmoid_def, Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.exp (-x))])

-- The regret on the Bernoulli bandit is at least `(n - 1)/16` times `exp(-∑ e^{-η_t/2})`.
private lemma regret_bernoulli (h0 : ν.law 0 = Measure.dirac (1 / 2))
    (h1 : ν.law 1 = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1)
    (η : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) - 1) / 16 * Real.exp (-∑ t ∈ Ico 2 n, Real.exp (-η t / 2)) ≤
      regret ν (boltzmann η) n := by
  obtain ⟨hfin, hm0, hm1, hmax⟩ := bernoulli_means h0 h1
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : ((n : ℝ) - 1) ≤ 0 := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg this (by norm_num))
      (Real.exp_pos _).le).trans (regret_nonneg ν (boltzmann η) hfin n)
  set E := {h : History 2 n | ∀ s : Fin n, h s ∈ ({badPair s} : Set _)} with hE
  have hEm : MeasurableSet E := measurableSet_forall_mem _ (fun s => measurableSet_singleton _) n
  set P := canonicalLaw ν (boltzmann η) n with hP
  -- On the unlucky histories, arm `0` is played in every round but one.
  have hpull : ∀ h ∈ E, (n : ℝ) - 1 ≤ pullCount 0 h := by
    intro h hh
    simp only [hE, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hh
    have hsum := sum_pullCount h
    rw [Fin.sum_univ_two] at hsum
    have h1le : pullCount 1 h ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, badPair] at ha hb
      have ha' : (a : ℕ) = 1 := by
        by_contra hne
        simp [hne] at ha
      have hb' : (b : ℕ) = 1 := by
        by_contra hne
        simp [hne] at hb
      exact Fin.ext (ha'.trans hb'.symm)
    have : (n : ℝ) = pullCount 0 h + pullCount 1 h := by exact_mod_cast hsum.symm
    have : (pullCount 1 h : ℝ) ≤ 1 := by exact_mod_cast h1le
    linarith
  have hT : ((n : ℝ) - 1) * P.real E ≤ ∫ h, (pullCount 0 h : ℝ) ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hEm]
    refine integral_mono ((integrable_const _).indicator hEm) (integrable_pullCount P 0)
      fun h => ?_
    by_cases hh : h ∈ E
    · rw [Set.indicator_of_mem hh]
      exact hpull h hh
    · rw [Set.indicator_of_notMem hh]
      exact Nat.cast_nonneg _
  have hPE : P.real E = 1 / 4 * ∏ t ∈ Ico 2 n, sigmoid (η t / 2) := by
    rw [measureReal_def, hP, hE, canonicalLaw_bad h0 h1 η n, range_eq_Ico,
      ← prod_Ico_consecutive _ (Nat.zero_le 2) hn]
    congr 1
    · simp [Finset.prod_range_succ, badStep]
    · refine prod_congr rfl fun t ht => ?_
      have ht2 : 2 ≤ t := (mem_Ico.1 ht).1
      have ht0 : t ≠ 0 := by omega
      have ht1 : t ≠ 1 := by omega
      simp [badStep, ht0, ht1]
  have hprod : Real.exp (-∑ t ∈ Ico 2 n, Real.exp (-η t / 2)) ≤
      ∏ t ∈ Ico 2 n, sigmoid (η t / 2) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => ?_
    have := exp_neg_exp_neg_le_sigmoid (η t / 2)
    rwa [neg_div]
  rw [regret_eq_sum_sub_mul_integral_pullCount ν (boltzmann η) hfin n, Fin.sum_univ_two, hm0,
    hm1, hmax, sub_self, zero_mul, add_zero]
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc ((n : ℝ) - 1) / 16 * Real.exp (-∑ t ∈ Ico 2 n, Real.exp (-η t / 2))
      ≤ ((n : ℝ) - 1) / 16 * ∏ t ∈ Ico 2 n, sigmoid (η t / 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (3 / 4 - 1 / 2) * (((n : ℝ) - 1) * P.real E) := by rw [hPE]; ring
    _ ≤ (3 / 4 - 1 / 2) * ∫ h, (pullCount 0 h : ℝ) ∂P :=
        mul_le_mul_of_nonneg_left hT (by norm_num)

end Fast

/-- **Boltzmann exploration with a slow schedule pays a power of $n$ on small gaps.** Let
$\Delta > 0$ and consider the two-armed bandit whose arm $0$ always gives the reward $1$ and whose
arm $1$ always gives the reward $1 - \Delta$. Let $(\eta_t)_{t \ge 0}$ be real numbers, and let
the policy play arm $0$ in the first round, arm $1$ in the second, and, after $t \ge 2$ rounds,
arm $a$ with probability $e^{\eta_t m_a} / (e^{\eta_t m_0} + e^{\eta_t m_1})$, where $m_a$ is the
mean of the rewards of arm $a$ in the first $t$ rounds. Let $R_n$ be its regret after $n$
rounds: $n$ times the largest mean minus the expected total reward. Then:

1. for every $n \ge 2$,
   $R_n = \Delta \bigl(1 + \sum_{t=2}^{n-1} \frac{1}{1 + e^{\eta_t \Delta}}\bigr)$;
2. if $c$ is a real number with $2 c \Delta \le 1$ and $\eta_t \le c \log t$ for every
   $t \ge 2$, then $R_n \ge \Delta \sqrt n / 2$ for every $n \ge 2$.

Source: derived here. Background: N. Cesa-Bianchi, C. Gentile, G. Lugosi and G. Neu, *Boltzmann
Exploration Done Right*, NeurIPS 2017 (not read; unverified). -/
theorem boltzmann_regret_slow {ν : StochasticBandit 2} {Δ : ℝ} (hΔ : 0 < Δ)
    (h0 : ν.law 0 = Measure.dirac 1) (h1 : ν.law 1 = Measure.dirac (1 - Δ)) (η : ℕ → ℝ) :
    (∀ n : ℕ, 2 ≤ n → regret ν (boltzmann η) n =
      Δ * (1 + ∑ t ∈ Finset.Ico 2 n, 1 / (1 + Real.exp (η t * Δ)))) ∧
    ∀ c : ℝ, 2 * c * Δ ≤ 1 → (∀ t, 2 ≤ t → η t ≤ c * Real.log t) →
      ∀ n : ℕ, 2 ≤ n → Δ * √(n : ℝ) / 2 ≤ regret ν (boltzmann η) n := by
  refine ⟨fun n hn => regret_det hΔ h0 h1 η hn, fun c hΔc hη n hn => ?_⟩
  rw [regret_det hΔ h0 h1 η hn]
  -- Each term is at least `√(t + 1) - √t`.
  have hterm : ∀ t : ℕ, 2 ≤ t → √((t : ℝ) + 1) - √t ≤ 1 / (1 + Real.exp (η t * Δ)) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hcΔ : c * Δ ≤ 1 / 2 := by linarith
    have hx : η t * Δ ≤ Real.log t / 2 := by
      have h1 : η t * Δ ≤ c * Real.log t * Δ := mul_le_mul_of_nonneg_right (hη t ht) hΔ.le
      nlinarith
    have hexp : Real.exp (η t * Δ) ≤ √t := by
      have hsq : Real.exp (η t * Δ) ^ 2 ≤ t := by
        rw [sq, ← Real.exp_add, ← Real.exp_log (by linarith : (0 : ℝ) < t)]
        exact Real.exp_le_exp.2 (by linarith)
      calc Real.exp (η t * Δ) = √(Real.exp (η t * Δ) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
        _ ≤ √t := Real.sqrt_le_sqrt hsq
    have hb : √((t : ℝ) + 1) ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
    have ha : √(t : ℝ) ^ 2 = t := Real.sq_sqrt (by linarith)
    have hab : √(t : ℝ) ≤ √((t : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have ha0 := Real.sqrt_nonneg (t : ℝ)
    have hb1 : 1 ≤ √((t : ℝ) + 1) := by nlinarith [Real.sqrt_nonneg ((t : ℝ) + 1)]
    calc √((t : ℝ) + 1) - √t ≤ 1 / (1 + √t) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ 1 / (1 + Real.exp (η t * Δ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
  -- The sum telescopes to at least `√n - √2`.
  have hsum : ∀ m : ℕ, 2 ≤ m → √(m : ℝ) - √2 ≤ ∑ t ∈ Ico 2 m, 1 / (1 + Real.exp (η t * Δ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm]
      have := hterm m hm
      push_cast
      linarith
  have h2 : √(2 : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 := Real.sqrt_nonneg (2 : ℝ)
  have hS := hsum n hn
  have hkey : √(n : ℝ) / 2 ≤ 1 + ∑ t ∈ Ico 2 n, 1 / (1 + Real.exp (η t * Δ)) := by
    nlinarith
  calc Δ * √(n : ℝ) / 2 = Δ * (√(n : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey hΔ.le

/-- **Boltzmann exploration with a fast schedule can have linear regret.** Consider the two-armed
bandit whose arm $0$ always gives the reward $1/2$ and whose arm $1$ gives the reward $0$ with
probability $1/4$ and $1$ with probability $3/4$. Let $(\eta_t)_{t \ge 0}$ be real numbers, and
let the policy play arm $0$ in the first round, arm $1$ in the second, and, after $t \ge 2$
rounds, arm $a$ with probability $e^{\eta_t m_a} / (e^{\eta_t m_0} + e^{\eta_t m_1})$, where
$m_a$ is the mean of the rewards of arm $a$ in the first $t$ rounds. Let $R_n$ be its regret
after $n$ rounds: $n$ times the largest mean minus the expected total reward. Then:

1. for every $n \ge 0$,
   $R_n \ge \frac{n - 1}{16} \exp\bigl(-\sum_{t=2}^{n-1} e^{-\eta_t / 2}\bigr)$;
2. if the series $\sum_{t \ge 0} e^{-\eta_t / 2}$ converges, with sum $S$, then
   $R_n \ge \frac{n - 1}{16} e^{-S}$ for every $n \ge 0$.

Source: derived here. Background: N. Cesa-Bianchi, C. Gentile, G. Lugosi and G. Neu, *Boltzmann
Exploration Done Right*, NeurIPS 2017 (not read; unverified). -/
theorem boltzmann_regret_fast {ν : StochasticBandit 2} (h0 : ν.law 0 = Measure.dirac (1 / 2))
    (h1 : ν.law 1 = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1)
    (η : ℕ → ℝ) :
    (∀ n : ℕ, ((n : ℝ) - 1) / 16 * Real.exp (-∑ t ∈ Finset.Ico 2 n, Real.exp (-η t / 2)) ≤
      regret ν (boltzmann η) n) ∧
    (Summable (fun t => Real.exp (-η t / 2)) →
      ∀ n : ℕ, ((n : ℝ) - 1) / 16 * Real.exp (-∑' t, Real.exp (-η t / 2)) ≤
        regret ν (boltzmann η) n) := by
  refine ⟨regret_bernoulli h0 h1 η, fun hs n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans ?_ (regret_nonneg ν (boltzmann η) (bernoulli_means h0 h1).1 0)
    have := Real.exp_pos (-∑' t, Real.exp (-η t / 2))
    simp only [CharP.cast_eq_zero, zero_sub]
    nlinarith
  · refine le_trans ?_ (regret_bernoulli h0 h1 η n)
    have hn1 : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact hs.sum_le_tsum _ fun t _ => (Real.exp_pos _).le

end Cslib.MachineLearning.Bandit.Boltzmann
