/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaBinomialSampleRank
public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# How long a satisficing search lasts

A searcher has seen $n$ offers and takes as its aspiration the $k$-th best of them. It then
examines new offers one at a time and accepts the first one that is at least as good as the
aspiration. All offers are independent real random variables with a common law without atoms. How
many new offers does the searcher examine?

* `searchLength`: the number of new offers examined, $\infty$ if none reaches the aspiration.
* `measureReal_lt_searchLength`: for $1 \le k \le n$ the search examines more than $t$ new offers
  with probability $\binom{n}{k} / \binom{n + t}{k}$.
* `lintegral_searchLength`: for $2 \le k \le n$ the mean number of new offers examined is
  $n/(k - 1)$.
* `lintegral_searchLength_one`: for $k = 1$ and $n \ge 1$ the mean is infinite.

**Reading.** With $n = 10$ earlier offers, an aspiration at the second best takes $10$ new offers on
average and one at the third best takes $5$. For $n \ge 1$ and $k = 1$, the search examines more
than $t$ new offers with probability $n/(n + t)$, and its mean is infinite.

## References

* H. A. Simon, *A behavioral model of rational choice*, Quarterly Journal of Economics 69 (1955).
* E. J. Gumbel and H. von Schelling, *The distribution of the number of exceedances*, Annals of
  Mathematical Statistics 21 (1950).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley
  (1971), Section I.5.
* S. S. Wilks, *Recurrence of extreme observations*, Journal of the Australian Mathematical
  Society 1 (1959).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology
open MathlibExt.Probability.Statistics.SplitConformal (orderStatistic)
open MathlibExt.Probability.Distributions.BetaBinomialSampleRank

namespace MathlibExt.Probability.SatisficingSearch

variable {Ω : Type*} {n : ℕ}

/-- **Length of a satisficing search.** Given earlier values $X_1, \dots, X_n$ and new values
$Y_0, Y_1, \dots$, for $1 \le k \le n$ the aspiration is the $k$-th largest of the $X_j$, counted
with multiplicity. The search length is the least $t \ge 1$ such that the $t$-th new value
$Y_{t - 1}$ is at least the aspiration, and $\infty$ if there is none. For $k = 0$ or $n = 0$ the
aspiration is $+\infty$ and so is the search length; for $k > n \ge 1$ the aspiration is the
smallest of the $X_j$.

Source: in substance the search with an aspiration level of H. A. Simon, *A behavioral model of
rational choice*, Quarterly Journal of Economics 69 (1955). -/
noncomputable def searchLength (k : ℕ) (X : Fin n → Ω → ℝ) (Y : ℕ → Ω → ℝ) : Ω → ℕ∞ :=
  hittingAfter (fun t ω =>
    (orderStatistic (fun j => X j ω) (n - k + 1), (Y (t - 1) ω : WithTop ℝ))) {p | p.1 ≤ p.2} 1

-- The search lasts more than `t` steps exactly when the first `t` new values miss the aspiration.
private theorem lt_searchLength_iff (k : ℕ) (X : Fin n → Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (t : ℕ) : (t : ℕ∞) < searchLength k X Y ω ↔
      ∀ s < t, (Y s ω : WithTop ℝ) < orderStatistic (fun j => X j ω) (n - k + 1) := by
  rw [← not_le]
  change ¬ (hittingAfter (fun t ω => (orderStatistic (fun j => X j ω) (n - k + 1),
    (Y (t - 1) ω : WithTop ℝ))) {p | p.1 ≤ p.2} 1 ω ≤ WithTop.some t) ↔ _
  rw [hittingAfter_le_iff]
  simp only [Set.mem_Icc, Set.mem_ofPred_eq, not_exists, not_and, not_le]
  constructor
  · intro h s hs
    simpa using h (s + 1) ⟨by omega, by omega⟩
  · intro h j hj
    exact h (j - 1) (by omega)

-- The first `t` new values and the earlier values, as one score vector.
private def scores (X : Fin (n + 1) → Ω → ℝ) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    Fin (n + 1) ⊕ Fin t → ℝ :=
  fun z => Sum.elim X Y (Sum.map id Fin.val z) ω

-- The event of the tail in terms of the sample rank.
private theorem setOf_lt_searchLength (k : ℕ) (X : Fin (n + 1) → Ω → ℝ)
    (Y : ℕ → Ω → ℝ) (t : ℕ) :
    {ω | (t : ℕ∞) < searchLength k X Y ω} =
      scores X Y t ⁻¹' {w | sampleRank (n + 1 - k + 1) w + 1 = t + 1} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_searchLength_iff, add_left_inj]
  unfold sampleRank realOrderStatistic
  have hc : ∀ (P : Fin t → Prop) [DecidablePred P], #{s | P s} = t ↔ ∀ s, P s := by
    intro P _
    have e : #(univ : Finset (Fin t)) = t := by simp
    constructor
    · intro h s
      exact card_filter_eq_iff.1 (h.trans e.symm) s (mem_univ s)
    · intro h
      rw [filter_true_of_mem fun s _ => h s]
      exact e
  rw [hc]
  simp only [scores, Sum.map_inr, Sum.elim_inr, Sum.map_inl, Sum.elim_inl, id]
  exact ⟨fun h s => h s s.2, fun h s hs => h ⟨s, hs⟩⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

-- The law of the score vector is the product of copies of `ν`.
private theorem map_scores {ν : Measure ℝ} {X : Fin (n + 1) → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ j, MeasurePreserving (X j) μ ν)
    (hY : ∀ s, MeasurePreserving (Y s) μ ν) (t : ℕ) :
    μ.map (scores X Y t) = Measure.pi fun _ => ν := by
  have := hind.isProbabilityMeasure
  have hg : Function.Injective (Sum.map id Fin.val : Fin (n + 1) ⊕ Fin t → Fin (n + 1) ⊕ ℕ) :=
    Sum.map_injective.2 ⟨Function.injective_id, Fin.val_injective⟩
  have h := hind.precomp hg
  have hm : ∀ z : Fin (n + 1) ⊕ Fin t,
      MeasurePreserving (Sum.elim X Y (Sum.map id Fin.val z)) μ ν := by
    rintro (j | s)
    · exact hX j
    · exact hY s
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun z => (hm z).measurable.aemeasurable)] at h
  unfold scores
  rw [h]
  congr 1
  funext z
  exact (hm z).map_eq

private theorem measurable_scores {X : Fin (n + 1) → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ s, Measurable (Y s)) (t : ℕ) :
    Measurable (scores X Y t) := by
  refine measurable_pi_iff.2 fun z => ?_
  rcases z with j | s
  · exact hX j
  · exact hY s

/-- **For $1 \le k \le n$ and independent offers with a common law without atoms, the search whose
aspiration is the $k$-th best of $n$ earlier offers examines more than $t$ new offers with
probability $\binom{n}{k} / \binom{n + t}{k}$.** Let $X_1, \dots, X_n$ and $Y_0, Y_1, \dots$ be
independent real random variables, each with the law $\nu$, a probability measure without atoms, and
let $1 \le k \le n$. For every $t \ge 0$, the probability that the search length exceeds $t$ (the
first $t$ new values all fall below the $k$-th largest of the $X_j$) is
$\binom{n}{k} / \binom{n + t}{k}$.

Source: in substance E. J. Gumbel and H. von Schelling, *The distribution of the number of
exceedances*, Annals of Mathematical Statistics 21 (1950), for the law of the number of new values
above the $k$-th largest of the earlier ones. Written here in hitting-time form using the
beta-binomial law of the rank of a sample order statistic. -/
theorem measureReal_lt_searchLength {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {X : Fin n → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ j, MeasurePreserving (X j) μ ν)
    (hY : ∀ s, MeasurePreserving (Y s) μ ν) (t : ℕ) :
    μ.real {ω | (t : ℕ∞) < searchLength k X Y ω} = (n.choose k : ℝ) / (n + t).choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : 1 ≤ m + 1 - k + 1 := by omega
  have hrm : m + 1 - k + 1 ≤ m + 1 := by omega
  have hS : MeasurableSet
      {w : Fin (m + 1) ⊕ Fin t → ℝ | sampleRank (m + 1 - k + 1) w + 1 = t + 1} :=
    ((measurable_sampleRank hr).add_const 1) (measurableSet_singleton _)
  rw [setOf_lt_searchLength, ← map_measureReal_apply (measurable_scores
    (fun j => (hX j).measurable) (fun s => (hY s).measurable) t) hS, map_scores hind hX hY t,
    measureReal_sampleRank_add_one_eq_choose hr hrm ν (by omega) le_rfl]
  have e1 : t + 1 + (m + 1 - k + 1) - 2 = m + 1 + t - k := by omega
  have e2 : m + 1 - k + 1 - 1 = m + 1 - k := by omega
  have e3 : t + m + 2 - (t + 1) - (m + 1 - k + 1) = k - 1 := by omega
  have e4 : m + 1 - (m + 1 - k + 1) = k - 1 := by omega
  have e5 : t + m + 1 = m + 1 + t := by omega
  rw [e1, e2, e3, e4, e5, Nat.choose_self, Nat.cast_one, mul_one,
    div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (by omega)).ne')
      (by exact_mod_cast (Nat.choose_pos (by omega)).ne')]
  have key := Nat.choose_mul (n := m + 1 + t) (k := m + 1) (s := k) hkn
  rw [show m + 1 + t - k = m + 1 + t - k from rfl] at key
  exact_mod_cast (by linarith [key] : ((m + 1 + t - k).choose (m + 1 - k) * (m + 1 + t).choose k
    : ℕ) = (m + 1).choose k * (m + 1 + t).choose (m + 1))

/-! ### The mean length -/

-- One step of the telescoping sum: with `F t = (n + t) a_t / (k - 1)`, `a_t = F t - F (t + 1)`.
private theorem tail_eq_sub {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (t : ℕ) :
    (n.choose k : ℝ) / (n + t).choose k =
      (n + t) * ((n.choose k : ℝ) / (n + t).choose k) / (k - 1) -
        (n + (t + 1)) * ((n.choose k : ℝ) / (n + (t + 1)).choose k) / (k - 1) := by
  have hid := Nat.choose_mul_succ_eq (n + t) k
  have hsub : ((n + t + 1 - k : ℕ) : ℝ) = n + t + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc0 : (0 : ℝ) < (n + t).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : ℝ) < (n + (t + 1)).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hidR : ((n + t).choose k : ℝ) * (n + t + 1) = (n + (t + 1)).choose k * (n + t + 1 - k) := by
    rw [← hsub, show n + (t + 1) = n + t + 1 by ring]
    exact_mod_cast hid
  field_simp
  linear_combination (n.choose k : ℝ) * hidR

-- `N (N - 1) ≤ k (k - 1) C(N, k)` for `2 ≤ k ≤ N`.
private theorem mul_sub_one_le_choose {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    (N : ℝ) * (N - 1) ≤ k * (k - 1) * N.choose k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (j + 1) (l + 1)
  have h2 := Nat.add_one_mul_choose_eq j l
  have hpos : 1 ≤ j.choose l := Nat.choose_pos (by omega)
  have e : ((j + 2) * (j + 1) * j.choose l : ℕ) =
      (j + 2).choose (l + 2) * ((l + 2) * (l + 1)) := by
    calc (j + 2) * (j + 1) * j.choose l = (j + 2) * ((j + 1) * j.choose l) := by ring
      _ = (j + 2) * ((j + 1).choose (l + 1) * (l + 1)) := by rw [h2]
      _ = (j + 1 + 1) * (j + 1).choose (l + 1) * (l + 1) := by ring
      _ = (j + 2).choose (l + 2) * ((l + 2) * (l + 1)) := by rw [h1]; ring
  have eR : ((j : ℝ) + 2) * (j + 1) * j.choose l =
      (j + 2).choose (l + 2) * ((l + 2) * (l + 1)) := by
    exact_mod_cast e
  have hposR : (1 : ℝ) ≤ j.choose l := by exact_mod_cast hpos
  have hm := mul_le_mul_of_nonneg_left hposR (by positivity : (0 : ℝ) ≤ (j + 2) * (j + 1))
  push_cast
  linarith

-- The tails add up to `n / (k - 1)`.
private theorem hasSum_tail {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    HasSum (fun t : ℕ => (n.choose k : ℝ) / (n + t).choose k) (n / (k - 1)) := by
  set F : ℕ → ℝ := fun t => (n + t) * ((n.choose k : ℝ) / (n + t).choose k) / (k - 1)
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hF0 : F 0 = n / (k - 1) := by
    have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
    simp only [F, Nat.cast_zero, add_zero, div_self this, mul_one]
  have hnn : ∀ t : ℕ, 0 ≤ (n.choose k : ℝ) / (n + t).choose k := fun t => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ T, ∑ t ∈ range T, (n.choose k : ℝ) / (n + t).choose k = F 0 - F T := by
    intro T
    rw [← sum_range_sub' F T]
    refine sum_congr rfl fun t _ => ?_
    simp only [F]
    push_cast
    exact tail_eq_sub hk hkn t
  simp only [hpart, ← hF0]
  conv => rhs; rw [← sub_zero (F 0)]
  refine tendsto_const_nhds.sub ?_
  -- `0 ≤ F T ≤ C(n, k) k / (n + T - 1)`
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hup : ∀ T : ℕ, F T ≤ (n.choose k : ℝ) * k / (n + T - 1) := by
    intro T
    have hc : (0 : ℝ) < (n + T).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have hb := mul_sub_one_le_choose hk (show k ≤ n + T by omega)
    push_cast at hb
    have hN1 : (0 : ℝ) < n + T - 1 := by
      have : (0 : ℝ) ≤ T := by positivity
      linarith
    simp only [F]
    rw [div_le_div_iff₀ hk1 hN1, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hc]
    have hA : (0 : ℝ) ≤ n.choose k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hA]
  have hlow : ∀ T : ℕ, 0 ≤ F T := fun T => by
    simp only [F]
    positivity
  have hlim : Tendsto (fun T : ℕ => (n.choose k : ℝ) * k / (n + T - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop_add_const_right _ _ ?_
    exact tendsto_atTop_add_const_left _ _ this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

private theorem measurableSet_lt_searchLength {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Fin n → Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hY : ∀ s, Measurable (Y s)) (t : ℕ) :
    MeasurableSet {ω | (t : ℕ∞) < searchLength k X Y ω} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [setOf_lt_searchLength]
  exact measurable_scores hX hY t
    (((measurable_sampleRank (by omega)).add_const 1) (measurableSet_singleton _))

/-- **For $2 \le k \le n$ and independent offers with a common law without atoms, the search whose
aspiration is the $k$-th best of $n$ earlier offers has mean length $n/(k - 1)$.** Let
$X_1, \dots, X_n$ and $Y_0, Y_1, \dots$ be independent real random variables, each with the law
$\nu$, a probability measure without atoms, and let $2 \le k \le n$. The search length is the least
$t \ge 1$ such that $Y_{t - 1}$ is at least the $k$-th largest of the $X_j$, or $\infty$ if there is
no such time. Its mean is $n/(k - 1)$.

Source: in substance S. S. Wilks, *Recurrence of extreme observations*, Journal of the Australian
Mathematical Society 1 (1959), for the mean number of further observations until one exceeds the
$k$-th largest of $n$ earlier ones. Derived here: the proof, by telescoping the tails. -/
theorem lintegral_searchLength {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {X : Fin n → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ j, MeasurePreserving (X j) μ ν)
    (hY : ∀ s, MeasurePreserving (Y s) μ ν) :
    ∫⁻ ω, (searchLength k X Y ω : ℝ≥0∞) ∂μ = ENNReal.ofReal (n / (k - 1)) := by
  have := hind.isProbabilityMeasure
  refine (lintegral_enat_eq_tsum μ (T := searchLength k X Y) fun t =>
    measurableSet_lt_searchLength (by omega) hkn (fun j => (hX j).measurable)
      (fun s => (hY s).measurable) t).trans ?_
  have hsum := hasSum_tail hk hkn
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable]
  refine tsum_congr fun t => ?_
  rw [← measureReal_lt_searchLength (by omega) hkn hind hX hY t]
  exact (ofReal_measureReal (μ := μ)).symm

/-- **For $n \ge 1$ and independent offers with a common law without atoms, the search whose
aspiration is the best of $n$ earlier offers has an infinite mean length.** Let $X_1, \dots, X_n$
and $Y_0, Y_1, \dots$ be independent real random variables, each with the law $\nu$, a probability
measure without atoms, and let $n \ge 1$. The search length is the least $t \ge 1$ such that
$Y_{t - 1}$ is at least the largest of the $X_j$, or $\infty$ if there is no such time. Its mean is
$\infty$.

Source: for one earlier offer, in substance W. Feller, *An Introduction to Probability Theory and
Its Applications*, Vol. II, 2nd ed., Wiley (1971), Section I.5, on the waiting time for a value
above the first one. Derived here: the extension to $n > 1$. -/
theorem lintegral_searchLength_one (hn : 1 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {X : Fin n → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ j, MeasurePreserving (X j) μ ν)
    (hY : ∀ s, MeasurePreserving (Y s) μ ν) :
    ∫⁻ ω, (searchLength 1 X Y ω : ℝ≥0∞) ∂μ = ∞ := by
  have := hind.isProbabilityMeasure
  refine (lintegral_enat_eq_tsum μ (T := searchLength 1 X Y) fun t =>
    measurableSet_lt_searchLength le_rfl hn (fun j => (hX j).measurable)
      (fun s => (hY s).measurable) t).trans ?_
  have ht : ∀ t : ℕ, μ {ω | (t : ℕ∞) < searchLength 1 X Y ω} =
      ENNReal.ofReal (n / (n + t)) := by
    intro t
    have h := measureReal_lt_searchLength le_rfl hn hind hX hY t
    simp only [Nat.choose_one_right, Nat.cast_add] at h
    rw [← h]
    exact (ofReal_measureReal (μ := μ)).symm
  change ∑' t : ℕ, μ {ω | (t : ℕ∞) < searchLength 1 X Y ω} = ∞
  simp only [ht]
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [fun t : ℕ => ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ n / (n + t))] at hs
  -- the tails are at least `1 / (t + 1)`, whose sum diverges
  have hh : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
    refine hs.of_nonneg_of_le (fun t => by positivity) fun t => ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ t := by positivity
    nlinarith
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).1 (by simpa using hh)

end MathlibExt.Probability.SatisficingSearch
