/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
public import Mathlib.Analysis.SpecialFunctions.Exponential
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.Bandit.TrackAndStopEvidence
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.ExponentialRatio

/-!
# Thompson sampling with independent uniform priors on arms of success probabilities 1 and 0

Two arms have Bernoulli rewards: arm $0$ has success probability $1$ and pays $1$ with probability
$1$, and arm $1$ has success probability $0$ and pays $0$ with probability $1$. Thompson sampling
(`thompsonSampling`) starts from independent uniform priors $\mathrm{Beta}(1, 1)$ on the two success
probabilities; in each round it draws one parameter for each arm, independently, from its Beta
posterior and plays an arm of largest draw, with a fixed rule among tied draws. After a history in
which arm $0$ paid $1$ at each of its $a$ plays and arm $1$ paid $1$ at none of its $b$ plays, it
plays arm $1$ with probability $1/\binom{a + b + 2}{b + 1}$. Let $N_n$ be the number of plays of arm
$1$ in the first $n$ rounds. Then $P(N_n = 0) = 1/(n + 1)$ for every $n$, $P(N_n = 1) = 1/2$ for
every $n \ge 1$, $P(N_n \ge k + 1) \le P(N_n \ge k)/k$ for every $k \ge 1$, and the regret over $n$
rounds lies between $3/2 - 2/(n + 1)$ and $(e + 1)/2$ for every $n$.

* `real_kernel_one`: after a history of $t$ rounds in which every play of arm $0$ paid $1$ and no
  play of arm $1$ did, Thompson sampling with independent uniform priors plays arm $1$ with
  probability $1/\binom{t + 2}{b + 1}$, where $b$ is the number of plays of arm $1$.
* `real_pullCount_eq_zero`: with success probabilities $1$ and $0$, for every $n$, arm $1$ is not
  played in the first $n$ rounds with probability $1/(n + 1)$.
* `real_pullCount_eq_one`: with success probabilities $1$ and $0$, for every $n \ge 1$, arm $1$ is
  played exactly once in the first $n$ rounds with probability $1/2$.
* `real_pullCount_ge_succ_le`: with success probabilities $1$ and $0$, for every $n$ and every
  $k \ge 1$, $P(N_n \ge k + 1) \le P(N_n \ge k)/k$.
* `le_regret`, `regret_le`: with success probabilities $1$ and $0$, the regret over $n$ rounds is at
  least $3/2 - 2/(n + 1)$ and at most $(e + 1)/2$ for every $n$.

## References

* W. R. Thompson, *On the likelihood that one unknown probability exceeds another in view of the
  evidence of two samples*, Biometrika 25(3/4) (1933), 285–294.
* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017,
  DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1 (p.
  A:4).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Lemma 4.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit.ThompsonSureArm

/-! ### One round of Thompson sampling -/

/- Two independent draws from `Beta(a + 1, 1)` and `Beta(1, b + 1)`: the second is larger with
probability `1 / C(a + b + 2, b + 1)`. -/
private theorem prod_real_lt (a b : ℕ) :
    ((betaMeasure ((a : ℝ) + 1) 1).prod (betaMeasure 1 ((b + 1 : ℕ) : ℝ))).real
      {p : ℝ × ℝ | p.1 < p.2} = 1 / ((a + b + 2).choose (b + 1) : ℝ) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have := isProbabilityMeasureBeta ha zero_lt_one
  have := isProbabilityMeasureBeta zero_lt_one hb
  set μ₀ := betaMeasure ((a : ℝ) + 1) 1
  set μ₁ := betaMeasure 1 ((b + 1 : ℕ) : ℝ)
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hslice (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = Set.Ioi x := rfl
  have hmeas : Measurable fun x : ℝ ↦ μ₁ (Set.Ioi x) :=
    Antitone.measurable fun x y hxy ↦ measure_mono (Set.Ioi_subset_Ioi hxy)
  rw [measureReal_def, Measure.prod_apply hS]
  simp_rw [hslice]
  rw [← integral_toReal hmeas.aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _)]
  have hint : ∫ x, (μ₁ (Set.Ioi x)).toReal ∂μ₀ = ∫ x, x ^ 0 * (1 - x) ^ (b + 1) ∂μ₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaMeasure ((a : ℝ) + 1) 1] with x hx
    have hc : Set.Ioi x = (Set.Iic x)ᶜ := Set.compl_Iic.symm
    rw [← measureReal_def, hc, probReal_compl_eq_one_sub measurableSet_Iic,
      betaMeasure_one_nat_Iic (by omega) ⟨hx.1.le, hx.2.le⟩]
    ring
  rw [hint, integral_pow_mul_one_sub_pow_betaMeasure ha zero_lt_one]
  simp only [beta, CharP.cast_eq_zero, add_zero]
  have e1 : (1 : ℝ) + ((b + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) + 1 := add_comm _ _
  have e2 : (a : ℝ) + 1 + (((b + 1 : ℕ) : ℝ) + 1) = ((a + b + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (a : ℝ) + 1 + 1 = ((a + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e1, e2, e3]
  simp only [Real.Gamma_nat_eq_factorial, Real.Gamma_one]
  have hfac := Nat.add_choose_mul_factorial_mul_factorial (a + 1) (b + 1)
  rw [show a + 1 + (b + 1) = a + b + 2 by omega] at hfac
  have hfac' : ((a + b + 2).choose (b + 1) : ℝ) * (a + 1).factorial * (b + 1).factorial =
      (a + b + 2).factorial := by exact_mod_cast hfac
  have h1 : ((a + b + 2).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((a + b + 2).choose (b + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h3 : (Real.Gamma ((a : ℝ) + 1)) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h4 : ((a + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hfac']
  ring

/-- **For two arms and independent uniform priors, after $t$ rounds in which every play of arm 0
paid 1 and none of the $b$ plays of arm 1 paid 1, Thompson sampling plays arm 1 with probability
$1/\binom{t + 2}{b + 1}$.** Let $h$ be a history of $t$ rounds of two arms with $s_0(h) = n_0(h)$
and $s_1(h) = 0$, where $s_i(h)$ is the number of rounds in which arm $i$ was played and paid
exactly $1$ and $n_i(h)$ is the number of plays of arm $i$, and let $b = n_1(h)$. Then Thompson
sampling draws from $\mathrm{Beta}(t - b + 1, 1)$ for arm $0$ and from $\mathrm{Beta}(1, b + 1)$ for
arm $1$, and plays arm $1$ after $h$ with probability
$$\frac{1}{\binom{t + 2}{b + 1}} = \frac{(t - b + 1)!\,(b + 1)!}{(t + 2)!}.$$ A division by zero
would give $0$ in Lean; here $b \le t$, so the binomial coefficient is positive.

Source: in substance, the comparison of the two posteriors is that of W. R. Thompson, *On the
likelihood that one unknown probability exceeds another in view of the evidence of two samples*,
Biometrika 25(3/4) (1933), 285–294, and the rule for binary rewards is Algorithm 1 of S. Agrawal and
N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017. Derived here: the
probability for these counts, every reward other than $1$ counting as a failure. -/
theorem real_kernel_one {t : ℕ} (h : History 2 t) (h0 : successCount 0 h = pullCount 0 h)
    (h1 : successCount 1 h = 0) :
    (thompsonSampling.kernel t h).real {1} = 1 / ((t + 2).choose (pullCount 1 h + 1) : ℝ) := by
  set a := pullCount 0 h
  set b := pullCount 1 h
  have hab : a + b = t := by
    simpa [Fin.sum_univ_two, a, b] using sum_pullCount h
  have hdraw : thompsonDraw h =
      Measure.pi ![betaMeasure ((a : ℝ) + 1) 1, betaMeasure 1 ((b + 1 : ℕ) : ℝ)] := by
    unfold thompsonDraw
    congr 1
    funext i
    fin_cases i
    · simp [h0, a, add_comm]
    · simp [h1, b, add_comm]
  have hb : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have := isProbabilityMeasureBeta (α := (a : ℝ) + 1) (β := 1) (by positivity) zero_lt_one
  have := isProbabilityMeasureBeta zero_lt_one hb
  have hset : {q : Fin 2 → ℝ | ∀ j, j ≠ 1 → q j < q 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 < p.2} := by
    ext q
    simp [Fin.forall_fin_two, MeasurableEquiv.finTwoArrow]
  rw [measureReal_def, thompsonSampling_probability_matching, hdraw, hset,
    (measurePreserving_finTwoArrow_vec _ _).measure_preimage
      (measurableSet_lt measurable_fst measurable_snd).nullMeasurableSet,
    ← measureReal_def, prod_real_lt, ← hab]


/-! ### Rewards under the canonical law -/

/- The parameters `1` and `0` as points of the unit interval. -/
private theorem params_eq :
    (![1, 0] : Fin 2 → ℝ) = fun j ↦ ((![1, 0] : Fin 2 → unitInterval) j : ℝ) := by
  funext j
  fin_cases j <;> simp

/- Arm `0` pays `1` almost surely. -/
private theorem ae_law_zero :
    ∀ᵐ r ∂(bernoulliEnvironment ![1, 0]).law 0, r = 1 := by
  have h := bernoulliEnvironment_real_success (![1, 0] : Fin 2 → unitInterval) 0
  rw [← params_eq] at h
  have h' : ((bernoulliEnvironment ![1, 0]).law 0).real {1}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), h]
    simp
  rw [measureReal_eq_zero_iff] at h'
  rw [ae_iff]
  simpa [Set.compl_def] using h'

/- Arm `1` never pays `1`, almost surely. -/
private theorem ae_law_one :
    ∀ᵐ r ∂(bernoulliEnvironment ![1, 0]).law 1, r ≠ 1 := by
  have h := bernoulliEnvironment_real_success (![1, 0] : Fin 2 → unitInterval) 1
  rw [← params_eq] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.Icc.coe_zero] at h
  rw [measureReal_eq_zero_iff] at h
  rw [ae_iff]
  simpa using h

/- Almost surely, under the canonical law of `n` rounds of any policy on the bandit with success
probabilities `1` and `0`, every play of arm `0` is a success and no play of arm `1` is; the
proofs below use this to apply `real_kernel_one` at almost every history. -/
private theorem ae_successCount (π : Policy 2) (n : ℕ) :
    ∀ᵐ h ∂canonicalLaw (bernoulliEnvironment ![1, 0]) π n,
      successCount 0 h = pullCount 0 h ∧ successCount 1 h = 0 := by
  have hQ (m : ℕ) : MeasurableSet
      {h : History 2 m | successCount 0 h = pullCount 0 h ∧ successCount 1 h = 0} :=
    (measurableSet_eq_fun (measurable_successCount 0) (measurable_pullCount 0)).inter
      (measurableSet_eq_fun (measurable_successCount 1) measurable_const)
  induction n with
  | zero => exact Filter.Eventually.of_forall fun h ↦ by simp [successCount, pullCount]
  | succ n ih =>
    rw [canonicalLaw_succ, ae_map_iff (History.measurable_snoc n).aemeasurable (hQ _)]
    refine Measure.ae_compProd_of_ae_ae ((History.measurable_snoc n) (hQ _)) ?_
    have h1 : ∀ᵐ x ∂(canonicalLaw (bernoulliEnvironment ![1, 0]) π n ⊗ₘ π.kernel n),
        successCount 0 x.1 = pullCount 0 x.1 ∧ successCount 1 x.1 = 0 :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [show (canonicalLaw (bernoulliEnvironment ![1, 0]) π n ⊗ₘ π.kernel n).map Prod.fst =
          canonicalLaw (bernoulliEnvironment ![1, 0]) π n from Measure.fst_compProd _ _]
        exact ih)
    filter_upwards [h1] with ⟨h, a⟩ hh
    rw [StochasticBandit.rewardKernel_apply]
    fin_cases a
    · filter_upwards [ae_law_zero] with r hr
      simp [successCount_snoc, pullCount_snoc, hr, hh.1, hh.2]
    · filter_upwards [ae_law_one] with r hr
      simp [successCount_snoc, pullCount_snoc, hr, hh.1, hh.2]

/-! ### The law of the number of plays of arm 1 -/

/- The canonical law of `n` rounds of Thompson sampling on the bandit with success probabilities
`1` and `0`. -/
local notation "lawTS " n:max => canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n

/- For `j ≤ n`, the chance of playing arm `1` after `n` rounds with `j` plays of it. The formula
gives `1` at `j = n + 1` and `0` at `j > n + 1`. -/
private noncomputable def chance (n j : ℕ) : ℝ := 1 / ((n + 2).choose (j + 1) : ℝ)

private theorem chance_nonneg (n j : ℕ) : 0 ≤ chance n j := by
  unfold chance; positivity

private theorem ae_kernel_one (n : ℕ) :
    ∀ᵐ h ∂lawTS n, (thompsonSampling.kernel n h).real {1} = chance n (pullCount 1 h) := by
  filter_upwards [ae_successCount thompsonSampling n] with h hh
  exact real_kernel_one h hh.1 hh.2

private theorem measurableSet_pullCount {n : ℕ} (J : ℕ → Prop) :
    MeasurableSet {h : History 2 n | J (pullCount 1 h)} :=
  (measurable_pullCount 1) (Set.to_countable {j | J j}).measurableSet

/- An expectation of a function of the number of plays of arm `1` is a finite sum. -/
private theorem integral_comp_pullCount (n : ℕ) (g : ℕ → ℝ) :
    ∫ h, g (pullCount 1 h) ∂lawTS n =
      ∑ j ∈ range (n + 1), g j * (lawTS n).real {h | pullCount 1 h = j} := by
  have hpt (h : History 2 n) : g (pullCount 1 h) =
      ∑ j ∈ range (n + 1), {h' : History 2 n | pullCount 1 h' = j}.indicator (fun _ ↦ g j) h := by
    rw [Finset.sum_eq_single (pullCount 1 h)]
    · simp [Set.indicator]
    · intro j _ hj
      simp [Set.indicator, Ne.symm hj]
    · intro hn
      exact absurd (mem_range.2 (Nat.lt_succ_of_le (pullCount_le 1 h))) hn
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_const _).indicator (measurableSet_pullCount (· = j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_pullCount (· = j)), smul_eq_mul, mul_comm]

/- One more round: the law of the count after `n + 1` rounds from the law after `n` rounds. -/
private theorem real_succ (n : ℕ) (J : ℕ → Prop) [DecidablePred J] :
    (lawTS (n + 1)).real {h | J (pullCount 1 h)} =
      ∫ h, ((if J (pullCount 1 h) then 1 - chance n (pullCount 1 h) else 0) +
        (if J (pullCount 1 h + 1) then chance n (pullCount 1 h) else 0)) ∂lawTS n := by
  set S : Set (History 2 n × Fin 2) := {x | J (pullCount 1 x.1 + if x.2 = 1 then 1 else 0)}
  have hS : MeasurableSet S := by
    have hm : Measurable fun x : History 2 n × Fin 2 ↦
        pullCount 1 x.1 + if x.2 = 1 then 1 else 0 :=
      ((measurable_pullCount 1).comp measurable_fst).add
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
          measurable_const)
    exact hm (Set.to_countable {j | J j}).measurableSet
  have hpre : (fun p : (History 2 n × Fin 2) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 (n + 1))) ⁻¹' {h | J (pullCount 1 h)} =
      Prod.fst ⁻¹' S := by
    ext ⟨⟨h, a⟩, r⟩
    simp [S, pullCount_snoc]
  have hfst : ((lawTS n ⊗ₘ thompsonSampling.kernel n) ⊗ₘ
      (bernoulliEnvironment ![1, 0]).rewardKernel n).map Prod.fst =
      lawTS n ⊗ₘ thompsonSampling.kernel n := Measure.fst_compProd _ _
  rw [canonicalLaw_succ, measureReal_def,
    Measure.map_apply (History.measurable_snoc n) (measurableSet_pullCount J), hpre,
    ← Measure.map_apply measurable_fst hS]
  rw [show ((canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n ⊗ₘ
      thompsonSampling.kernel n) ⊗ₘ (bernoulliEnvironment ![1, 0]).rewardKernel n).map Prod.fst =
      canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n ⊗ₘ
        thompsonSampling.kernel n from hfst,
    Measure.compProd_apply hS,
    ← integral_toReal (Kernel.measurable_kernel_prodMk_left hS).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_kernel_one n] with h hh
  rw [← measureReal_def]
  set c := chance n (pullCount 1 h)
  have h0 : (thompsonSampling.kernel n h).real {0} = 1 - c := by
    rw [← hh, show ({0} : Set (Fin 2)) = {1}ᶜ by ext a; fin_cases a <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton _)]
  by_cases hJ : J (pullCount 1 h) <;> by_cases hJ' : J (pullCount 1 h + 1)
  · rw [show Prod.mk h ⁻¹' S = Set.univ by
      ext a; fin_cases a <;> simp [S, hJ, hJ']]
    simp [hJ, hJ']
  · rw [show Prod.mk h ⁻¹' S = {0} by
      ext a; fin_cases a <;> simp [S, hJ, hJ']]
    simp [hJ, hJ', h0]
  · rw [show Prod.mk h ⁻¹' S = {1} by
      ext a; fin_cases a <;> simp [S, hJ, hJ']]
    simp [hJ, hJ', hh, c]
  · rw [show Prod.mk h ⁻¹' S = ∅ by
      ext a; fin_cases a <;> simp [S, hJ, hJ']]
    simp [hJ, hJ']

/- The law of the count after `n` rounds, as a sequence. -/
private noncomputable def dist (n j : ℕ) : ℝ := (lawTS n).real {h | pullCount 1 h = j}

/- The chance of at least `k` plays of arm `1` in `n` rounds. -/
private noncomputable def tail (n k : ℕ) : ℝ := (lawTS n).real {h | k ≤ pullCount 1 h}

private theorem dist_nonneg (n j : ℕ) : 0 ≤ dist n j := measureReal_nonneg

private theorem dist_eq_zero {n j : ℕ} (hj : n < j) : dist n j = 0 := by
  have : {h : History 2 n | pullCount 1 h = j} = ∅ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun he ↦ by have := pullCount_le 1 h; omega
  simp [dist, this]

private theorem dist_zero (j : ℕ) : dist 0 j = if j = 0 then 1 else 0 := by
  have hset : {h : History 2 0 | pullCount 1 h = j} = if j = 0 then Set.univ else ∅ := by
    ext h
    split_ifs with hj <;> simp [pullCount, hj, eq_comm]
  rw [dist, hset]
  split_ifs <;> simp

private theorem sum_ite_dist (n : ℕ) (g : ℕ → ℝ) :
    ∫ h, g (pullCount 1 h) ∂lawTS n = ∑ j ∈ range (n + 1), g j * dist n j :=
  integral_comp_pullCount n g

/- The law after one more round. -/
private theorem dist_succ (n j : ℕ) :
    dist (n + 1) j = dist n j * (1 - chance n j) +
      if 1 ≤ j then dist n (j - 1) * chance n (j - 1) else 0 := by
  have h := real_succ n (· = j)
  have h2 := sum_ite_dist n
    (fun i ↦ (if i = j then 1 - chance n i else 0) + if i + 1 = j then chance n i else 0)
  rw [h2] at h
  change dist (n + 1) j = _ at h
  rw [h]
  simp only [mul_comm _ (dist n _), mul_add, mul_ite, mul_zero, sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [dist_eq_zero (by simpa using hj), zero_mul]
  · split_ifs with hj
    · rw [Finset.sum_eq_single (j - 1)]
      · simp [show j - 1 + 1 = j by omega]
      · intro i _ hi
        simp [show i + 1 ≠ j by omega]
      · intro hn
        rw [dist_eq_zero (by simp at hn; omega), zero_mul]
        simp
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i + 1 ≠ j by omega]

private theorem tail_eq (n k : ℕ) :
    tail n k = ∑ j ∈ range (n + 1), (if k ≤ j then 1 else 0) * dist n j := by
  rw [← sum_ite_dist, tail, ← integral_indicator_one (measurableSet_pullCount (k ≤ ·))]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  simp [Set.indicator]

/- The chance of at least `k ≥ 1` plays after one more round. -/
private theorem tail_succ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    tail (n + 1) k = tail n k + dist n (k - 1) * chance n (k - 1) := by
  have h := real_succ n (k ≤ ·)
  have h2 := sum_ite_dist n
    (fun i ↦ (if k ≤ i then 1 - chance n i else 0) + if k ≤ i + 1 then chance n i else 0)
  rw [h2] at h
  change tail (n + 1) k = _ at h
  rw [h, tail_eq]
  have hpt (j : ℕ) : ((if k ≤ j then 1 - chance n j else 0) +
      (if k ≤ j + 1 then chance n j else 0)) * dist n j =
      (if k ≤ j then 1 else 0) * dist n j + if j = k - 1 then dist n j * chance n j else 0 := by
    by_cases h1 : k ≤ j
    · simp [h1, show k ≤ j + 1 by omega, show j ≠ k - 1 by omega]
    · by_cases h2 : j = k - 1
      · simp [h2, show k ≤ k - 1 + 1 by omega, show ¬k ≤ k - 1 by omega]
        ring
      · simp [h1, h2, show ¬k ≤ j + 1 by omega]
  simp_rw [hpt, sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  split_ifs with hm
  · rfl
  · rw [dist_eq_zero (by simp at hm; omega), zero_mul]

private theorem dist_zero_eq (n : ℕ) : dist n 0 = 1 / (n + 1) := by
  induction n with
  | zero => simp [dist_zero]
  | succ n ih =>
    rw [dist_succ, ih, chance]
    simp only [zero_add, Nat.choose_one_right, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte,
      add_zero]
    push_cast
    field_simp
    ring

private theorem dist_one_eq {n : ℕ} (hn : 1 ≤ n) : dist n 1 = 1 / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [dist_succ, dist_zero, chance]
  | succ n hn ih =>
    have h2 : ((n + 2).choose 2 : ℝ) * 2 = (n + 2) * (n + 1) := by
      have := Nat.add_one_mul_choose_eq (n + 1) 1
      simp only [Nat.choose_one_right] at this
      exact_mod_cast (by linarith : (n + 2).choose 2 * 2 = (n + 2) * (n + 1))
    rw [dist_succ, ih, dist_zero_eq, chance, chance]
    simp only [le_refl, ↓reduceIte, tsub_self, zero_add, Nat.choose_one_right,
      show (1 + 1 : ℕ) = 2 from rfl]
    have hc' : ((n + 2).choose 2 : ℝ) = (n + 2) * (n + 1) / 2 := by
      field_simp; linarith
    rw [hc']
    push_cast
    field_simp
    ring

/- The tail sums of the next binomial reciprocals. -/
private theorem tailSum_eq {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    ((k + 1 : ℝ) / k) / ((m + 1).choose k : ℝ) =
      chance m k + ((k + 1 : ℝ) / k) / ((m + 2).choose k : ℝ) := by
  have hA := Nat.add_one_mul_choose_eq (m + 1) k
  have hB := Nat.choose_mul_succ_eq (m + 1) k
  have hApos : 0 < (m + 1).choose k := Nat.choose_pos hkm
  have hd : ((m + 1 + 1 - k : ℕ) : ℝ) = m + 2 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hA' : ((m + 2).choose (k + 1) : ℝ) * (k + 1) = (m + 2) * (m + 1).choose k := by
    exact_mod_cast (by linarith : (m + 2).choose (k + 1) * (k + 1) = (m + 2) * (m + 1).choose k)
  have hB' : ((m + 2).choose k : ℝ) * (m + 2 - k) = (m + 1).choose k * (m + 2) := by
    rw [← hd]; exact_mod_cast hB.symm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < m + 2 - k := by
    have : (k : ℝ) ≤ m + 1 := by exact_mod_cast hkm
    linarith
  have hApos' : (0 : ℝ) < (m + 1).choose k := by exact_mod_cast hApos
  have hCpos : (0 : ℝ) < (m + 2).choose (k + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hBpos : (0 : ℝ) < (m + 2).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have e1 : ((m + 2).choose (k + 1) : ℝ) = (m + 2) * (m + 1).choose k / (k + 1) := by
    field_simp; linarith
  have e2 : ((m + 2).choose k : ℝ) = (m + 1).choose k * (m + 2) / (m + 2 - k) := by
    field_simp; linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk20 : (m + 2 - k : ℝ) ≠ 0 := hk2.ne'
  have hA0 : ((m + 1).choose k : ℝ) ≠ 0 := hApos'.ne'
  rw [chance, e1, e2]
  field_simp
  ring

/- The potential argument: at most a share `1 / k` of the chance of `k` plays goes on to
`k + 1` plays. -/
private theorem tail_succ_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : tail n (k + 1) ≤ tail n k / k := by
  set R : ℕ → ℝ := fun m ↦ ((k + 1 : ℝ) / k) / ((m + 1).choose k : ℝ)
  have hR0 (m : ℕ) : 0 ≤ R m := by positivity
  have hRle {m : ℕ} (hm : k ≤ m) : R m ≤ 1 / k := by
    have hc : k + 1 ≤ (m + 1).choose k := by
      have := Nat.choose_mono k (show k + 1 ≤ m + 1 by omega)
      simpa using this
    have hc' : (k + 1 : ℝ) ≤ (m + 1).choose k := by exact_mod_cast hc
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hA : (0 : ℝ) < (m + 1).choose k := by linarith
    simp only [R]
    rw [div_le_div_iff₀ hA hkR, div_mul_cancel₀ _ hkR.ne']
    linarith
  have hRs {m : ℕ} (hm : k ≤ m + 1) : R m = chance m k + R (m + 1) := tailSum_eq hk hm
  have key (m : ℕ) : tail m (k + 1) + dist m k * R m ≤ tail m k / k := by
    induction m with
    | zero =>
      have h1 : tail 0 (k + 1) = 0 := by
        rw [tail_eq]; simp
      have h2 : tail 0 k = 0 := by
        rw [tail_eq]; simp [dist_zero, show ¬k ≤ 0 by omega]
      rw [h1, h2, dist_zero]
      simp [show k ≠ 0 by omega]
    | succ m ih =>
      rw [tail_succ m (by omega : 1 ≤ k + 1), tail_succ m hk, dist_succ,
        show k + 1 - 1 = k by omega]
      simp only [hk, ↓reduceIte]
      have hc0 := chance_nonneg m k
      have hc1 := chance_nonneg m (k - 1)
      have hd0 := dist_nonneg m k
      have hd1 := dist_nonneg m (k - 1)
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      by_cases hkm : k ≤ m + 1
      · have hR := hRs hkm
        have hR1 := hRle hkm
        have hR1' := hR0 (m + 1)
        have : (dist m k * (1 - chance m k) + dist m (k - 1) * chance m (k - 1)) * R (m + 1) ≤
            dist m k * R (m + 1) + dist m (k - 1) * chance m (k - 1) * (1 / k) := by
          nlinarith [mul_nonneg (mul_nonneg hd0 hc0) hR1',
            mul_le_mul_of_nonneg_left hR1 (mul_nonneg hd1 hc1)]
        rw [add_div]
        have hdiv : dist m (k - 1) * chance m (k - 1) / k =
            dist m (k - 1) * chance m (k - 1) * (1 / k) := by ring
        rw [hdiv]
        nlinarith [ih, hR]
      · have e1 : dist m k = 0 := dist_eq_zero (by omega)
        have e2 : dist m (k - 1) = 0 := dist_eq_zero (by omega)
        rw [e1] at ih
        rw [e1, e2]
        simpa using ih
  have := key n
  have h := mul_nonneg (dist_nonneg n k) (hR0 n)
  linarith

/- The expected number of plays of arm `1` is the sum of the tail chances. -/
private theorem integral_pullCount_eq (n : ℕ) :
    ∫ h, (pullCount 1 h : ℝ) ∂lawTS n = ∑ k ∈ range n, tail n (k + 1) := by
  have hpt (h : History 2 n) : (pullCount 1 h : ℝ) =
      ∑ k ∈ range n,
        {h' : History 2 n | k + 1 ≤ pullCount 1 h'}.indicator (fun _ ↦ (1 : ℝ)) h := by
    have hf : (range n).filter (fun k ↦ k + 1 ≤ pullCount 1 h) = range (pullCount 1 h) := by
      ext k
      have := pullCount_le 1 h
      simp only [mem_filter, mem_range]
      omega
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [Finset.sum_boole, hf, card_range]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_const _).indicator (measurableSet_pullCount (k + 1 ≤ ·))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_pullCount _), smul_eq_mul, mul_one]
  rfl

private theorem sum_dist (n : ℕ) : ∑ j ∈ range (n + 1), dist n j = 1 := by
  have h := sum_ite_dist n (fun _ ↦ 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h
  exact h.symm

private theorem tail_one_eq (n : ℕ) : tail n 1 = 1 - dist n 0 := by
  have hs := sum_dist n
  rw [Finset.sum_range_succ'] at hs
  rw [tail_eq, Finset.sum_range_succ']
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, one_mul, nonpos_iff_eq_zero,
    one_ne_zero, zero_mul, add_zero]
  linarith

private theorem tail_two_eq {n : ℕ} (hn : 1 ≤ n) : tail n 2 = 1 - dist n 0 - dist n 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs := sum_dist (m + 1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hs
  rw [tail_eq, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ∀ i : ℕ, 2 ≤ i + 1 + 1 from fun i ↦ by omega, ↓reduceIte, one_mul,
    show ¬(2 ≤ 0 + 1) by omega, show ¬(2 ≤ 0) by omega, zero_mul, add_zero]
  linarith

/-! ### The law of the count and the regret -/

/-- **Thompson sampling with independent uniform priors on an arm with success probability 1 and an
arm with success probability 0 has not played the second arm after $n$ rounds with probability
$1/(n + 1)$, for every $n$.** Under the canonical law of $n$ rounds of Thompson sampling on the
Bernoulli bandit whose arm $0$ has success probability $1$ and whose arm $1$ has success probability
$0$, the number $N_n$ of plays of arm $1$ satisfies $P(N_n = 0) = 1/(n + 1)$; at $n = 0$ the
probability is $1$.

Source: derived here; the policy is Algorithm 1 (p. A:4) of S. Agrawal and N. Goyal, *Near-optimal
Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf. -/
theorem real_pullCount_eq_zero (n : ℕ) :
    (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n).real
      {h | pullCount 1 h = 0} = 1 / (n + 1) :=
  dist_zero_eq n

/-- **Thompson sampling with independent uniform priors on an arm with success probability 1 and an
arm with success probability 0 has played the second arm exactly once after $n$ rounds with
probability $1/2$, for every $n \ge 1$.** Under the canonical law of $n \ge 1$ rounds of Thompson
sampling on the Bernoulli bandit whose arm $0$ has success probability $1$ and whose arm $1$ has
success probability $0$, the number $N_n$ of plays of arm $1$ satisfies $P(N_n = 1) = 1/2$.

Source: derived here; the policy is Algorithm 1 (p. A:4) of S. Agrawal and N. Goyal, *Near-optimal
Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf. -/
theorem real_pullCount_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n).real
      {h | pullCount 1 h = 1} = 1 / 2 :=
  dist_one_eq hn

/-- **For Thompson sampling with independent uniform priors on an arm with success probability 1 and
an arm with success probability 0, the probability of at least $k + 1$ plays of the second arm in
$n$ rounds is at most $1/k$ times the probability of at least $k$ plays, for every $k \ge 1$.**
Under the canonical law of $n$ rounds of Thompson sampling on the Bernoulli bandit whose arm $0$ has
success probability $1$ and whose arm $1$ has success probability $0$, the number $N_n$ of plays of
arm $1$ satisfies $P(N_n \ge k + 1) \le P(N_n \ge k)/k$ for every $k \ge 1$; at $k = 1$ this is
$P(N_n \ge 2) \le P(N_n \ge 1)$.

Source: derived here; the policy is Algorithm 1 (p. A:4) of S. Agrawal and N. Goyal, *Near-optimal
Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf. -/
theorem real_pullCount_ge_succ_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n).real
        {h | k + 1 ≤ pullCount 1 h} ≤
      (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling n).real
        {h | k ≤ pullCount 1 h} / k :=
  tail_succ_le n hk

/- The regret is the expected number of plays of arm `1`: the case of the decomposition of the
regret by the gaps where the gaps are `0` and `1`. -/
private theorem regret_eq_integral_pullCount (n : ℕ) :
    regret (bernoulliEnvironment ![1, 0]) thompsonSampling n =
      ∫ h, (pullCount 1 h : ℝ) ∂lawTS n := by
  have hν : (bernoulliEnvironment ![1, 0]).HasFiniteMeans := by
    rw [params_eq]; exact bernoulliEnvironment_hasFiniteMeans _
  have hmean (i : Fin 2) : (bernoulliEnvironment ![1, 0]).mean i = (![1, 0] : Fin 2 → ℝ) i := by
    have := bernoulliEnvironment_mean (![1, 0] : Fin 2 → unitInterval) i
    rw [← params_eq] at this
    rw [this]
    fin_cases i <;> simp
  have hmax : (bernoulliEnvironment ![1, 0]).maxMean = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ by rw [hmean]; fin_cases i <;> simp
    · have := (bernoulliEnvironment ![1, 0]).mean_le_maxMean 0
      rw [hmean] at this
      simpa using this
  rw [regret_eq_sum_sub_mul_integral_pullCount _ _ hν, Fin.sum_univ_two, hmax, hmean, hmean]
  simp

private theorem tail_nonneg (n k : ℕ) : 0 ≤ tail n k := measureReal_nonneg

/-- **Thompson sampling with independent uniform priors on an arm with success probability 1 and an
arm with success probability 0 has regret at least $3/2 - 2/(n + 1)$ over $n$ rounds.** For the
Bernoulli bandit whose arm $0$ has success probability $1$ and whose arm $1$ has success probability
$0$, the regret of Thompson sampling over $n$ rounds is at least $3/2 - 2/(n + 1)$; the bound is
negative at $n = 0$ and equals $1/2$ at $n = 1$.

Source: derived here; the policy is Algorithm 1 (p. A:4) of S. Agrawal and N. Goyal, *Near-optimal
Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf. The regret decomposition is T. Lattimore
and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Lemma 4.5. -/
theorem le_regret (n : ℕ) :
    3 / 2 - 2 / (n + 1) ≤ regret (bernoulliEnvironment ![1, 0]) thompsonSampling n := by
  rw [regret_eq_integral_pullCount, integral_pullCount_eq]
  match n with
  | 0 => norm_num
  | 1 =>
    simp only [range_one, sum_singleton, zero_add, tail_one_eq, dist_zero_eq]
    norm_num
  | m + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 := Finset.sum_nonneg fun k (_ : k ∈ range m) ↦ tail_nonneg (m + 2) (k + 1 + 1 + 1)
    rw [show 0 + 1 + 1 = 2 from rfl, show 0 + 1 = 1 from rfl, tail_two_eq (by omega),
      tail_one_eq, dist_zero_eq, dist_one_eq (by omega)]
    push_cast
    have e : (2 : ℝ) / (m + 2 + 1) = 2 * (1 / (m + 2 + 1)) := by ring
    linarith

/-- **Thompson sampling with independent uniform priors on an arm with success probability 1 and an
arm with success probability 0 has regret at most $(e + 1)/2$ over every horizon.** For the
Bernoulli bandit whose arm $0$ has success probability $1$ and whose arm $1$ has success probability
$0$, the regret of Thompson sampling over $n$ rounds is at most $(e + 1)/2$ for every $n$.

Source: derived here; the policy is Algorithm 1 (p. A:4) of S. Agrawal and N. Goyal, *Near-optimal
Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf. The regret decomposition is T. Lattimore
and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Lemma 4.5. -/
theorem regret_le (n : ℕ) :
    regret (bernoulliEnvironment ![1, 0]) thompsonSampling n ≤ (Real.exp 1 + 1) / 2 := by
  rw [regret_eq_integral_pullCount, integral_pullCount_eq]
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  cases n with
  | zero => simp; linarith
  | succ m =>
    rw [Finset.sum_range_succ']
    have h1 : tail (m + 1) (0 + 1) ≤ 1 := by
      rw [zero_add, tail_one_eq]; linarith [dist_nonneg (m + 1) 0]
    have h2 (k : ℕ) : tail (m + 1) (k + 1 + 1) ≤ 1 / 2 / (k + 1).factorial := by
      induction k with
      | zero =>
        rw [show 0 + 1 + 1 = 2 from rfl, tail_two_eq (by omega), dist_zero_eq,
          dist_one_eq (by omega)]
        have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) + 1 : ℝ) := by positivity
        have e : (1 : ℝ) / 2 / ((0 + 1).factorial : ℕ) = 1 / 2 := by norm_num
        rw [e]
        linarith
      | succ k ih =>
        have h := tail_succ_le (m + 1) (k := k + 1 + 1) (by omega)
        have hk : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
        calc tail (m + 1) (k + 1 + 1 + 1) ≤ tail (m + 1) (k + 1 + 1) / ((k + 1 + 1 : ℕ) : ℝ) := h
          _ ≤ 1 / 2 / (k + 1).factorial / ((k + 1 + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right ih hk.le
          _ = 1 / 2 / (k + 1 + 1).factorial := by
            rw [Nat.factorial_succ (k + 1)]
            push_cast
            field_simp
    have hexp := Real.sum_le_exp_of_nonneg zero_le_one (m + 1)
    rw [Finset.sum_range_succ'] at hexp
    simp only [one_pow, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
    have hsum : ∑ k ∈ range m, tail (m + 1) (k + 1 + 1) ≤
        ∑ k ∈ range m, 1 / 2 / ((k + 1).factorial : ℝ) := Finset.sum_le_sum fun k _ ↦ h2 k
    have hsum' : ∑ k ∈ range m, 1 / 2 / ((k + 1).factorial : ℝ) =
        1 / 2 * ∑ k ∈ range m, 1 / ((k + 1).factorial : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

end Cslib.MachineLearning.Bandit.ThompsonSureArm
