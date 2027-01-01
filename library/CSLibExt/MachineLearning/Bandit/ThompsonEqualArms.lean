/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ThompsonSampling
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.BetaOrderStatistic
import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thompson sampling between two equally good arms

Does Thompson sampling split the plays evenly between two variants that are equally good? Thompson
sampling with uniform priors, $\mathrm{Beta}(1, 1)$ for each arm, samples a success rate for each
arm from its posterior and plays the arm with the larger sample; a reward equal to $1$ counts as a
success and every other reward as a failure. When every reward is $1$, the number $N_0$ of plays of
arm $0$ after $n$ rounds is uniform on $\{0, \dots, n\}$; when every reward is $0$, the difference
of the numbers of plays has a smaller second moment than for a fair coin when $n \ge 2$.

* `thompsonSampling_real_zero_of_successes`: after a history of $t$ rounds in which every play of
  each arm succeeded, with $n_0$ and $n_1$ plays of the two arms, Thompson sampling plays arm $0$
  with probability $(n_0 + 1)/(t + 2)$.
* `thompsonSampling_real_zero_of_failures`: after a history of $t$ rounds in which every play
  failed, it plays arm $0$ with probability $(n_1 + 1)/(t + 2)$.
* `pullCount_uniform`: for two arms whose rewards are $1$ almost surely, the number of plays of arm
  $0$ after $n$ rounds takes each value $j \le n$ with probability $1/(n + 1)$, and the mean of
  $(N_0 - N_1)^2$ is $n(n + 2)/3$.
* `pullCount_sq_of_fair`: for every bandit with two arms and every policy that plays arm $0$ with
  probability $1/2$ after every history, the mean of $(N_0 - N_1)^2$ after $n$ rounds is $n$.
* `moments_pullCount`: for two arms whose rewards are $0$ almost surely, the mean of $N_0$ after $n$
  rounds is $n/2$, and for $n \ge 1$ the mean of $(N_0 - N_1)^2$ is $(n + 2)/3$.

**Reading.** The second moment of the difference $N_0 - N_1$ of the numbers of plays after $n$
rounds is $n(n + 2)/3$ for Thompson sampling on two arms whose every reward is $1$, as uneven as a
uniform draw of the split; it is $n$ when each round is decided by a fair coin; and it is
$(n + 2)/3$, about $n/3$, for Thompson sampling on two arms whose every reward is $0$ and $n \ge 1$,
less than for a fair coin when $n \ge 2$. By the first two theorems, after successes the arm played
more often is the more likely to be played, as in an urn that adds a ball of the color drawn; after
failures, the arm played less often is.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5) (2017).
* A. Kalvit and A. Zeevi, *A closer look at the worst-case behavior of multi-armed bandit
  algorithms*, NeurIPS 2021.
* F. Eggenberger and G. Pólya, *Über die Statistik verketteter Vorgänge*, Zeitschrift für Angewandte
  Mathematik und Mechanik 3 (1923).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ThompsonEqualArms

open MeasureTheory ProbabilityTheory

section Proofs

-- the beta function with one parameter equal to one
private lemma beta_one_right {x : ℝ} (hx : 0 < x) : beta x 1 = 1 / x := by
  unfold beta
  rw [Real.Gamma_one, Real.Gamma_add_one hx.ne', mul_one]
  have := (Real.Gamma_pos_of_pos hx).ne'
  field_simp

private lemma beta_one_left {x : ℝ} (hx : 0 < x) : beta 1 x = 1 / x := by
  rw [ProbabilityTheory.beta_comm, beta_one_right hx]

-- a beta law gives no mass to points
private lemma betaMeasure_singleton (a b x : ℝ) : betaMeasure a b {x} = 0 :=
  (withDensity_absolutelyContinuous _ _) (Real.volume_singleton)

-- the chance that the draw of arm 1 is below that of arm 0, for independent draws
private lemma pi_fin_two_lt (μ : Fin 2 → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] :
    Measure.pi μ {q | q 1 < q 0} = ∫⁻ x, μ 1 (Set.Iio x) ∂μ 0 := by
  have hμ : μ = ![μ 0, μ 1] := by
    funext k
    fin_cases k <;> rfl
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hpre := (measurePreserving_finTwoArrow_vec (μ 0) (μ 1)).measure_preimage
    hS.nullMeasurableSet
  have hset : MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.2 < p.1} =
      {q : Fin 2 → ℝ | q 1 < q 0} := by
    ext q
    simp [MeasurableEquiv.finTwoArrow]
  rw [hset] at hpre
  rw [hμ, hpre, Measure.prod_apply hS]
  rfl

-- the lower tail of a beta law with second parameter one
private lemma betaMeasure_Iio_succ_one (b : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaMeasure ((b : ℝ) + 1) 1 (Set.Iio x) = ENNReal.ofReal (x ^ (b + 1)) := by
  have : NullSingletonClass (betaMeasure ((b : ℝ) + 1) 1) := ⟨fun y => betaMeasure_singleton _ _ y⟩
  have := isProbabilityMeasureBeta (α := (b : ℝ) + 1) (β := 1) (by positivity) one_pos
  rw [measure_congr Iio_ae_eq_Iic]
  have h := betaMeasure_nat_real_Iic b 0 (x := x) ⟨hx.1.le, hx.2.le⟩
  simp only [Nat.cast_zero, zero_add, add_zero] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, h]
  congr 1
  simp [binomTail]

-- the lower tail of a beta law with first parameter one
private lemma betaMeasure_Iio_one_succ (b : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaMeasure 1 ((b : ℝ) + 1) (Set.Iio x) = ENNReal.ofReal (1 - (1 - x) ^ (b + 1)) := by
  have : NullSingletonClass (betaMeasure 1 ((b : ℝ) + 1)) := ⟨fun y => betaMeasure_singleton _ _ y⟩
  have := isProbabilityMeasureBeta (α := 1) (β := (b : ℝ) + 1) one_pos (by positivity)
  rw [measure_congr Iio_ae_eq_Iic]
  have h := betaMeasure_nat_real_Iic 0 b (x := x) ⟨hx.1.le, hx.2.le⟩
  simp only [Nat.cast_zero, zero_add] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, h]
  congr 1
  have h0 := binomTail_eq_mass_add_of_le (n := b + 1) (k := 0) (Nat.zero_le _) x
  rw [binomTail_zero] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    zero_add] at h0
  linarith

-- the chance that a draw of `Beta(b + 1, 1)` is below an independent draw of `Beta(a + 1, 1)`
private lemma lintegral_succ (a b : ℕ) :
    ∫⁻ x, betaMeasure ((b : ℝ) + 1) 1 (Set.Iio x) ∂betaMeasure ((a : ℝ) + 1) 1 =
      ENNReal.ofReal ((a + 1) / (a + b + 2)) := by
  have hpm := isProbabilityMeasureBeta (α := (a : ℝ) + 1) (β := 1) (by positivity) one_pos
  have hae : ∀ᵐ x ∂betaMeasure ((a : ℝ) + 1) 1,
      betaMeasure ((b : ℝ) + 1) 1 (Set.Iio x) = ENNReal.ofReal (x ^ (b + 1)) :=
    (ae_mem_Ioo_betaMeasure _ _).mono fun x hx => betaMeasure_Iio_succ_one b hx
  have hint : Integrable (fun x : ℝ => x ^ (b + 1)) (betaMeasure ((a : ℝ) + 1) 1) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_betaMeasure ((a : ℝ) + 1) 1] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hx.1 _)]
    exact pow_le_one₀ hx.1.le hx.2.le
  have hnn : 0 ≤ᵐ[betaMeasure ((a : ℝ) + 1) 1] fun x : ℝ => x ^ (b + 1) := by
    filter_upwards [ae_mem_Ioo_betaMeasure ((a : ℝ) + 1) 1] with x hx
    exact (pow_pos hx.1 _).le
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hm := integral_pow_mul_one_sub_pow_betaMeasure (α := (a : ℝ) + 1) (β := 1)
    (by positivity) one_pos (b + 1) 0
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at hm
  rw [hm, beta_one_right (by positivity), beta_one_right (by positivity)]
  push_cast
  field_simp
  ring

-- the chance that a draw of `Beta(1, b + 1)` is below an independent draw of `Beta(1, a + 1)`
private lemma lintegral_fail (a b : ℕ) :
    ∫⁻ x, betaMeasure 1 ((b : ℝ) + 1) (Set.Iio x) ∂betaMeasure 1 ((a : ℝ) + 1) =
      ENNReal.ofReal ((b + 1) / (a + b + 2)) := by
  have hpm := isProbabilityMeasureBeta (α := 1) (β := (a : ℝ) + 1) one_pos (by positivity)
  have hae : ∀ᵐ x ∂betaMeasure 1 ((a : ℝ) + 1),
      betaMeasure 1 ((b : ℝ) + 1) (Set.Iio x) = ENNReal.ofReal (1 - (1 - x) ^ (b + 1)) :=
    (ae_mem_Ioo_betaMeasure _ _).mono fun x hx => betaMeasure_Iio_one_succ b hx
  have hint : Integrable (fun x : ℝ => (1 - x) ^ (b + 1)) (betaMeasure 1 ((a : ℝ) + 1)) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_betaMeasure 1 ((a : ℝ) + 1)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos (by linarith [hx.2]) _)]
    exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
  have hint' : Integrable (fun x : ℝ => 1 - (1 - x) ^ (b + 1)) (betaMeasure 1 ((a : ℝ) + 1)) :=
    (integrable_const 1).sub hint
  have hnn : 0 ≤ᵐ[betaMeasure 1 ((a : ℝ) + 1)] fun x : ℝ => 1 - (1 - x) ^ (b + 1) := by
    filter_upwards [ae_mem_Ioo_betaMeasure 1 ((a : ℝ) + 1)] with x hx
    have := pow_le_one₀ (n := b + 1) (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)
      (by linarith [hx.1])
    change (0 : ℝ) ≤ 1 - (1 - x) ^ (b + 1)
    linarith
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint' hnn]
  congr 1
  have hm := integral_pow_mul_one_sub_pow_betaMeasure (α := 1) (β := (a : ℝ) + 1)
    one_pos (by positivity) 0 (b + 1)
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at hm
  rw [integral_sub (integrable_const 1) hint, hm, integral_const, beta_one_left (by positivity),
    beta_one_left (by positivity)]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  push_cast
  field_simp
  ring

-- the event that arm 0 has the largest of two draws
private lemma setOf_fin_two :
    {q : Fin 2 → ℝ | ∀ j, j ≠ 0 → q j < q 0} = {q | q 1 < q 0} := by
  ext q
  constructor
  · intro hq
    exact hq 1 (by decide)
  · intro hq j hj
    fin_cases j
    · exact absurd rfl hj
    · exact hq

-- the two pull counts add up to the number of rounds
private lemma pullCount_add {t : ℕ} (h : History 2 t) :
    (pullCount 0 h : ℝ) + pullCount 1 h = t := by
  have := sum_pullCount h
  rw [Fin.sum_univ_two] at this
  exact_mod_cast this

-- a function of the plays of arm 0 is bounded on the histories of `t` rounds
private lemma abs_le_sum_range (F : ℕ → ℝ) {t j : ℕ} (hj : j ≤ t) :
    |F j| ≤ ∑ k ∈ Finset.range (t + 1), |F k| :=
  Finset.single_le_sum (f := fun k => |F k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

-- a function of the plays of arm 0 is integrable for a finite measure on the histories
private lemma integrable_pullCount {t : ℕ} (μ : Measure (History 2 t)) [IsFiniteMeasure μ]
    (F : ℕ → ℝ) : Integrable (fun h => F (pullCount 0 h)) μ :=
  Integrable.of_bound (C := ∑ k ∈ Finset.range (t + 1), |F k|)
    ((measurable_of_countable F).comp (measurable_pullCount 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs]; exact abs_le_sum_range F (pullCount_le 0 h))

-- one round of the canonical model, for a function of the plays of arm 0
private lemma integral_succ (ν : StochasticBandit 2) (π : Policy 2) (t : ℕ) (F : ℕ → ℝ) :
    ∫ h, F (pullCount 0 h) ∂canonicalLaw ν π (t + 1) =
      ∫ h, ((π.kernel t h).real {0} * F (pullCount 0 h + 1) +
        (π.kernel t h).real {1} * F (pullCount 0 h)) ∂canonicalLaw ν π t := by
  have hF : Measurable fun h : History 2 (t + 1) => F (pullCount 0 h) :=
    (measurable_of_countable F).comp (measurable_pullCount 0)
  rw [canonicalLaw_succ, integral_map (History.measurable_snoc t).aemeasurable
    hF.aestronglyMeasurable]
  simp only [pullCount_snoc]
  set G : History 2 t × Fin 2 → ℝ := fun q => F (pullCount 0 q.1 + if q.2 = 0 then 1 else 0)
    with hG
  have hGm : Measurable G :=
    (measurable_of_countable F).comp (((measurable_pullCount 0).comp measurable_fst).add
      (Measurable.ite (measurableSet_singleton 0 |>.preimage measurable_snd) measurable_const
        measurable_const))
  have hGb : ∀ q, |G q| ≤ ∑ k ∈ Finset.range (t + 2), |F k| := fun q =>
    abs_le_sum_range F (by have := pullCount_le 0 q.1; split_ifs <;> omega)
  have hint1 : Integrable (fun p : (History 2 t × Fin 2) × ℝ => G p.1)
      ((canonicalLaw ν π t ⊗ₘ π.kernel t) ⊗ₘ ν.rewardKernel t) :=
    Integrable.of_bound (hGm.comp measurable_fst).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb p.1)
  have hint2 : Integrable G (canonicalLaw ν π t ⊗ₘ π.kernel t) :=
    Integrable.of_bound hGm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hGb q)
  change ∫ p, G p.1 ∂((canonicalLaw ν π t ⊗ₘ π.kernel t) ⊗ₘ ν.rewardKernel t) = _
  rw [Measure.integral_compProd hint1]
  simp only [integral_const, probReal_univ, one_smul]
  rw [Measure.integral_compProd hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [hG, smul_eq_mul]

-- if every reward is `c` almost surely, every reward of the history is `c` almost surely
private lemma ae_reward_eq {ν : StochasticBandit 2} (π : Policy 2) {c : ℝ}
    (hν : ∀ k, ∀ᵐ x ∂ν.law k, x = c) (t : ℕ) :
    ∀ᵐ h ∂canonicalLaw ν π t, ∀ s, (h s).2 = c := by
  rw [ae_all_iff]
  intro s
  have hmap := map_take_action_reward_canonicalLaw ν π s
  have hf := History.measurable_take_action_reward (k := 2) s
  have hS : MeasurableSet {p : (History 2 s × Fin 2) × ℝ | p.2 ≠ c} :=
    (measurableSet_singleton c).compl.preimage measurable_snd
  rw [ae_iff]
  have heq : canonicalLaw ν π t {h | ¬ (h s).2 = c} =
      ((canonicalLaw ν π s ⊗ₘ π.kernel s) ⊗ₘ ν.rewardKernel s) {p | p.2 ≠ c} := by
    rw [← hmap, Measure.map_apply hf hS]
    rfl
  rw [heq, Measure.compProd_apply hS]
  refine (lintegral_congr fun q => ?_).trans lintegral_zero
  rw [StochasticBandit.rewardKernel_apply]
  exact ae_iff.1 (hν q.2)

-- the two arms of a law on two points
private lemma real_one_eq (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    μ.real {1} = 1 - μ.real {0} := by
  have h := sum_measureReal_singleton (μ := μ) (Finset.univ : Finset (Fin 2))
  rw [Fin.sum_univ_two, Finset.coe_univ, probReal_univ] at h
  linarith

-- all rewards one: every play is a success
private lemma successCount_of_rewards_one {t : ℕ} {h : History 2 t} (hh : ∀ s, (h s).2 = 1)
    (k : Fin 2) : successCount k h = pullCount k h := by
  unfold successCount pullCount
  congr 1
  ext s
  simp [hh s]

-- all rewards zero: no play is a success
private lemma successCount_of_rewards_zero {t : ℕ} {h : History 2 t} (hh : ∀ s, (h s).2 = 0)
    (k : Fin 2) : successCount k h = 0 := by
  unfold successCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  rw [hh s] at hs
  exact zero_ne_one hs.2

-- the urn step keeps the uniform law
private lemma sum_urn (t : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ Finset.range (t + 1), (((j : ℝ) + 1) / (t + 2) * F (j + 1) +
      (1 - ((j : ℝ) + 1) / (t + 2)) * F j)) / (t + 1) =
      (∑ j ∈ Finset.range (t + 2), F j) / (t + 2) := by
  have h1 : ∑ j ∈ Finset.range (t + 1), ((j : ℝ) + 1) * F (j + 1) =
      ∑ j ∈ Finset.range (t + 2), (j : ℝ) * F j := by
    rw [Finset.sum_range_succ' (fun j => (j : ℝ) * F j)]
    push_cast
    simp
  have h2 : ∑ j ∈ Finset.range (t + 1), ((t : ℝ) + 1 - j) * F j =
      ∑ j ∈ Finset.range (t + 2), ((t : ℝ) + 1 - j) * F j := by
    rw [Finset.sum_range_succ _ (t + 1)]
    push_cast
    simp
  have h3 : ∑ j ∈ Finset.range (t + 1), (((j : ℝ) + 1) / (t + 2) * F (j + 1) +
      (1 - ((j : ℝ) + 1) / (t + 2)) * F j) =
      (∑ j ∈ Finset.range (t + 1), ((j : ℝ) + 1) * F (j + 1) +
        ∑ j ∈ Finset.range (t + 1), ((t : ℝ) + 1 - j) * F j) / (t + 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [h3, h1, h2, ← Finset.sum_add_distrib]
  have h4 : ∑ j ∈ Finset.range (t + 2), ((j : ℝ) * F j + ((t : ℝ) + 1 - j) * F j) =
      ((t : ℝ) + 1) * ∑ j ∈ Finset.range (t + 2), F j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  field_simp

-- the sum of the squares of `2 j - n` over the first `m` values of `j`
private lemma sum_range_sq (n m : ℕ) :
    ∑ j ∈ Finset.range m, (2 * (j : ℝ) - n) ^ 2 =
      2 * (2 * (m : ℝ) ^ 3 - 3 * m ^ 2 + m) / 3 - 2 * n * m * (m - 1) + n ^ 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end Proofs

/-- **After a history of $t$ rounds of two arms in which every play succeeded, Thompson sampling
with uniform priors plays arm $0$ with probability $(n_0 + 1)/(t + 2)$, where $n_0$ is the number of
plays of arm $0$.** The posteriors are $\mathrm{Beta}(n_0 + 1, 1)$ and $\mathrm{Beta}(n_1 + 1, 1)$;
for $0 \le x \le 1$ the second gives the mass $x^{n_1 + 1}$ below $x$, and the mean of this mass
under the first is $(n_0 + 1)/(n_0 + n_1 + 2)$. Let $h$ be a history of $t$ rounds of two arms in
which the number of successes of each arm equals its number of plays, $n_0$ and $n_1 = t - n_0$.
Then Thompson sampling with $\mathrm{Beta}(1, 1)$ priors plays arm $0$ after $h$ with probability
$(n_0 + 1)/(t + 2)$.

Source: Thompson sampling with uniform priors on Bernoulli arms is the rule of S. Agrawal and N.
Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5) (2017), as written on its
sampler. The probability is written here for this sampler, with a proof from its Beta laws. -/
theorem thompsonSampling_real_zero_of_successes {t : ℕ} (h : History 2 t)
    (hs : ∀ k, successCount k h = pullCount k h) :
    (thompsonSampling.kernel t h).real {0} = (pullCount 0 h + 1) / (t + 2) := by
  set μ : Fin 2 → Measure ℝ := fun k => betaMeasure ((pullCount k h : ℝ) + 1) 1 with hμ
  have hdraw : thompsonDraw h = Measure.pi μ := by
    unfold thompsonDraw
    congr 1
    funext k
    rw [hs k, Nat.sub_self]
    simp [μ, add_comm]
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
    isProbabilityMeasureBeta (by positivity) one_pos
  rw [measureReal_def, thompsonSampling_probability_matching, setOf_fin_two, hdraw,
    pi_fin_two_lt, lintegral_succ, ENNReal.toReal_ofReal (by positivity)]
  have := pullCount_add h
  rw [show (pullCount 0 h : ℝ) + pullCount 1 h + 2 = t + 2 by linarith]

/-- **After a history of $t$ rounds of two arms in which every play failed, Thompson sampling with
uniform priors plays arm $0$ with probability $(n_1 + 1)/(t + 2)$, where $n_1$ is the number of
plays of arm $1$.** The posteriors are $\mathrm{Beta}(1, n_0 + 1)$ and $\mathrm{Beta}(1, n_1 + 1)$;
for $0 \le x \le 1$ the second gives the mass $1 - (1 - x)^{n_1 + 1}$ below $x$, and the mean of
$(1 - x)^{n_1 + 1}$ under the first is $(n_0 + 1)/(n_0 + n_1 + 2)$. Let $h$ be a history of $t$
rounds of two arms in which no play succeeded, with $n_0$ and $n_1 = t - n_0$ plays of the two arms.
Then Thompson sampling with $\mathrm{Beta}(1, 1)$ priors plays arm $0$ after $h$ with probability
$(n_1 + 1)/(t + 2)$.

Source: Thompson sampling with uniform priors on Bernoulli arms is the rule of S. Agrawal and N.
Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5) (2017), as written on its
sampler. The probability is written here for this sampler, with a proof from its Beta laws. -/
theorem thompsonSampling_real_zero_of_failures {t : ℕ} (h : History 2 t)
    (hs : ∀ k, successCount k h = 0) :
    (thompsonSampling.kernel t h).real {0} = (pullCount 1 h + 1) / (t + 2) := by
  set μ : Fin 2 → Measure ℝ := fun k => betaMeasure 1 ((pullCount k h : ℝ) + 1) with hμ
  have hdraw : thompsonDraw h = Measure.pi μ := by
    unfold thompsonDraw
    congr 1
    funext k
    rw [hs k, Nat.sub_zero]
    simp [μ, add_comm]
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
    isProbabilityMeasureBeta one_pos (by positivity)
  rw [measureReal_def, thompsonSampling_probability_matching, setOf_fin_two, hdraw,
    pi_fin_two_lt, lintegral_fail, ENNReal.toReal_ofReal (by positivity)]
  have := pullCount_add h
  rw [show (pullCount 0 h : ℝ) + pullCount 1 h + 2 = t + 2 by linarith]

/-- **For two arms whose rewards are $1$ almost surely, the number of plays of arm $0$ by Thompson
sampling with uniform priors after $n$ rounds is uniform on $\{0, \dots, n\}$, so the difference
$N_0 - N_1$ of the numbers of plays has second moment $n(n + 2)/3$.** After $j$ plays of arm $0$ in
$t$ rounds, the next round plays it with probability $(j + 1)/(t + 2)$, the rule of a Pólya urn, and
this step keeps the uniform law. Let $\nu$ be a bandit with two arms whose reward laws give the
reward $1$ almost surely, and let $n \in \mathbb{N}$. Then under the law of the first $n$ rounds of
Thompson sampling with $\mathrm{Beta}(1, 1)$ priors on $\nu$:

1. for every $j \le n$, the probability that arm $0$ is played exactly $j$ times is $1/(n + 1)$;
2. the mean of $(N_0 - N_1)^2$ is $n(n + 2)/3$.

Source: in substance, the finite uniform law is that of the urn of F. Eggenberger and G. Pólya,
*Über die Statistik verketteter Vorgänge*, Zeitschrift für Angewandte Mathematik und Mechanik 3
(1923), started with one ball of each colour, and the uniform limit of the share of plays is in A.
Kalvit and A. Zeevi, *A closer look at the worst-case behavior of multi-armed bandit algorithms*,
NeurIPS 2021; written here for this sampler, and the proof under its canonical law is derived here.
-/
theorem pullCount_uniform {ν : StochasticBandit 2} (hν : ∀ k, ∀ᵐ x ∂ν.law k, x = 1) (n : ℕ) :
    (∀ j ≤ n, (canonicalLaw ν thompsonSampling n).real {h | pullCount 0 h = j} = 1 / (n + 1)) ∧
      ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2 ∂canonicalLaw ν thompsonSampling n =
        n * (n + 2) / 3 := by
  have key : ∀ (t : ℕ) (F : ℕ → ℝ),
      ∫ h, F (pullCount 0 h) ∂canonicalLaw ν thompsonSampling t =
        (∑ j ∈ Finset.range (t + 1), F j) / (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro F
      rw [canonicalLaw_zero]
      refine (integral_dirac' _ _ ((measurable_of_countable F).comp
        (measurable_pullCount 0)).stronglyMeasurable).trans ?_
      simp [pullCount]
    | succ t ih =>
      intro F
      rw [integral_succ]
      have hae := ae_reward_eq thompsonSampling hν t
      have hcongr : ∀ᵐ h ∂canonicalLaw ν thompsonSampling t,
          (thompsonSampling.kernel t h).real {0} * F (pullCount 0 h + 1) +
            (thompsonSampling.kernel t h).real {1} * F (pullCount 0 h) =
          (fun j : ℕ => ((j : ℝ) + 1) / (t + 2) * F (j + 1) +
            (1 - ((j : ℝ) + 1) / (t + 2)) * F j) (pullCount 0 h) := by
        filter_upwards [hae] with h hh
        rw [real_one_eq, thompsonSampling_real_zero_of_successes h
          (successCount_of_rewards_one hh)]
      rw [integral_congr_ae hcongr]
      refine (ih (fun j : ℕ => ((j : ℝ) + 1) / (t + 2) * F (j + 1) +
        (1 - ((j : ℝ) + 1) / (t + 2)) * F j)).trans ?_
      rw [sum_urn]
      push_cast
      ring_nf
  refine ⟨fun j hj => ?_, ?_⟩
  swap
  · have hc : ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2 ∂canonicalLaw ν thompsonSampling n =
        ∫ h, (fun k : ℕ => (2 * (k : ℝ) - n) ^ 2) (pullCount 0 h)
          ∂canonicalLaw ν thompsonSampling n := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      have := pullCount_add h
      simp only
      rw [show (pullCount 1 h : ℝ) = n - pullCount 0 h by linarith]
      ring
    rw [hc]
    refine (key n (fun k : ℕ => (2 * (k : ℝ) - n) ^ 2)).trans ?_
    rw [sum_range_sq]
    push_cast
    field_simp
    ring
  have hset : (canonicalLaw ν thompsonSampling n).real {h | pullCount 0 h = j} =
      ∫ h, (fun k : ℕ => if k = j then (1 : ℝ) else 0) (pullCount 0 h)
        ∂canonicalLaw ν thompsonSampling n := by
    have hm := integral_indicator_one (μ := canonicalLaw ν thompsonSampling n)
      ((measurable_pullCount 0) (measurableSet_singleton j))
    refine hm.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun h => ?_))
    by_cases hj' : pullCount 0 h = j
    · simp [Set.indicator, hj']
    · simp [Set.indicator, hj']
  rw [hset]
  refine (key n (fun k : ℕ => if k = j then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_ite_eq']
  simp [show j < n + 1 by omega]

/-- **For every bandit with two arms and every policy that plays arm $0$ with probability $1/2$
after every history, the difference $N_0 - N_1$ of the numbers of plays after $n$ rounds has second
moment $n$.** Each round adds $1$ or $-1$ to the difference with probability $1/2$ each, so the mean
of its square grows by $1$ per round. Let $\nu$ be a bandit with two arms, $\pi$ a policy of two
arms that plays arm $0$ with probability $1/2$ after every history, and $n \in \mathbb{N}$. Then
under the law of the first $n$ rounds of $\pi$ on $\nu$, the mean of $(N_0 - N_1)^2$ is $n$.

Source: this is the second moment of a simple symmetric random walk; written here for the play
counts of every policy that is fair after every history, and the proof is derived here. -/
theorem pullCount_sq_of_fair {ν : StochasticBandit 2} {π : Policy 2}
    (hπ : ∀ t h, (π.kernel t h).real {0} = 1 / 2) (n : ℕ) :
    ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2 ∂canonicalLaw ν π n = (n : ℝ) := by
  have key : ∀ t : ℕ, ∫ h, (2 * (pullCount 0 h : ℝ) - t) ^ 2 ∂canonicalLaw ν π t = (t : ℝ) := by
    intro t
    induction t with
    | zero =>
      rw [canonicalLaw_zero]
      refine (integral_dirac' (fun h : History 2 0 => (2 * (pullCount 0 h : ℝ) - ((0 : ℕ) : ℝ)) ^ 2)
        _ ((measurable_of_countable (fun j : ℕ => (2 * (j : ℝ) - ((0 : ℕ) : ℝ)) ^ 2)).comp
          (measurable_pullCount 0)).stronglyMeasurable).trans ?_
      simp [pullCount]
    | succ t ih =>
      have h1 := integral_succ ν π t (fun j => (2 * (j : ℝ) - ((t + 1 : ℕ) : ℝ)) ^ 2)
      have h2 : ∫ h, ((π.kernel t h).real {0} * (2 * ((pullCount 0 h + 1 : ℕ) : ℝ) -
          ((t + 1 : ℕ) : ℝ)) ^ 2 + (π.kernel t h).real {1} * (2 * (pullCount 0 h : ℝ) -
            ((t + 1 : ℕ) : ℝ)) ^ 2) ∂canonicalLaw ν π t =
          ∫ h, ((2 * (pullCount 0 h : ℝ) - t) ^ 2 + 1) ∂canonicalLaw ν π t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only
        rw [real_one_eq, hπ]
        push_cast
        ring
      rw [h1, h2, integral_add (integrable_pullCount _ (fun j => (2 * (j : ℝ) - t) ^ 2))
        (integrable_const _), ih, integral_const, probReal_univ, one_smul]
      push_cast
      ring
  rw [← key n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have := pullCount_add h
  simp only
  rw [show (pullCount 1 h : ℝ) = n - pullCount 0 h by linarith]
  ring

/-- **For two arms whose rewards are $0$ almost surely, the number $N_0$ of plays of arm $0$ by
Thompson sampling with uniform priors after $n$ rounds has mean $n/2$, and for $n \ge 1$ the mean of
$(N_0 - N_1)^2$ is $(n + 2)/3$.** After $j$ plays of arm $0$ in $t$ rounds, the next round plays it
with probability $(t - j + 1)/(t + 2)$, so the mean of $(N_0 - N_1)^2$ after $t + 1$ rounds is
$t/(t + 2)$ times that after $t$ rounds, plus $1$. Let $\nu$ be a bandit with two arms whose reward
laws give the reward $0$ almost surely, and let $n \in \mathbb{N}$. Then under the law of the first
$n$ rounds of Thompson sampling with $\mathrm{Beta}(1, 1)$ priors on $\nu$:

1. the mean of $N_0$ is $n/2$;
2. if $n \ge 1$, the mean of $(N_0 - N_1)^2$ is $(n + 2)/3$.

Source: in substance, the limit $1/2$ of the share of plays of an arm is in A. Kalvit and A. Zeevi,
*A closer look at the worst-case behavior of multi-armed bandit algorithms*, NeurIPS 2021; the
moments for every $n$ are written here for this sampler, and their proof is derived here. -/
theorem moments_pullCount {ν : StochasticBandit 2} (hν : ∀ k, ∀ᵐ x ∂ν.law k, x = 0) (n : ℕ) :
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν thompsonSampling n = n / 2 ∧
    (1 ≤ n → ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2 ∂canonicalLaw ν thompsonSampling n =
      (n + 2) / 3) := by
  -- one round when every play fails: arm 0 with probability `(t - N₀ + 1) / (t + 2)`
  have step : ∀ (t : ℕ) (F : ℕ → ℝ),
      ∫ h, F (pullCount 0 h) ∂canonicalLaw ν thompsonSampling (t + 1) =
        ∫ h, (fun j : ℕ => ((t : ℝ) - j + 1) / (t + 2) * F (j + 1) +
          (1 - ((t : ℝ) - j + 1) / (t + 2)) * F j) (pullCount 0 h)
            ∂canonicalLaw ν thompsonSampling t := by
    intro t F
    rw [integral_succ]
    refine integral_congr_ae ?_
    filter_upwards [ae_reward_eq thompsonSampling hν t] with h hh
    rw [real_one_eq, thompsonSampling_real_zero_of_failures h (successCount_of_rewards_zero hh)]
    have := pullCount_add h
    rw [show (pullCount 1 h : ℝ) = t - pullCount 0 h by linarith]
  have hint : ∀ (t : ℕ) (F : ℕ → ℝ), Integrable (fun h => F (pullCount 0 h))
      (canonicalLaw ν thompsonSampling t) := fun t F => integrable_pullCount _ F
  -- the mean
  have hmean : ∀ t : ℕ, ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν thompsonSampling t = t / 2 := by
    intro t
    induction t with
    | zero =>
      rw [canonicalLaw_zero]
      refine (integral_dirac' _ _ ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
        (measurable_pullCount 0)).stronglyMeasurable).trans ?_
      simp [pullCount]
    | succ t ih =>
      have h1 := step t (fun j => (j : ℝ))
      have h2 : ∫ h, (fun j : ℕ => ((t : ℝ) - j + 1) / (t + 2) * ((j + 1 : ℕ) : ℝ) +
          (1 - ((t : ℝ) - j + 1) / (t + 2)) * (j : ℝ)) (pullCount 0 h)
            ∂canonicalLaw ν thompsonSampling t =
          ∫ h, (((t : ℝ) + 1) / (t + 2) * (pullCount 0 h : ℝ) + ((t : ℝ) + 1) / (t + 2))
            ∂canonicalLaw ν thompsonSampling t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only
        push_cast
        field_simp
        ring
      rw [h1, h2, integral_add ((hint t _).const_mul _) (integrable_const _), integral_const_mul,
        ih, integral_const, probReal_univ, one_smul]
      push_cast
      field_simp
  -- the second moment of `2 N₀ - t`
  have hsq : ∀ t : ℕ, ∫ h, (2 * (pullCount 0 h : ℝ) - (t + 1)) ^ 2
      ∂canonicalLaw ν thompsonSampling (t + 1) =
        (t : ℝ) / (t + 2) * ∫ h, (2 * (pullCount 0 h : ℝ) - t) ^ 2
          ∂canonicalLaw ν thompsonSampling t + 1 := by
    intro t
    have h1 := step t (fun j => (2 * (j : ℝ) - (t + 1)) ^ 2)
    have h2 : ∫ h, (fun j : ℕ => ((t : ℝ) - j + 1) / (t + 2) *
        (2 * ((j + 1 : ℕ) : ℝ) - (t + 1)) ^ 2 +
        (1 - ((t : ℝ) - j + 1) / (t + 2)) * (2 * (j : ℝ) - (t + 1)) ^ 2) (pullCount 0 h)
          ∂canonicalLaw ν thompsonSampling t =
        ∫ h, ((t : ℝ) / (t + 2) * (2 * (pullCount 0 h : ℝ) - t) ^ 2 + 1)
          ∂canonicalLaw ν thompsonSampling t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      simp only
      push_cast
      field_simp
      ring
    rw [h1, h2, integral_add ((hint t (fun j => (2 * (j : ℝ) - t) ^ 2)).const_mul _)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsq' : ∀ t : ℕ, ∫ h, (2 * (pullCount 0 h : ℝ) - (t + 1)) ^ 2
      ∂canonicalLaw ν thompsonSampling (t + 1) = ((t : ℝ) + 3) / 3 := by
    intro t
    induction t with
    | zero =>
      rw [hsq]
      simp
    | succ t ih =>
      rw [hsq, show (((t + 1 : ℕ) : ℝ)) = (t : ℝ) + 1 by push_cast; ring, ih]
      field_simp
      ring
  refine ⟨hmean n, fun hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [show ((t + 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 3 by push_cast; ring, ← hsq' t]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have := pullCount_add h
  push_cast at this
  simp only
  rw [show (pullCount 1 h : ℝ) = (t : ℝ) + 1 - pullCount 0 h by linarith]
  ring

end Cslib.MachineLearning.Bandit.ThompsonEqualArms
