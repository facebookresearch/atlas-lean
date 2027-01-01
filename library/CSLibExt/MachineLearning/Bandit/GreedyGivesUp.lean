/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import MathlibExt.Probability.MarkovChain.HalfLineAbsorption
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# Greedy play of a coin arm of mean $1/2 < p \le 1$ against an arm paying $1/2$

Two arms: arm $0$ pays $1$ with probability $p$ and $0$ otherwise, arm $1$ pays $1/2$ in every
round, and $1/2 < p \le 1$, so arm $0$ is the better one. A greedy agent plays arm $0$, then arm
$1$, and then the arm whose rewards so far have the larger mean. How likely is it to stop playing
arm $0$ for good, and what does it lose per round? The rewards of each arm are read in order from a
stack of independent draws of its law; on these stacks a deterministic policy plays every round, and
it gives up arm $0$ for good when arm $0$ is not played after some round. Means of rewards are taken
over all rounds played so far, the mean of an arm not yet played being $0$, and $R_n$ is the regret
after $n$ rounds.

* `givesUp_and_regret_lower`: every deterministic policy that plays arm $1$ in round $2$ and, from
  round $3$ on, whenever the mean of arm $0$ is smaller than that of arm $1$, gives up arm $0$ for
  good with probability at least $(1 - p)/p$, and for every $\varepsilon > 0$ and all large $n$
  its regret satisfies $R_n / n \ge (p - 1/2)(1 - p)/p - \varepsilon$.
* `givesUp_and_regret_upper`: every deterministic policy that plays arm $0$ in round $1$ and, from
  round $3$ on, whenever the mean of arm $0$ is larger than that of arm $1$, gives up arm $0$ for
  good with probability at most $2(1 - p)$, and for every $\varepsilon > 0$ and all large $n$ its
  regret satisfies $R_n / n \le 2(p - 1/2)(1 - p) + \varepsilon$.
* `givesUp_and_regret_ties_to_coin`: the greedy policy that breaks ties for arm $0$ gives up arm
  $0$ for good with probability $(1 - p)/p$, and $R_n / n$ tends to $(p - 1/2)(1 - p)/p$ as
  $n \to \infty$.
* `givesUp_and_regret_ties_to_sure`: the greedy policy that breaks ties for arm $1$ gives up arm
  $0$ for good with probability $2(1 - p)$, and $R_n / n$ tends to $2(p - 1/2)(1 - p)$ as
  $n \to \infty$.
* `isGreatest_rates`: over $1/2 < p \le 1$, the largest values of these two limits are
  $3/2 - \sqrt 2 \approx 0.086$ and $1/8$.

**Reading.** At $p = 3/4$ the greedy agent gives up the better arm for good with probability $1/3$
when it breaks ties for arm $0$, and with probability $1/2$ when it breaks ties for arm $1$; its
regret per round tends to $1/12$ and to $1/8$. At $p = 1$ both probabilities and both limits are
$0$. For $p \le 1/2$ the sure arm is at least as good as arm $0$, and nothing is stated.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.GreedyGivesUp

open MeasureTheory ProbabilityTheory Filter Topology Finset Cslib.MachineLearning.Bandit
open unitInterval

variable {p : I} {ν : StochasticBandit 2} {π : Policy 2} {f : ∀ t, History 2 t → Fin 2}

/-! ### Part 1: the walk of the rewards of the coin arm

For independent rewards equal to $1$ with probability $1/2 < p \le 1$ and to $0$ otherwise, with
$S_k$ the sum of the first $k$ of them, the walk $2 S_k - k$ goes below $0$ with probability
$(1 - p)/p$, and it reaches $0$ or below at some time $k \ge 1$ with probability $2(1 - p)$. -/

-- the tail of a sequence
private def seqTail (y : ℕ → ℝ) : ℕ → ℝ := fun m => y (m + 1)

private lemma measurable_seqTail : Measurable seqTail :=
  Measurable.of_eval fun m => measurable_pi_apply (m + 1)

-- under an i.i.d. law, the head and the tail of a sequence are independent, the tail having the
-- law of the sequence: the split of an i.i.d. sequence of steps in `(Unit → Unit) × ℝ`
private lemma map_head_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun y => (y 0, seqTail y)) =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
  have hm : Measurable fun x : ℝ => ((id : Unit → Unit), x) := measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure (μ.map fun x : ℝ => ((id : Unit → Unit), x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  set ν := μ.map fun x : ℝ => ((id : Unit → Unit), x) with hν
  have h1 : ν.map Prod.snd = μ := by
    rw [hν, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have hF : Measurable fun (ω : ℕ → (Unit → Unit) × ℝ) (n : ℕ) => (ω n).2 := by fun_prop
  have h2 : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω n => (ω n).2) =
      Measure.infinitePi fun _ : ℕ => μ := by
    have := Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => Prod.snd)
      fun _ => measurable_snd
    simpa only [h1] using this
  have hS : Measurable (ctmcShift (ι := Unit) 1) := by unfold ctmcShift; fun_prop
  have h := congrArg (Measure.map (Prod.map Prod.snd fun ω n => (ω n).2))
    (ctmc_map_first_infinitePi ν)
  rw [← Measure.map_prod_map _ _ measurable_snd hF, h1, h2,
    Measure.map_map (measurable_snd.prodMap hF) ((measurable_pi_apply 0).prodMk hS)] at h
  rw [← h, ← h2, Measure.map_map ((measurable_pi_apply 0).prodMk measurable_seqTail) hF]
  congr 1
  funext ω
  refine Prod.ext rfl (funext fun m => ?_)
  simp [seqTail, ctmcShift, add_comm]

-- the walk `2 S_k - k` of a sequence, with `S_k` the sum of its first `k` terms
private def walk (y : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, (2 * y m - 1)

private lemma measurable_walk (k : ℕ) : Measurable fun y : ℕ → ℝ => walk y k :=
  Finset.measurable_sum _ fun m _ => ((measurable_pi_apply m).const_mul 2).sub_const 1

private lemma walk_succ (y : ℕ → ℝ) (k : ℕ) :
    walk y (k + 1) = (2 * y 0 - 1) + walk (seqTail y) k := by
  rw [walk, sum_range_succ', add_comm]
  rfl

-- the mean of the first `k ≥ 1` terms is below `1 / 2` exactly when the walk is below `0`
private lemma mean_lt_half_iff (y : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ m ∈ range k, y m) / k < 1 / 2 ↔ walk y k < 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : walk y k = 2 * ∑ m ∈ range k, y m - k := by
    simp [walk, sum_sub_distrib, mul_sum]
  rw [this, div_lt_iff₀ hk']
  constructor <;> intro h <;> linarith

private lemma mean_le_half_iff (y : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ m ∈ range k, y m) / k ≤ 1 / 2 ↔ walk y k ≤ 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : walk y k = 2 * ∑ m ∈ range k, y m - k := by
    simp [walk, sum_sub_distrib, mul_sum]
  rw [this, div_le_iff₀ hk']
  constructor <;> intro h <;> linarith

-- the walk from the level `j` reaches `0` within `t` steps
private def hitSet (j : ℝ) (t : ℕ) : Set (ℕ → ℝ) := {y | ∃ k ≤ t, j + walk y k ≤ 0}

-- the law of an i.i.d. sequence of coins with values `1` and `0`
private noncomputable def coins (p : I) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure (1 : ℝ) 0 p

private instance (p : I) : IsProbabilityMeasure (coins p) := by
  unfold coins
  infer_instance

-- a set of pairs of a coin and a sequence, under the law of a coin and an independent sequence
private lemma measureReal_prod_coin {s : Set (ℝ × (ℕ → ℝ))} (hs : MeasurableSet s) :
    ((bernoulliMeasure (1 : ℝ) 0 p).prod (coins p)).real s =
      p * (coins p).real (Prod.mk 1 ⁻¹' s) + (1 - p) * (coins p).real (Prod.mk 0 ⁻¹' s) := by
  rw [measureReal_def, Measure.prod_apply hs, bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    measureReal_def, measureReal_def]
  simp only [ENNReal.coe_toReal, coe_toNNReal, coe_symm_eq]

-- one step of the walk splits the law over the first coin
private lemma measureReal_preimage_head_tail {s : Set (ℝ × (ℕ → ℝ))} (hs : MeasurableSet s) :
    (coins p).real ((fun y => (y 0, seqTail y)) ⁻¹' s) =
      p * (coins p).real (Prod.mk 1 ⁻¹' s) + (1 - p) * (coins p).real (Prod.mk 0 ⁻¹' s) := by
  rw [← map_measureReal_apply ((measurable_pi_apply 0).prodMk measurable_seqTail) hs]
  unfold coins
  rw [map_head_tail]
  exact measureReal_prod_coin hs

-- the probability that the walk from the level `j` reaches `0` within `t` steps is the
-- finite-horizon hitting probability of the half-line walk
private lemma measureReal_hitSet (t : ℕ) :
    ∀ j : ℕ, (coins p).real (hitSet j t) =
      MathlibExt.Probability.BirthDeathChain.hitZeroWithin (fun _ => (p : ℝ)) t j := by
  induction t with
  | zero =>
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : hitSet ((0 : ℕ) : ℝ) 0 = Set.univ := by
        ext y
        simp [hitSet, walk]
      rw [this, probReal_univ]
      rfl
    · have : hitSet (j : ℝ) 0 = ∅ := by
        ext y
        simp only [hitSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and, nonpos_iff_eq_zero, walk]
        intro k hk
        subst hk
        simp only [range_zero, sum_empty, add_zero, not_le]
        exact_mod_cast hj
      rw [this, measureReal_empty]
      simp [MathlibExt.Probability.BirthDeathChain.hitZeroWithin, hj.ne']
  | succ t ih =>
    intro j
    rcases j with _ | i
    · have : hitSet ((0 : ℕ) : ℝ) (t + 1) = Set.univ := by
        ext y
        simp only [hitSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨0, Nat.zero_le _, by simp [walk]⟩
      rw [this, probReal_univ]
      rfl
    · have hpre : hitSet ((i + 1 : ℕ) : ℝ) (t + 1) = (fun y => (y 0, seqTail y)) ⁻¹'
          {z | ∃ k ≤ t, ((i : ℝ) + 2 * z.1) + walk z.2 k ≤ 0} := by
        ext y
        simp only [hitSet, Set.mem_ofPred_eq, Set.mem_preimage]
        constructor
        · rintro ⟨k, hk, h⟩
          rcases k with _ | k
          · simp [walk] at h
            linarith
          · refine ⟨k, by omega, ?_⟩
            rw [walk_succ] at h
            push_cast at h
            linarith
        · rintro ⟨k, hk, h⟩
          refine ⟨k + 1, by omega, ?_⟩
          rw [walk_succ]
          push_cast
          linarith
      have hmeas : MeasurableSet {z : ℝ × (ℕ → ℝ) | ∃ k ≤ t, ((i : ℝ) + 2 * z.1) + walk z.2 k ≤ 0}
          := measurableSet_setOfPred.2 <| Measurable.exists fun k => measurable_const.and <|
            measurableSet_setOfPred.1 <| measurableSet_le ((measurable_const.add
              (measurable_fst.const_mul 2)).add ((measurable_walk k).comp measurable_snd))
              measurable_const
      rw [hpre, measureReal_preimage_head_tail hmeas]
      have h1 : Prod.mk (1 : ℝ) ⁻¹' {z : ℝ × (ℕ → ℝ) | ∃ k ≤ t, ((i : ℝ) + 2 * z.1) +
          walk z.2 k ≤ 0} = hitSet ((i + 2 : ℕ) : ℝ) t := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hitSet]
        push_cast
        ring_nf
      have h0 : Prod.mk (0 : ℝ) ⁻¹' {z : ℝ × (ℕ → ℝ) | ∃ k ≤ t, ((i : ℝ) + 2 * z.1) +
          walk z.2 k ≤ 0} = hitSet (i : ℝ) t := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hitSet, mul_zero, add_zero]
      rw [h1, h0, ih, ih]
      rfl

-- the walk from the level `j` ever reaches `0`
private def hitAll (j : ℝ) : Set (ℕ → ℝ) := {y | ∃ k, j + walk y k ≤ 0}

-- for `p > 1 / 2`, the walk from the level `j` reaches `0` with probability `((1 - p) / p) ^ j`
private lemma measureReal_hitAll (hp : 1 / 2 < (p : ℝ)) (j : ℕ) :
    (coins p).real (hitAll j) = ((1 - p) / p) ^ j := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hU : hitAll j = ⋃ t, hitSet j t := by
    ext y
    simp only [hitAll, hitSet, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  have hmono : Monotone fun t => hitSet (j : ℝ) t :=
    fun t t' h y ⟨k, hk, hy⟩ => ⟨k, hk.trans h, hy⟩
  have h1 : Tendsto (fun t => (coins p).real (hitSet j t)) atTop
      (𝓝 ((coins p).real (hitAll j))) := by
    rw [hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := coins p) hmono)
  simp_rw [measureReal_hitSet] at h1
  have hr0 : 0 ≤ (1 - (p : ℝ)) / p := div_nonneg (by linarith) hp0.le
  have hr1 : (1 - (p : ℝ)) / p < 1 := by rw [div_lt_one hp0]; linarith
  have h2 := (MathlibExt.Probability.BirthDeathChain.tendsto_hitZeroWithin_of_harmonic
    (p := fun _ => (p : ℝ)) (f := fun k => ((1 - (p : ℝ)) / p) ^ k) (fun _ => ⟨hp0, hp1⟩)
    (fun k => pow_nonneg hr0 k) (pow_zero _) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    (fun k => by
      have hr : (1 - (p : ℝ)) / p = p * ((1 - (p : ℝ)) / p) ^ 2 + (1 - p) := by
        field_simp
        ring
      rw [pow_succ, pow_add]
      linear_combination ((1 - (p : ℝ)) / p) ^ k * hr) j).1
  exact tendsto_nhds_unique h1 h2

-- almost every sequence of coins takes the values `0` and `1` only
private lemma ae_coins_mem : ∀ᵐ y ∂(coins p), ∀ m, y m = 0 ∨ y m = 1 := by
  rw [ae_all_iff]
  intro m
  have hm : (coins p).map (fun y => y m) = bernoulliMeasure (1 : ℝ) 0 p :=
    Measure.infinitePi_map_eval _ m
  have hB : ∀ᵐ b ∂(bernoulliMeasure (1 : ℝ) 0 p), b = 0 ∨ b = 1 := by
    rw [ae_iff]
    have : {b : ℝ | ¬(b = 0 ∨ b = 1)} = ({0, 1} : Set ℝ)ᶜ := by
      ext b
      simp
    rw [this]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_insert.2
      (measurableSet_singleton 1)).compl (by simp) (by simp)
  rw [← hm] at hB
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable hB

-- on such a sequence the walk takes integer values
private lemma walk_int {y : ℕ → ℝ} (hy : ∀ m, y m = 0 ∨ y m = 1) (k : ℕ) :
    ∃ z : ℤ, walk y k = z := by
  induction k with
  | zero => exact ⟨0, by simp [walk]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    rcases hy k with h | h
    · exact ⟨z - 1, by rw [walk, sum_range_succ, ← walk, hz, h]; push_cast; ring⟩
    · exact ⟨z + 1, by rw [walk, sum_range_succ, ← walk, hz, h]; push_cast; ring⟩

-- the walk is in `r` at some time `1 ≤ k ≤ K`, or at some time `k ≥ 1`
private def downSet (r : Set ℝ) (K : ℕ) : Set (ℕ → ℝ) := {y | ∃ k, 1 ≤ k ∧ k ≤ K ∧ walk y k ∈ r}

private def downAll (r : Set ℝ) : Set (ℕ → ℝ) := {y | ∃ k, 1 ≤ k ∧ walk y k ∈ r}

private lemma measurableSet_downSet {r : Set ℝ} (hr : MeasurableSet r) (K : ℕ) :
    MeasurableSet (downSet r K) :=
  measurableSet_setOfPred.2 <| Measurable.exists fun k => measurable_const.and <|
    measurable_const.and <| measurableSet_setOfPred.1 (measurable_walk k hr)

private lemma downAll_eq (r : Set ℝ) : downAll r = ⋃ K, downSet r K := by
  ext y
  simp only [downAll, downSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, k, h1, le_rfl, h2⟩, fun ⟨_, k, h1, _, h2⟩ => ⟨k, h1, h2⟩⟩

private lemma measurableSet_downAll {r : Set ℝ} (hr : MeasurableSet r) :
    MeasurableSet (downAll r) :=
  downAll_eq r ▸ MeasurableSet.iUnion (measurableSet_downSet hr)

private lemma tendsto_downSet {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] (r : Set ℝ) :
    Tendsto (fun K => μ.real (downSet r K)) atTop (𝓝 (μ.real (downAll r))) := by
  rw [downAll_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop
    (fun K K' h y ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2.trans h, h3⟩))

-- for `p > 1 / 2`, the walk goes strictly below `0` with probability `(1 - p) / p`
private lemma measureReal_ltAll (hp : 1 / 2 < (p : ℝ)) :
    (coins p).real (downAll (Set.Iio 0)) = (1 - p) / p := by
  have h := measureReal_hitAll hp 1
  rw [pow_one] at h
  rw [← h]
  refine measureReal_congr ?_
  filter_upwards [ae_coins_mem] with y hy
  simp only [downAll, hitAll, Set.mem_ofPred_eq, Set.mem_Iio, Nat.cast_one]
  constructor
  · rintro ⟨k, -, hk⟩
    obtain ⟨z, hz⟩ := walk_int hy k
    refine ⟨k, ?_⟩
    rw [hz] at hk ⊢
    have hz0 : z < 0 := by exact_mod_cast hk
    have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp [walk] at hk
      norm_num at hk
    · exact ⟨k + 1, by omega, by linarith⟩

-- for `p > 1 / 2`, the walk reaches `0` or below at some time `k ≥ 1` with probability
-- `2 (1 - p)`
private lemma measureReal_leAll (hp : 1 / 2 < (p : ℝ)) :
    (coins p).real (downAll (Set.Iic 0)) = 2 * (1 - p) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hpre : downAll (Set.Iic 0) = (fun y => (y 0, seqTail y)) ⁻¹'
      {z : ℝ × (ℕ → ℝ) | ∃ k, (2 * z.1 - 1) + walk z.2 k ≤ 0} := by
    ext y
    simp only [downAll, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ⟨k, by rwa [walk_succ] at h⟩
    · rintro ⟨k, h⟩
      exact ⟨k + 1, by omega, by rwa [walk_succ]⟩
  have hmeas : MeasurableSet {z : ℝ × (ℕ → ℝ) | ∃ k, (2 * z.1 - 1) + walk z.2 k ≤ 0} :=
    measurableSet_setOfPred.2 <| Measurable.exists fun k => measurableSet_setOfPred.1 <|
      measurableSet_le (((measurable_fst.const_mul 2).sub_const 1).add
        ((measurable_walk k).comp measurable_snd)) measurable_const
  rw [hpre, measureReal_preimage_head_tail hmeas]
  have h1 : Prod.mk (1 : ℝ) ⁻¹' {z : ℝ × (ℕ → ℝ) | ∃ k, (2 * z.1 - 1) + walk z.2 k ≤ 0} =
      hitAll ((1 : ℕ) : ℝ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hitAll, Nat.cast_one]
    norm_num
  have h0 : Prod.mk (0 : ℝ) ⁻¹' {z : ℝ × (ℕ → ℝ) | ∃ k, (2 * z.1 - 1) + walk z.2 k ≤ 0} =
      Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨0, by simp [walk]⟩
  rw [h1, h0, measureReal_hitAll hp, probReal_univ, pow_one]
  field_simp
  ring

/-! ### Part 2: the run of the policy on the stacks

Bounds on the number of pulls of each arm along the run, from the values of the walk. -/

-- the stack of the coin arm
private def armZero (x : ℕ → Fin 2 → ℝ) : ℕ → ℝ := fun m => x m 0

private lemma measurable_armZero : Measurable armZero :=
  Measurable.of_eval fun m => (measurable_pi_apply 0).comp (measurable_pi_apply m)

-- the stack of the coin arm is a sequence of independent coins
private lemma map_armZero (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map armZero = coins p := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ ↦ Measure.pi ν.law)
    (f := fun _ (v : Fin 2 → ℝ) => v 0) (fun _ => measurable_pi_apply 0)
  refine h.trans ?_
  unfold coins
  congr 1
  funext m
  rw [(measurePreserving_eval ν.law 0).map_eq, hν0]

-- the stack of the sure arm is constant almost surely
private lemma ae_arm_one (hν1 : ν.law 1 = Measure.dirac (1 / 2)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law), ∀ m, x m 1 = 1 / 2 := by
  rw [ae_all_iff]
  intro m
  have hm : Measurable fun x : ℕ → Fin 2 → ℝ ↦ x m 1 :=
    (measurable_pi_apply 1).comp (measurable_pi_apply m)
  have hq : ∀ᵐ y ∂((Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map fun x ↦ x m 1),
      y = 1 / 2 := by
    rw [map_stack_apply ν m 1, hν1]
    exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  exact ae_of_ae_map hm.aemeasurable hq

private lemma pullCount_detRun_succ (a : Fin 2) (x : ℕ → Fin 2 → ℝ) (n : ℕ) :
    pullCount a (detRun f x (n + 1)) =
      pullCount a (detRun f x n) + if f n (detRun f x n) = a then 1 else 0 := by
  rw [detRun_succ, pullCount_snoc]

private lemma pullCount_detRun_zero (a : Fin 2) (x : ℕ → Fin 2 → ℝ) :
    pullCount a (detRun f x 0) = 0 := by
  simp [pullCount]

private lemma pullCount_detRun_mono (a : Fin 2) (x : ℕ → Fin 2 → ℝ) :
    Monotone fun n => pullCount a (detRun f x n) :=
  monotone_nat_of_le_succ fun n => by rw [pullCount_detRun_succ]; omega

private lemma one_le_pullCount_zero (hf0 : ∀ h, f 0 h = 0) (x : ℕ → Fin 2 → ℝ) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ pullCount 0 (detRun f x n) := by
  have h1 : pullCount 0 (detRun f x 1) = 1 := by
    rw [pullCount_detRun_succ, pullCount_detRun_zero, hf0]
    simp
  calc 1 = pullCount 0 (detRun f x 1) := h1.symm
    _ ≤ _ := pullCount_detRun_mono 0 x hn

private lemma one_le_pullCount_one (hf1 : ∀ h, f 1 h = 1) (x : ℕ → Fin 2 → ℝ) {n : ℕ}
    (hn : 2 ≤ n) : 1 ≤ pullCount 1 (detRun f x n) := by
  have h2 : 1 ≤ pullCount 1 (detRun f x 2) := by
    rw [pullCount_detRun_succ, hf1]
    simp
  exact h2.trans (pullCount_detRun_mono 1 x hn)

-- the mean of the sure arm read off the run is `1 / 2`, or `0` before it is played
private lemma histMean_one (x : ℕ → Fin 2 → ℝ) (hx : ∀ m, x m 1 = 1 / 2) (n : ℕ) :
    histMean (detRun f x n) (pullCount 1 (detRun f x n)) 1 =
      if pullCount 1 (detRun f x n) = 0 then 0 else 1 / 2 := by
  rw [histMean_detRun f x le_rfl]
  simp only [hx, sum_const, card_range, nsmul_eq_mul]
  split_ifs with h
  · simp [h]
  · have : (pullCount 1 (detRun f x n) : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

-- a policy that plays the sure arm whenever the means are related by `R`, and a stack on which
-- the mean of the first `k ≥ 1` rewards of the coin arm is related by `R` to `1 / 2`: the coin
-- arm is played at most `k` times
private lemma pullCount_zero_le {R : ℝ → ℝ → Prop} (hf1 : ∀ h, f 1 h = 1)
    (hplay : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) → f t h = 1)
    {x : ℕ → Fin 2 → ℝ} (hx : ∀ m, x m 1 = 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    (hR : R ((∑ m ∈ range k, x m 0) / k) (1 / 2)) :
    ∀ n, pullCount 0 (detRun f x n) ≤ k := by
  intro n
  induction n with
  | zero => rw [pullCount_detRun_zero]; exact Nat.zero_le k
  | succ n ih =>
    rw [pullCount_detRun_succ]
    rcases lt_or_eq_of_le ih with h | h
    · split_ifs <;> omega
    · have hplay1 : f n (detRun f x n) = 1 := by
        rcases Nat.lt_or_ge n 2 with hn | hn
        · interval_cases n
          · rw [pullCount_detRun_zero] at h
            omega
          · exact hf1 _
        · refine hplay n hn _ ?_
          have hne := Nat.one_le_iff_ne_zero.1 (one_le_pullCount_one hf1 x hn)
          rw [histMean_detRun f x le_rfl, histMean_one x hx, h]
          simpa only [hne, ↓reduceIte] using hR
      rw [hplay1, h]
      simp

-- a policy that plays the coin arm whenever the means are related by `R`, and a stack on which
-- every mean of the first rewards of the coin arm is related by `R` to every number at most
-- `1 / 2`: the coin arm is played in every round after the second
private lemma play_zero {R : ℝ → ℝ → Prop} (hf0 : ∀ h, f 0 h = 0)
    (hplay : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) → f t h = 0)
    {x : ℕ → Fin 2 → ℝ} (hx : ∀ m, x m 1 = 1 / 2)
    (hR : ∀ k, 1 ≤ k → ∀ b ≤ 1 / 2, R ((∑ m ∈ range k, x m 0) / k) b) :
    ∀ t, 2 ≤ t → f t (detRun f x t) = 0 := by
  intro t ht
  refine hplay t ht _ ?_
  rw [histMean_detRun f x le_rfl, histMean_one x hx]
  refine hR _ (one_le_pullCount_zero hf0 x (by omega)) _ ?_
  split_ifs <;> norm_num

private lemma pullCount_one_le (hf0 : ∀ h, f 0 h = 0) {x : ℕ → Fin 2 → ℝ}
    (h0 : ∀ t, 2 ≤ t → f t (detRun f x t) = 0) : ∀ n, pullCount 1 (detRun f x n) ≤ 1 := by
  have h1 : pullCount 1 (detRun f x 1) = 0 := by
    rw [pullCount_detRun_succ, pullCount_detRun_zero, hf0]
    simp
  intro n
  induction n with
  | zero => rw [pullCount_detRun_zero]; omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [h1]; omega
      · rw [pullCount_detRun_succ, h1]
        split_ifs <;> omega
    · rw [pullCount_detRun_succ, h0 n hn]
      simpa using ih

-- a coin arm played a bounded number of times is given up for good
private lemma givesUp_of_bdd {x : ℕ → Fin 2 → ℝ} {k : ℕ}
    (hb : ∀ n, pullCount 0 (detRun f x n) ≤ k) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1 := by
  set a : ℕ → ℕ := fun n => pullCount 0 (detRun f x n) with ha
  have hmono : Monotone a := pullCount_detRun_mono 0 x
  have hb' : ∀ n, a n ≤ k := hb
  have key : ∀ d N, k - a N ≤ d → ∃ M, ∀ n, M ≤ n → a n = a M := by
    intro d
    induction d with
    | zero =>
      intro N hN
      exact ⟨N, fun n hn => le_antisymm (by have := hb' n; have := hb' N; omega) (hmono hn)⟩
    | succ d ih =>
      intro N hN
      by_cases h : ∀ n, N ≤ n → a n = a N
      · exact ⟨N, h⟩
      · push Not at h
        obtain ⟨n, hn, hne⟩ := h
        have : a N < a n := lt_of_le_of_ne (hmono hn) (Ne.symm hne)
        exact ih n (by have := hb' n; omega)
  obtain ⟨M, hM⟩ := key (k - a 0) 0 le_rfl
  refine ⟨M, fun t ht => ?_⟩
  have h1 := hM (t + 1) (by omega)
  have h2 := hM t ht
  have hsucc := pullCount_detRun_succ (f := f) 0 x t
  change a (t + 1) = a t + _ at hsucc
  have : f t (detRun f x t) ≠ 0 := by
    intro h0
    simp only [h0, ↓reduceIte] at hsucc
    omega
  omega

private lemma not_givesUp {x : ℕ → Fin 2 → ℝ} (h0 : ∀ t, 2 ≤ t → f t (detRun f x t) = 0) :
    ¬ ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1 := by
  rintro ⟨t₀, ht₀⟩
  have h1 := ht₀ (max t₀ 2) (le_max_left _ _)
  rw [h0 _ (le_max_right _ _)] at h1
  exact absurd h1 (by decide)

/-! ### Part 3: regret, limits and the statements

The regret is the gap times the expected number of pulls of the sure arm; the bounds of part 2 and
the probabilities of part 1 give the limits. -/

-- the regret is the gap times the expected number of pulls of the sure arm
private lemma regret_eq (hν0 : ν.law 0 = bernoulliMeasure 1 0 p)
    (hν1 : ν.law 1 = Measure.dirac (1 / 2)) (hp : 1 / 2 < (p : ℝ)) (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) (n : ℕ) :
    regret ν π n = ((p : ℝ) - 1 / 2) * ∫ x, (pullCount 1 (detRun f x n) : ℝ)
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  have hmean0 : ν.mean 0 = p := by
    simp [StochasticBandit.mean, hν0, integral_bernoulliMeasure]
  have hmean1 : ν.mean 1 = 1 / 2 := by simp [StochasticBandit.mean, hν1]
  have hfin : ν.HasFiniteMeans := by
    intro i
    fin_cases i
    · change Integrable (fun y : ℝ ↦ y) (ν.law 0)
      rw [hν0]
      exact integrable_bernoulliMeasure 1 0 p _
    · change Integrable (fun y : ℝ ↦ y) (ν.law 1)
      rw [hν1]
      exact integrable_dirac (by simp)
  have hmax : ν.maxMean = ν.mean 0 := by
    obtain ⟨i, hi⟩ := ν.exists_mean_eq_maxMean
    fin_cases i
    · exact hi.symm
    · have h0 := ν.mean_le_maxMean 0
      change ν.mean 1 = ν.maxMean at hi
      linarith
  have hg : Measurable fun h : History 2 n ↦ (pullCount 1 h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount 1)
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin n, Fin.sum_univ_two, hmax, hmean0,
    hmean1, sub_self, zero_mul, zero_add, integral_canonicalLaw_eq_integral_detRun ν π hf hπ n hg]

private lemma integrable_pullCount_one (hf : ∀ t, Measurable (f t)) (n : ℕ) :
    Integrable (fun x ↦ (pullCount 1 (detRun f x n) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
  (integrable_const (n : ℝ)).mono'
    (((measurable_of_countable Nat.cast).comp (measurable_pullCount 1)).comp
      (measurable_detRun hf n)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa using pullCount_le 1 (detRun f x n))

-- if the coin arm is played at most `K` times on `E`, the sure arm is played at least `n - K`
-- times there
private lemma integral_lower (hf : ∀ t, Measurable (f t)) {E : Set (ℕ → Fin 2 → ℝ)}
    (hE : MeasurableSet E) {K : ℕ} (n : ℕ)
    (hb : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law),
      x ∈ E → pullCount 0 (detRun f x n) ≤ K) :
    ((n : ℝ) - K) * (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real E ≤
      ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  rw [← integral_indicator_one hE, ← integral_const_mul]
  refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator hE).const_mul _)
    (integrable_pullCount_one hf n) ?_
  filter_upwards [hb] with x hx
  have hsum : pullCount 0 (detRun f x n) + pullCount 1 (detRun f x n) = n := by
    have := sum_pullCount (detRun f x n)
    rwa [Fin.sum_univ_two] at this
  by_cases hxE : x ∈ E
  · rw [Set.indicator_of_mem hxE, Pi.one_apply, mul_one]
    have h1 : (pullCount 1 (detRun f x n) : ℝ) = n - pullCount 0 (detRun f x n) := by
      have := congrArg (Nat.cast (R := ℝ)) hsum
      push_cast at this
      linarith
    have h2 : (pullCount 0 (detRun f x n) : ℝ) ≤ K := by exact_mod_cast hx hxE
    rw [h1]
    linarith
  · rw [Set.indicator_of_notMem hxE, mul_zero]
    exact Nat.cast_nonneg _

-- if the sure arm is played at most once on `F`, it is played at most `1 + n 1_{Fᶜ}` times
private lemma integral_upper (hf : ∀ t, Measurable (f t)) {F : Set (ℕ → Fin 2 → ℝ)}
    (hF : MeasurableSet F) (n : ℕ)
    (hb : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law),
      x ∈ F → pullCount 1 (detRun f x n) ≤ 1) :
    ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) ≤
      1 + n * (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real Fᶜ := by
  have hint : Integrable (fun x ↦ (n : ℝ) * Fᶜ.indicator 1 x)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
    ((integrable_const (1 : ℝ)).indicator hF.compl).const_mul _
  have heq : ∫ x, (1 + (n : ℝ) * Fᶜ.indicator 1 x)
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) =
      1 + n * (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real Fᶜ := by
    rw [integral_add (integrable_const _) hint, integral_const, integral_const_mul,
      integral_indicator_one hF.compl]
    simp
  rw [← heq]
  refine integral_mono_ae (integrable_pullCount_one hf n) ((integrable_const _).add hint) ?_
  filter_upwards [hb] with x hx
  by_cases hxF : x ∈ F
  · rw [Set.indicator_of_notMem (by simpa using hxF), mul_zero, add_zero]
    exact_mod_cast hx hxF
  · rw [Set.indicator_of_mem (by simpa using hxF), Pi.one_apply, mul_one]
    have : (pullCount 1 (detRun f x n) : ℝ) ≤ n := by exact_mod_cast pullCount_le 1 _
    linarith

private lemma eventually_lower {c P : ℝ} {J Q : ℕ → ℝ} (hc : 0 < c)
    (hQ : Tendsto Q atTop (𝓝 P)) (hQ1 : ∀ K, Q K ≤ 1)
    (hI : ∀ K n : ℕ, ((n : ℝ) - K) * Q K ≤ J n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * P - ε ≤ c * J n / n := by
  set δ := ε / (2 * c) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := (hQ.eventually (lt_mem_nhds (show P - δ < P by linarith))).exists
  obtain ⟨N, hN⟩ := exists_nat_gt (K / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKn : (K : ℝ) / n < δ := by
    rw [div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hδ).1 hN
    nlinarith
  have h1 : Q K - K / n ≤ J n / n := by
    rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
    nlinarith [hI K n, mul_le_mul_of_nonneg_left (hQ1 K) hK0]
  have h2 : c * (P - 2 * δ) ≤ c * (J n / n) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h3 : c * (2 * δ) = ε := by
    rw [hδdef]
    field_simp
  rw [mul_div_assoc]
  linarith

private lemma eventually_upper {c P : ℝ} {J : ℕ → ℝ} (hc : 0 ≤ c)
    (hI : ∀ n : ℕ, J n ≤ 1 + n * P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * J n / n ≤ c * P + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : c * J n ≤ c * (1 + n * P) := mul_le_mul_of_nonneg_left (hI n) hc
  have h2 : c < ε * n := by
    have := (div_lt_iff₀ hε).1 hN
    nlinarith
  rw [div_le_iff₀ hn0]
  nlinarith

private lemma tendsto_of_eventually {a : ℕ → ℝ} {L : ℝ}
    (hlo : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ a n) (hhi : ∀ ε > 0, ∀ᶠ n in atTop, a n ≤ L + ε) :
    Tendsto a atTop (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hlo ((L - b) / 2) (by linarith)] with n hn
    linarith
  · filter_upwards [hhi ((b - L) / 2) (by linarith)] with n hn
    linarith

private lemma fin_two_eq_zero {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

-- a policy that plays the sure arm whenever the means are related by `R`: lower bounds through
-- events `T K` on which a mean of at most `K` rewards of the coin arm is related by `R` to `1 / 2`
private lemma lower_core {R : ℝ → ℝ → Prop} (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf1 : ∀ h, f 1 h = 1)
    (hplay : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) → f t h = 1)
    {T : ℕ → Set (ℕ → ℝ)} (hT : ∀ K, MeasurableSet (T K)) {P : ℝ}
    (hP : Tendsto (fun K => (coins p).real (T K)) atTop (𝓝 P))
    (hmem : ∀ K y, y ∈ T K → ∃ k, 1 ≤ k ∧ k ≤ K ∧ R ((∑ m ∈ range k, y m) / k) (1 / 2)) :
    P ≤ (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ((p : ℝ) - 1 / 2) * P - ε ≤ regret ν π n / n := by
  set S := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  have hS : ∀ K, S.real (armZero ⁻¹' T K) = (coins p).real (T K) := fun K => by
    rw [← map_measureReal_apply measurable_armZero (hT K), map_armZero hν0]
  have hpath : ∀ K, ∀ᵐ x ∂S, x ∈ armZero ⁻¹' T K → ∀ n, pullCount 0 (detRun f x n) ≤ K := by
    intro K
    filter_upwards [ae_arm_one hν1] with x hx hxT n
    obtain ⟨k, hk1, hkK, hR⟩ := hmem K _ hxT
    exact (pullCount_zero_le hf1 hplay hx hk1 hR n).trans hkK
  refine ⟨?_, fun ε hε => ?_⟩
  · refine le_of_tendsto hP (Eventually.of_forall fun K => ?_)
    rw [← hS K]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hpath K] with x hx hxT
    exact givesUp_of_bdd (hx hxT)
  · have hc : (0 : ℝ) < p - 1 / 2 := by linarith
    filter_upwards [eventually_lower hc (Q := fun K => S.real (armZero ⁻¹' T K))
      (by simpa only [hS] using hP) (fun K => measureReal_le_one)
      (fun K n => integral_lower hf (measurable_armZero (hT K)) n
        (by filter_upwards [hpath K] with x hx hxT using hx hxT n)) hε] with n hn
    rwa [regret_eq hν0 hν1 hp hf hπ n]

-- a policy that plays the coin arm whenever the means are related by `R`: upper bounds through
-- an event `B` off which every mean of the coin arm is related by `R` to every `b ≤ 1 / 2`
private lemma upper_core {R : ℝ → ℝ → Prop} (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf0 : ∀ h, f 0 h = 0)
    (hplay : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) → f t h = 0)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) {P : ℝ} (hP : (coins p).real B = P)
    (hmem : ∀ y, y ∉ B → ∀ k, 1 ≤ k → ∀ b ≤ 1 / 2, R ((∑ m ∈ range k, y m) / k) b) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} ≤ P ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, regret ν π n / n ≤ ((p : ℝ) - 1 / 2) * P + ε := by
  set S := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  have hS : S.real (armZero ⁻¹' B) = P := by
    rw [← map_measureReal_apply measurable_armZero hB, map_armZero hν0, hP]
  have hpath : ∀ᵐ x ∂S, x ∉ armZero ⁻¹' B → ∀ t, 2 ≤ t → f t (detRun f x t) = 0 := by
    filter_upwards [ae_arm_one hν1] with x hx hxB
    exact play_zero hf0 hplay hx (hmem _ hxB)
  refine ⟨?_, fun ε hε => ?_⟩
  · rw [← hS]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hpath] with x hx hxG
    by_contra hxB
    exact not_givesUp (hx hxB) hxG
  · have hc : (0 : ℝ) ≤ p - 1 / 2 := by linarith
    have hI : ∀ n : ℕ, ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂S ≤ 1 + n * P := by
      intro n
      have h := integral_upper hf (measurable_armZero hB).compl n
        (by filter_upwards [hpath] with x hx hxB using pullCount_one_le hf0 (hx hxB) n)
      rwa [compl_compl, hS] at h
    filter_upwards [eventually_upper hc hI hε] with n hn
    rwa [regret_eq hν0 hν1 hp hf hπ n]

/-- **For a coin arm paying $1$ with probability $1/2 < p \le 1$ against an arm paying $1/2$, every
deterministic policy that plays the second arm in round $2$ and, from round $3$ on, whenever the
mean of the coin arm is smaller gives up the coin arm for good with probability at least
$(1 - p)/p$, and its regret per round is at least $(p - 1/2)(1 - p)/p - \varepsilon$ for all large
$n$, for every $\varepsilon > 0$.** Take a two-armed bandit whose arm $0$ pays $1$ with probability
$p$ and $0$ otherwise and whose arm $1$ pays $1/2$ in every round, with $1/2 < p \le 1$. Let $f$ be
a deterministic policy, $f_t(h)$ being the arm that it plays after a history $h$ of $t$ rounds,
measurable in $h$, that plays arm $1$ in round $2$ and, from round $3$ on, plays arm $1$ whenever
the mean of the rewards of arm $0$ is smaller than that of arm $1$. Means are taken over the rewards
of all rounds so far, the mean of an arm not yet played being $0$. Then:

1. in the reward-stack model, the probability that arm $0$ is not played after some round is at
   least $(1 - p)/p$;
2. for every $\varepsilon > 0$ and every large enough $n$,
   $R_n / n \ge (p - 1/2)(1 - p)/p - \varepsilon$.

In the reward-stack model the rewards of each arm are read in order from a sequence of independent
draws of its law, and the policy plays every round on these sequences.
$R_n = np - \mathbb E[Y_1 + \dots + Y_n]$ is the regret after $n$ rounds, with $Y_t$ the reward of
round $t$. The class contains every policy that plays arm $0$ in round $1$, arm $1$ in round $2$ and
then the arm with the larger mean, whatever its rule for ties. A policy of the class that plays arm
$1$ in round $1$ never plays arm $0$, since the mean $0$ of an arm not yet played is below $1/2$;
its regret is then $(p - 1/2)n$, and both items hold for it.

Source: derived here. The number $(1 - p)/p$ is, in substance, the probability that a walk with
steps $+1$ of probability $p$ and $-1$ otherwise ever goes below its start, from the ruin problem in
W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
(1968), Chapter XIV. -/
theorem givesUp_and_regret_lower (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf1 : ∀ h, f 1 h = 1)
    (hplay1 : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      histMean h (pullCount 0 h) 0 < histMean h (pullCount 1 h) 1 → f t h = 1) :
    (1 - p) / p ≤ (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ((p : ℝ) - 1 / 2) * ((1 - p) / p) - ε ≤ regret ν π n / n :=
  lower_core (R := (· < ·)) hp hν0 hν1 hf hπ hf1 hplay1 (measurableSet_downSet measurableSet_Iio)
    (by rw [← measureReal_ltAll hp]; exact tendsto_downSet _)
    (fun _ y ⟨k, hk1, hkK, hw⟩ => ⟨k, hk1, hkK, (mean_lt_half_iff y hk1).2 hw⟩)

/-- **For a coin arm paying $1$ with probability $1/2 < p \le 1$ against an arm paying $1/2$, every
deterministic policy that plays the coin arm in round $1$ and, from round $3$ on, whenever its mean
is larger gives it up for good with probability at most $2(1 - p)$, and its regret per round is at
most $2(p - 1/2)(1 - p) + \varepsilon$ for all large $n$, for every $\varepsilon > 0$.** Take a
two-armed bandit whose arm $0$ pays $1$ with probability $p$ and $0$ otherwise and whose arm $1$
pays $1/2$ in every round, with $1/2 < p \le 1$. Let $f$ be a deterministic policy, $f_t(h)$ being
the arm that it plays after a history $h$ of $t$ rounds, measurable in $h$, that plays arm $0$ in
round $1$ and, from round $3$ on, plays arm $0$ whenever the mean of the rewards of arm $0$ is
larger than that of arm $1$. Means are taken over the rewards of all rounds so far, the mean of an
arm not yet played being $0$. Then:

1. in the reward-stack model, the probability that arm $0$ is not played after some round is at most
   $2(1 - p)$;
2. for every $\varepsilon > 0$ and every large enough $n$,
   $R_n / n \le 2(p - 1/2)(1 - p) + \varepsilon$.

In the reward-stack model the rewards of each arm are read in order from a sequence of independent
draws of its law, and the policy plays every round on these sequences.
$R_n = np - \mathbb E[Y_1 + \dots + Y_n]$ is the regret after $n$ rounds, with $Y_t$ the reward of
round $t$.

Source: derived here. The number $2(1 - p)$ is $(1 - p) + p \cdot (1 - p)/p$, where $(1 - p)/p$ is,
in substance, the probability that a walk with steps $+1$ of probability $p$ and $-1$ otherwise ever
goes below its start, from the ruin problem in W. Feller, *An Introduction to Probability Theory and
Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter XIV. -/
theorem givesUp_and_regret_upper (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf0 : ∀ h, f 0 h = 0)
    (hplay0 : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      histMean h (pullCount 1 h) 1 < histMean h (pullCount 0 h) 0 → f t h = 0) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} ≤ 2 * (1 - p) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, regret ν π n / n ≤ 2 * ((p : ℝ) - 1 / 2) * (1 - p) + ε := by
  obtain ⟨h1, h2⟩ := upper_core (R := fun a b => b < a) hp hν0 hν1 hf hπ hf0 hplay0
    (measurableSet_downAll measurableSet_Iic)
    (measureReal_leAll hp) fun y hy k hk b hb => by
      have : ¬ walk y k ≤ 0 := fun h => hy ⟨k, hk, h⟩
      rw [← mean_le_half_iff y hk] at this
      linarith
  refine ⟨h1, fun ε hε => ?_⟩
  filter_upwards [h2 ε hε] with n hn
  linarith

/-- **For a coin arm paying $1$ with probability $1/2 < p \le 1$ against an arm paying $1/2$, the
greedy policy that breaks ties for the coin arm gives it up for good with probability $(1 - p)/p$,
and its regret per round tends to $(p - 1/2)(1 - p)/p$.** Take a two-armed bandit whose arm $0$ pays
$1$ with probability $p$ and $0$ otherwise and whose arm $1$ pays $1/2$ in every round, with
$1/2 < p \le 1$. Let $f$ be a deterministic policy, $f_t(h)$ being the arm that it plays after a
history $h$ of $t$ rounds, measurable in $h$, that plays arm $0$ in round $1$, arm $1$ in round $2$
and, from round $3$ on, arm $1$ exactly when the mean of the rewards of arm $0$ is smaller than that
of arm $1$. Means are taken over the rewards of all rounds so far, the mean of an arm not yet played
being $0$. Then:

1. in the reward-stack model, the probability that arm $0$ is not played after some round is
   $(1 - p)/p$;
2. $R_n / n$ tends to $(p - 1/2)(1 - p)/p$ as $n \to \infty$.

In the reward-stack model the rewards of each arm are read in order from a sequence of independent
draws of its law, and the policy plays every round on these sequences.
$R_n = np - \mathbb E[Y_1 + \dots + Y_n]$ is the regret after $n$ rounds, with $Y_t$ the reward of
round $t$.

Source: derived here. The number $(1 - p)/p$ is, in substance, the probability that a walk with
steps $+1$ of probability $p$ and $-1$ otherwise ever goes below its start, from the ruin problem in
W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
(1968), Chapter XIV. -/
theorem givesUp_and_regret_ties_to_coin (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf0 : ∀ h, f 0 h = 0) (hf1 : ∀ h, f 1 h = 1)
    (htie : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      f t h = 1 ↔ histMean h (pullCount 0 h) 0 < histMean h (pullCount 1 h) 1) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} = (1 - p) / p ∧
      Tendsto (fun n : ℕ ↦ regret ν π n / n) atTop (𝓝 (((p : ℝ) - 1 / 2) * ((1 - p) / p))) := by
  obtain ⟨l1, l2⟩ := givesUp_and_regret_lower hp hν0 hν1 hf hπ hf1
    fun t ht h hh => (htie t ht h).2 hh
  obtain ⟨u1, u2⟩ := upper_core (R := fun a b => ¬ a < b) hp hν0 hν1 hf hπ hf0
    (fun t ht h hh => fin_two_eq_zero fun h1 => hh ((htie t ht h).1 h1))
    (measurableSet_downAll measurableSet_Iio)
    (measureReal_ltAll hp) fun y hy k hk b hb => by
      have : ¬ walk y k < 0 := fun h => hy ⟨k, hk, h⟩
      rw [← mean_lt_half_iff y hk] at this
      intro h
      linarith
  exact ⟨le_antisymm u1 l1, tendsto_of_eventually l2 u2⟩

/-- **For a coin arm paying $1$ with probability $1/2 < p \le 1$ against an arm paying $1/2$, the
greedy policy that breaks ties for the second arm gives up the coin arm for good with probability
$2(1 - p)$, and its regret per round tends to $2(p - 1/2)(1 - p)$.** Take a two-armed bandit whose
arm $0$ pays $1$ with probability $p$ and $0$ otherwise and whose arm $1$ pays $1/2$ in every round,
with $1/2 < p \le 1$. Let $f$ be a deterministic policy, $f_t(h)$ being the arm that it plays after
a history $h$ of $t$ rounds, measurable in $h$, that plays arm $0$ in round $1$, arm $1$ in round
$2$ and, from round $3$ on, arm $1$ exactly when the mean of the rewards of arm $0$ is at most that
of arm $1$. Means are taken over the rewards of all rounds so far, the mean of an arm not yet played
being $0$. Then:

1. in the reward-stack model, the probability that arm $0$ is not played after some round is
   $2(1 - p)$;
2. $R_n / n$ tends to $2(p - 1/2)(1 - p)$ as $n \to \infty$.

In the reward-stack model the rewards of each arm are read in order from a sequence of independent
draws of its law, and the policy plays every round on these sequences.
$R_n = np - \mathbb E[Y_1 + \dots + Y_n]$ is the regret after $n$ rounds, with $Y_t$ the reward of
round $t$.

Source: derived here. The number $2(1 - p)$ is $(1 - p) + p \cdot (1 - p)/p$, where $(1 - p)/p$ is,
in substance, the probability that a walk with steps $+1$ of probability $p$ and $-1$ otherwise ever
goes below its start, from the ruin problem in W. Feller, *An Introduction to Probability Theory and
Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter XIV. -/
theorem givesUp_and_regret_ties_to_sure (hp : 1 / 2 < (p : ℝ))
    (hν0 : ν.law 0 = bernoulliMeasure 1 0 p) (hν1 : ν.law 1 = Measure.dirac (1 / 2))
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf0 : ∀ h, f 0 h = 0) (hf1 : ∀ h, f 1 h = 1)
    (htie : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      f t h = 1 ↔ histMean h (pullCount 0 h) 0 ≤ histMean h (pullCount 1 h) 1) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t (detRun f x t) = 1} = 2 * (1 - p) ∧
      Tendsto (fun n : ℕ ↦ regret ν π n / n) atTop (𝓝 (2 * ((p : ℝ) - 1 / 2) * (1 - p))) := by
  obtain ⟨l1, l2⟩ := lower_core (R := (· ≤ ·)) (P := 2 * (1 - (p : ℝ))) hp hν0 hν1 hf hπ hf1
    (fun t ht h hh => (htie t ht h).2 hh) (measurableSet_downSet measurableSet_Iic)
    (by rw [← measureReal_leAll hp]; exact tendsto_downSet _)
    (fun _ y ⟨k, hk1, hkK, hw⟩ => ⟨k, hk1, hkK, (mean_le_half_iff y hk1).2 hw⟩)
  obtain ⟨u1, u2⟩ := givesUp_and_regret_upper hp hν0 hν1 hf hπ hf0
    fun t ht h hh => fin_two_eq_zero fun h1 => absurd ((htie t ht h).1 h1) (not_le.2 hh)
  refine ⟨le_antisymm u1 l1, tendsto_of_eventually (fun ε hε => ?_) u2⟩
  filter_upwards [l2 ε hε] with n hn
  linarith

/-- **Over $1/2 < p \le 1$, the largest value of $(p - 1/2)(1 - p)/p$ is $3/2 - \sqrt 2$, and the
largest value of $2(p - 1/2)(1 - p)$ is $1/8$.** Both largest values are attained.

Source: derived here. -/
theorem isGreatest_rates :
    IsGreatest ((fun q : ℝ ↦ (q - 1 / 2) * ((1 - q) / q)) '' Set.Ioc (1 / 2) 1)
        (3 / 2 - √2) ∧
      IsGreatest ((fun q : ℝ ↦ 2 * (q - 1 / 2) * (1 - q)) '' Set.Ioc (1 / 2) 1) (1 / 8) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √2 < 2 := by nlinarith
  refine ⟨⟨⟨1 / √2, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_one (by positivity)]
    linarith
  · field_simp
    nlinarith
  · rintro _ ⟨q, ⟨hq1, -⟩, rfl⟩
    have hq : 0 < q := by linarith
    simp only
    rw [show (q - 1 / 2) * ((1 - q) / q) = 3 / 2 - (q + 1 / (2 * q)) by field_simp; ring]
    have : √2 ≤ q + 1 / (2 * q) := by
      rw [show q + 1 / (2 * q) = (2 * q ^ 2 + 1) / (2 * q) by field_simp,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√2 * q - 1)]
    linarith
  · rintro _ ⟨q, -, rfl⟩
    simp only
    nlinarith [sq_nonneg (q - 3 / 4)]

end Cslib.MachineLearning.Bandit.GreedyGivesUp
