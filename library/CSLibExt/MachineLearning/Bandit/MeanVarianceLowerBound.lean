/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Bernoulli
import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
import CSLibExt.MachineLearning.Bandit.Trajectory
import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.Pinsker

/-!
# Mean-variance bandits: a lower bound of order `n^{-1/3}`

In a risk-averse bandit the quality of an arm with mean `μ_i` and variance `σ_i²` is its
mean-variance `MV_i = σ_i² - ρ μ_i`, for a tolerance to risk `ρ ≥ 0`; smaller is better. The
pseudo-regret after `n` rounds with `T_i` plays of arm `i` is
`R_n = (1/n) ∑_i T_i (MV_i - min_j MV_j) + (2/n²) ∑_i ∑_{j ≠ i} T_i T_j (μ_i - μ_j)²`.
Its second term is the penalty for mixing arms with different means: four times the variance of
the means `μ_i` under the weights `T_i / n`.

* `meanVariance_regret_ge`: for every `ρ ≥ 0`, every `n ≥ 1` and every policy, one of two explicit
  two-armed bandits with laws on `[0, 1]` has expected pseudo-regret at least
  `3 n^{-1/3} / (4096 (1 + ρ)²)`.

## Proof outline

Arm `0` has the same law in both bandits, with mean `3/4 - s` and variance `s`, where
`s = 3 / (16 (1 + ρ))`: its mean-variance is that of a Bernoulli law of mean `3/4`. Arm `1` is
Bernoulli of mean `3/4 - ε` or `3/4 + ε`, with `ε` of order `n^{-1/3}`, so it is worse in the first
bandit and better in the second, by about `ε (1/2 + ρ)`. If arm `1` has at least `n^{2/3}/2` plays
with probability at least `1/8` under the first bandit, either it has more than `n/2` plays, which
costs the gap, or both arms have many plays, and the second term costs about `n^{-1/3} s²`.
Otherwise, by the change of measure at the time when arm `1` reaches `⌈n^{2/3}/2⌉` plays and
Pinsker's inequality, arm `1` has fewer than `n^{2/3}/2` plays with probability more than `1/2`
under the second bandit, where it is the better arm.

## References

* [A. Sani, A. Lazaric and R. Munos, *Risk-Aversion in Multi-armed Bandits*, Advances in Neural
  Information Processing Systems 25, 2012 (read: Sections 2, 4 and 7)][sani2012risk].
* [S. Vakili and Q. Zhao, *Risk-Averse Multi-Armed Bandit Problems Under Mean-Variance Measure*,
  IEEE Journal of Selected Topics in Signal Processing 10(6), 2016 (read: Section 5 and
  Appendix I)][vakili2016risk].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal unitInterval

namespace Cslib.MachineLearning.Bandit

/-! ### Pull counts along a trajectory -/

-- The pull count of an arm on the first `j + 1` rounds of a trajectory.
private theorem pullCount_prefix_succ (a : Fin 2) (ω : Trajectory 2) (j : ℕ) :
    pullCount a (Trajectory.prefix (j + 1) ω) =
      pullCount a (Trajectory.prefix j ω) + if (ω j).1 = a then 1 else 0 := by
  have e : Trajectory.prefix (j + 1) ω =
      Fin.snoc (Trajectory.prefix j ω) ((ω j).1, (ω j).2) := by
    funext u
    induction u using Fin.lastCases with
    | last => simp [Trajectory.prefix]
    | cast u => simp [Trajectory.prefix]
  rw [e, pullCount_snoc]

-- Pull counts along a trajectory increase with the number of rounds.
private theorem pullCount_prefix_mono (a : Fin 2) (ω : Trajectory 2) {i j : ℕ} (h : i ≤ j) :
    pullCount a (Trajectory.prefix i ω) ≤ pullCount a (Trajectory.prefix j ω) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pullCount_prefix_succ]
    omega

/-! ### The time at which arm `1` reaches `M` plays -/

-- The first round `j ≤ n` after which arm `1` has `M` plays, or `n`.
private def hit (M n : ℕ) (ω : Trajectory 2) : ℕ :=
  Nat.find (p := fun j => M ≤ pullCount 1 (Trajectory.prefix j ω) ∨ n ≤ j) ⟨n, Or.inr le_rfl⟩

-- The time is at most `i` exactly when arm `1` has `M` plays after `i` rounds, or `n ≤ i`.
private theorem hit_le_iff (M n : ℕ) (ω : Trajectory 2) (i : ℕ) :
    hit M n ω ≤ i ↔ M ≤ pullCount 1 (Trajectory.prefix i ω) ∨ n ≤ i := by
  rw [hit, Nat.find_le_iff]
  constructor
  · rintro ⟨j, hj, hP⟩
    rcases hP with hP | hP
    · exact Or.inl (hP.trans (pullCount_prefix_mono 1 ω hj))
    · exact Or.inr (hP.trans hj)
  · intro hP
    exact ⟨i, le_rfl, hP⟩

-- The time is at most `n`.
private theorem hit_le (M n : ℕ) (ω : Trajectory 2) : hit M n ω ≤ n :=
  (hit_le_iff M n ω n).2 (Or.inr le_rfl)

-- The time is a stopping time of the observations.
private theorem isStoppingTime_hit (M n : ℕ) :
    IsStoppingTime (observationFiltration 2) fun ω => (hit M n ω : WithTop ℕ) := by
  intro i
  have e : {ω : Trajectory 2 | (hit M n ω : WithTop ℕ) ≤ i} =
      {ω | M ≤ pullCount 1 (Trajectory.prefix i ω) ∨ n ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_le, hit_le_iff]
  change MeasurableSet[observationFiltration 2 i]
    {ω : Trajectory 2 | (hit M n ω : WithTop ℕ) ≤ i}
  rw [e]
  by_cases hn : n ≤ i
  · simp [hn]
  · simp only [hn, or_false]
    exact ⟨{h | M ≤ pullCount 1 h}, (measurable_pullCount 1) (measurableSet_Ici), rfl⟩

-- The event that arm `1` has fewer than `M` plays in `n` rounds is observable at the time.
private theorem measurableSet_event (M n : ℕ) :
    MeasurableSet[(isStoppingTime_hit M n).measurableSpace]
      {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} := by
  have hF : MeasurableSet[observationFiltration 2 n]
      {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} :=
    ⟨{h | pullCount 1 h < M}, (measurable_pullCount 1) (measurableSet_Iio), rfl⟩
  refine ⟨(le_iSup (fun t => (observationFiltration 2 t : MeasurableSpace (Trajectory 2))) n) _ hF,
    fun i => ?_⟩
  change MeasurableSet[observationFiltration 2 i]
    ({ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} ∩
      {ω | (hit M n ω : WithTop ℕ) ≤ i})
  by_cases hn : n ≤ i
  · have e : {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} ∩
        {ω | (hit M n ω : WithTop ℕ) ≤ i} =
        {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, and_iff_left_iff_imp]
      exact fun _ => (hit_le M n ω).trans hn
    rw [e]
    exact (observationFiltration 2).mono hn _ hF
  · have e : {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} ∩
        {ω | (hit M n ω : WithTop ℕ) ≤ i} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, hit_le_iff, hn,
        or_false, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      exact lt_of_le_of_lt (pullCount_prefix_mono 1 ω (show i ≤ n by omega)) h
    rw [e]
    exact @MeasurableSet.empty _ (observationFiltration 2 i)

-- Arm `1` has at most `M` plays before the time.
private theorem stoppedPullCount_hit_le (M n : ℕ) (ω : Trajectory 2) :
    stoppedPullCount (fun ω => (hit M n ω : WithTop ℕ)) 1 ω ≤ M := by
  rw [stoppedPullCount_of_eq (n := hit M n ω) rfl]
  norm_cast
  rcases Nat.eq_zero_or_pos (hit M n ω) with h0 | hpos
  · rw [h0]
    simp [pullCount]
  · obtain ⟨j, hj⟩ : ∃ j, hit M n ω = j + 1 := ⟨hit M n ω - 1, by omega⟩
    have hmin : ¬ (M ≤ pullCount 1 (Trajectory.prefix j ω) ∨ n ≤ j) :=
      Nat.find_min (p := fun j => M ≤ pullCount 1 (Trajectory.prefix j ω) ∨ n ≤ j)
        ⟨n, Or.inr le_rfl⟩ (show j < hit M n ω by omega)
    push Not at hmin
    rw [hj, pullCount_prefix_succ]
    split_ifs <;> omega

/-! ### Change of measure -/

-- The relative entropy of the Bernoulli laws of the event "arm `1` has fewer than `M` plays in
-- `n` rounds" under two bandits that differ only in arm `1` is at most `M` times the relative
-- entropy of the laws of arm `1`.
private theorem bre_event_le (ν ν' : StochasticBandit 2) (π : Policy 2)
    (hlaw0 : ν.law 0 = ν'.law 0) {p q : I} (h1 : ν.law 1 = bernoulliMeasure (1 : ℝ) 0 p)
    (h1' : ν'.law 1 = bernoulliMeasure (1 : ℝ) 0 q) (M n : ℕ) :
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(canonicalLaw ν π n).real {h | pullCount 1 h < M}, by simp⟩
      ⟨(canonicalLaw ν' π n).real {h | pullCount 1 h < M}, by simp⟩ ≤
      M * MathlibExt.InformationTheory.binaryRelativeEntropy p q := by
  have hb := binaryRelativeEntropy_le_stoppedPullCount_of_bounded ν ν' π (isStoppingTime_hit M n)
    (n := n) (fun ω => Nat.cast_le.2 (hit_le M n ω)) (measurableSet_event M n)
  have hreal : ∀ v : StochasticBandit 2,
      (trajectoryLaw v π).real {ω : Trajectory 2 | pullCount 1 (Trajectory.prefix n ω) < M} =
        (canonicalLaw v π n).real {h | pullCount 1 h < M} := fun v => by
    have hS : MeasurableSet {h : History 2 n | pullCount 1 h < M} :=
      (measurable_pullCount 1) (measurableSet_Iio (a := M))
    rw [← map_prefix_trajectoryLaw v π n, map_measureReal_apply (Trajectory.measurable_prefix n) hS]
    rfl
  simp only [hreal] at hb
  refine hb.trans ?_
  rw [Fin.sum_univ_two, hlaw0, klDiv_self, mul_zero, zero_add, h1, h1',
    MathlibExt.InformationTheory.klDiv_bernoulliMeasure one_ne_zero]
  gcongr
  calc ∫⁻ ω, stoppedPullCount (fun ω => (hit M n ω : WithTop ℕ)) 1 ω ∂trajectoryLaw ν π
      ≤ ∫⁻ _ω, (M : ℝ≥0∞) ∂trajectoryLaw ν π := lintegral_mono (stoppedPullCount_hit_le M n)
    _ = M := by rw [lintegral_const, measure_univ, mul_one]

-- The relative entropy of two Bernoulli laws is at most their chi-square divergence.
private theorem bre_le_chiSq {p q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    MathlibExt.InformationTheory.binaryRelativeEntropy p q ≤
      ENNReal.ofReal (((p : ℝ) - q) ^ 2 / (q * (1 - q))) := by
  rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal p q
    (fun h => absurd (congrArg Subtype.val h) hq0.ne') (fun h => absurd (congrArg Subtype.val h)
      hq1.ne)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a * Real.log (a / b) ≤ a * (a / b - 1) := by
    intro a b ha hb
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ha
  have h1 := key hp0 hq0
  have h2 := key (sub_nonneg.2 hp1) (sub_pos.2 hq1)
  have e : (p : ℝ) * ((p : ℝ) / q - 1) + (1 - p) * ((1 - (p : ℝ)) / (1 - q) - 1) =
      ((p : ℝ) - q) ^ 2 / (q * (1 - q)) := by
    have : (1 : ℝ) - q ≠ 0 := (sub_pos.2 hq1).ne'
    field_simp
    ring
  linarith

-- Binary Pinsker: if `d(u, v) ≤ D ≤ 27/256` and `u > 7/8`, then `v > 1/2`.
private theorem half_lt_of_bre_le {u v : I} {D : ℝ} (hu : 7 / 8 < (u : ℝ)) (hD : D ≤ 27 / 256)
    (h : MathlibExt.InformationTheory.binaryRelativeEntropy u v ≤ ENNReal.ofReal D) :
    1 / 2 < (v : ℝ) := by
  have hv0 : (v : ℝ) ≠ 0 := by
    intro hv
    have hv' : v = 0 := Subtype.ext hv
    have htop := (MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff u v).2
      (Or.inl ⟨hv', fun hu0 => by rw [hu0] at hu; norm_num at hu⟩)
    rw [htop] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  by_cases hv1 : (v : ℝ) = 1
  · rw [hv1]; norm_num
  have hv0' : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv0)
  have hv1' : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1
  rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal u v
    (fun h => absurd (congrArg Subtype.val h) hv0) (fun h => absurd (congrArg Subtype.val h)
      hv1)] at h
  have hP := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc u.2.1 u.2.2 hv0' hv1'
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h) with h' | h'
  · nlinarith
  · nlinarith

/-! ### Real inequalities and integrals -/

-- On the event that arm `1` has at least `n t / 2` plays, the regret of the first bandit is at
-- least `min (t Γ², Δ / 2)`.
private theorem lowerA {n T0 T1 Δ Γ t : ℝ} (hn : 0 < n) (hT0 : 0 ≤ T0) (hsum : T0 + T1 = n)
    (hT1 : n * t / 2 ≤ T1) (ht0 : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    min (t * Γ ^ 2) (Δ / 2) ≤ T1 * Δ / n + 4 * T0 * T1 * Γ ^ 2 / n ^ 2 := by
  have hT1' : 0 ≤ T1 := le_trans (by positivity) hT1
  have hA : 0 ≤ T1 * Δ / n := by positivity
  have hB : 0 ≤ 4 * T0 * T1 * Γ ^ 2 / n ^ 2 := by positivity
  by_cases h : T1 ≤ n / 2
  · refine (min_le_left _ _).trans ?_
    have hT0' : n / 2 ≤ T0 := by linarith
    have hprod : n * t / 2 * (n / 2) ≤ T1 * T0 :=
      mul_le_mul hT1 hT0' (by positivity) hT1'
    have : t * Γ ^ 2 ≤ 4 * T0 * T1 * Γ ^ 2 / n ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hG : 0 ≤ Γ ^ 2 := sq_nonneg Γ
      nlinarith
    linarith
  · refine (min_le_right _ _).trans ?_
    push Not at h
    have : Δ / 2 ≤ T1 * Δ / n := by
      rw [le_div_iff₀ hn]
      nlinarith
    linarith

-- On the event that arm `1` has fewer than `n t / 2` plays, with `t ≤ 1`, the regret of the
-- second bandit is at least `Δ / 2`.
private theorem lowerB {n T0 T1 Δ Γ t : ℝ} (hn : 0 < n) (hT0 : 0 ≤ T0) (hT1' : 0 ≤ T1)
    (hsum : T0 + T1 = n) (hT1 : T1 < n * t / 2) (ht1 : t ≤ 1) (hΔ : 0 ≤ Δ) :
    Δ / 2 ≤ T0 * Δ / n + 4 * T0 * T1 * Γ ^ 2 / n ^ 2 := by
  have hB : 0 ≤ 4 * T0 * T1 * Γ ^ 2 / n ^ 2 := by positivity
  have hT0' : n / 2 ≤ T0 := by nlinarith
  have : Δ / 2 ≤ T0 * Δ / n := by
    rw [le_div_iff₀ hn]
    nlinarith
  linarith

-- The regret in closed form is integrable: the pull counts are at most `n`.
private theorem integrable_closed {n : ℕ} (μ : Measure (History 2 n)) [IsProbabilityMeasure μ]
    (i : Fin 2) (a b : ℝ) :
    Integrable (fun h => (pullCount i h : ℝ) * a / n +
      4 * (pullCount 0 h : ℝ) * (pullCount 1 h) * b / n ^ 2) μ := by
  have hT : ∀ j, Measurable fun h : History 2 n => (pullCount j h : ℝ) := fun j =>
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pullCount j)
  have hm : Measurable fun h : History 2 n => (pullCount i h : ℝ) * a / n +
      4 * (pullCount 0 h : ℝ) * (pullCount 1 h) * b / n ^ 2 :=
    (((hT i).mul_const a).div_const _).add
      ((((measurable_const.mul (hT 0)).mul (hT 1)).mul_const b).div_const _)
  refine (integrable_const (|a| + 4 * |b|)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun h => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [CharP.cast_eq_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, norm_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∀ j, (pullCount j h : ℝ) ≤ n := fun j => by exact_mod_cast pullCount_le j h
  have h0 : ∀ j, (0 : ℝ) ≤ pullCount j h := fun j => Nat.cast_nonneg _
  have e1 : |(pullCount i h : ℝ) * a / n| ≤ |a| := by
    rw [abs_div, abs_mul, abs_of_nonneg (h0 i), abs_of_pos hnR, div_le_iff₀ hnR]
    nlinarith [abs_nonneg a, hle i]
  have e2 : |4 * (pullCount 0 h : ℝ) * (pullCount 1 h) * b / n ^ 2| ≤ 4 * |b| := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (h0 0), abs_of_nonneg (h0 1),
      abs_of_pos (by positivity : (0 : ℝ) < n ^ 2), div_le_iff₀ (by positivity)]
    have hp : (pullCount 0 h : ℝ) * pullCount 1 h ≤ n ^ 2 := by
      nlinarith [hle 0, hle 1, h0 0, h0 1]
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this]
    nlinarith [abs_nonneg b]
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

/-! ### The constants -/

-- With `s (1 + ρ) = 3/16` and `ε = s t / 4`, `t ≤ 1`: the two lower bounds of the first
-- bandit are at least `3 t / (512 (1 + ρ)²)`.
private theorem constA {s t ε ρ : ℝ} (hρ : 0 ≤ ρ) (hs : s * (1 + ρ) = 3 / 16) (hs0 : 0 < s)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hε : ε = s * t / 4) :
    3 * t / (512 * (1 + ρ) ^ 2) ≤ t * (s - ε) ^ 2 ∧
      3 * t / (512 * (1 + ρ) ^ 2) ≤ (ε * (1 / 2 + ρ) - ε ^ 2) / 2 := by
  have hρ1 : 0 < 1 + ρ := by linarith
  have hρ2 : 1 ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
  have hse : 3 * s / 4 ≤ s - ε := by rw [hε]; nlinarith
  have hsq : (3 * s / 4) ^ 2 ≤ (s - ε) ^ 2 := pow_le_pow_left₀ (by positivity) hse 2
  have hs2 : (s * (1 + ρ)) ^ 2 = 9 / 256 := by rw [hs]; norm_num
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h1 : t * (3 * s / 4) ^ 2 * (512 * (1 + ρ) ^ 2) = 288 * t * (s * (1 + ρ)) ^ 2 := by ring
    have h2 : t * (3 * s / 4) ^ 2 ≤ t * (s - ε) ^ 2 := mul_le_mul_of_nonneg_left hsq ht0.le
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 512 * (1 + ρ) ^ 2)
    rw [h1, hs2] at h3
    linarith
  · have hsρ : 3 / 32 ≤ s * (1 / 2 + ρ) := by nlinarith
    have hεs : ε ≤ 3 / 64 := by
      rw [hε]
      have : s ≤ 3 / 16 := by nlinarith
      nlinarith
    have hερ : ε ^ 2 ≤ ε * (1 / 2 + ρ) / 2 := by
      have : 0 ≤ ε := by rw [hε]; positivity
      nlinarith
    have h4 : ε * (1 / 2 + ρ) = t * (s * (1 / 2 + ρ)) / 4 := by rw [hε]; ring
    have h5 : 3 * t / 128 ≤ ε * (1 / 2 + ρ) := by rw [h4]; nlinarith
    have h6 : 3 * t / (512 * (1 + ρ) ^ 2) ≤ 3 * t / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

-- The lower bound of the second bandit is at least `3 t / 256`.
private theorem constB {s t ε ρ : ℝ} (hρ : 0 ≤ ρ) (hs : s * (1 + ρ) = 3 / 16) (ht0 : 0 < t)
    (hε : ε = s * t / 4) : 3 * t / 256 ≤ (ε * (1 / 2 + ρ) + ε ^ 2) / 2 := by
  have hsρ : 3 / 32 ≤ s * (1 / 2 + ρ) := by nlinarith
  have h4 : ε * (1 / 2 + ρ) = t * (s * (1 / 2 + ρ)) / 4 := by rw [hε]; ring
  have h5 : 3 * t / 128 ≤ ε * (1 / 2 + ρ) := by rw [h4]; nlinarith
  nlinarith [sq_nonneg ε]

-- The chi-square divergence of the two laws of arm `1` is at most `2 s² t²`.
private theorem constChi {s t ε : ℝ} {qA qB : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 64)
    (hε : ε = s * t / 4) (hqA : qA = 3 / 4 - ε) (hqB : qB = 3 / 4 + ε) :
    (qA - qB) ^ 2 / (qB * (1 - qB)) ≤ 2 * s ^ 2 * t ^ 2 := by
  have hpos : 1 / 8 ≤ qB * (1 - qB) := by rw [hqB]; nlinarith
  rw [div_le_iff₀ (by linarith)]
  have e : (qA - qB) ^ 2 = 2 * s ^ 2 * t ^ 2 * (1 / 8) := by rw [hqA, hqB, hε]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hpos (by positivity)

-- The bound on the relative entropy: `(n t / 2 + 1) 2 s² t² ≤ 27/256`.
private theorem constD {n s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 3 / 16) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht3 : n * t ^ 3 = 1) : (n * t / 2 + 1) * (2 * s ^ 2 * t ^ 2) ≤ 27 / 256 := by
  have e : (n * t / 2 + 1) * (2 * s ^ 2 * t ^ 2) = s ^ 2 * (n * t ^ 3) + 2 * s ^ 2 * t ^ 2 := by
    ring
  rw [e, ht3]
  have hs2 : s ^ 2 ≤ 9 / 256 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- **No policy for mean-variance bandits has worst-case pseudo-regret of smaller order than
$n^{-1/3}$.** Let $\rho \ge 0$. For a two-armed bandit whose arm $i$ has a law $\nu_i$ on
$\mathbb R$ with mean $\mu_i$ and variance $\sigma_i^2 = \int (x - \mu_i)^2 \, d\nu_i(x)$, let
$\mathrm{MV}_i = \sigma_i^2 - \rho \mu_i$ be its mean-variance, smaller being better. For a history
of $n \ge 1$ rounds in which arm $i$ is played $T_i$ times, the pseudo-regret is
$$R_n = \frac1n \sum_i T_i \Bigl(\mathrm{MV}_i - \min_j \mathrm{MV}_j\Bigr)
  + \frac{2}{n^2} \sum_i \sum_{j \ne i} T_i T_j (\mu_i - \mu_j)^2.$$
Let $s = 3 / (16 (1 + \rho))$, $t = n^{-1/3}$ and $\varepsilon = s t / 4$.

1. There is a probability law on $[0, 1]$ with mean $3/4 - s$ and variance $s$.
2. Let $\nu_A$ and $\nu_B$ be two-armed bandits in which arm $0$ has the same law, with mean
   $3/4 - s$ and variance $s$, and arm $1$ has the law with mass $3/4 - \varepsilon$ on $1$ and
   $1/4 + \varepsilon$ on $0$ in $\nu_A$, and mass $3/4 + \varepsilon$ on $1$ and
   $1/4 - \varepsilon$ on $0$ in $\nu_B$. Then for every policy, which chooses the arm of each round
   from the arms and rewards of the earlier rounds, possibly at random,
   $\max(\mathbb E_{\nu_A} R_n, \mathbb E_{\nu_B} R_n) \ge 3 n^{-1/3} / (4096 (1 + \rho)^2)$.

The second term of $R_n$ is the penalty for mixing arms with different means: it is four times
the variance of the means $\mu_i$ under the weights $T_i / n$.

Source: the question is asked by [A. Sani, A. Lazaric and R. Munos, *Risk-Aversion in Multi-armed
Bandits*, Advances in Neural Information Processing Systems 25, 2012 (read: Sections 2, 4 and
7)][sani2012risk], whose explore-then-exploit algorithm has expected pseudo-regret of order at most
$K n^{-1/3}$ on $K$ arms with laws on $[0, 1]$, and who ask whether $n^{-1/3}$ is the best possible
worst-case rate. [S. Vakili and Q. Zhao, *Risk-Averse Multi-Armed Bandit Problems Under
Mean-Variance Measure*, IEEE Journal of Selected Topics in Signal Processing 10(6), 2016 (read:
Section 5 and Appendix I)][vakili2016risk] answer it for their own regret, which is defined from
the variance of the whole reward sequence and not normalized by the horizon $T$: they prove a lower
bound of order $T^{2/3}$ for $T$ large, by comparing two problems whose gap is of order $T^{-1/3}$.
That comparison of two problems is followed here. Derived here: the bound for the pseudo-regret of
Sani, Lazaric and Munos, with an explicit constant, for every $\rho \ge 0$ and every $n \ge 1$, and
the two bandits. -/
theorem meanVariance_regret_ge (ρ : ℝ) (hρ : 0 ≤ ρ) {n : ℕ} (hn : 1 ≤ n) :
    let s : ℝ := 3 / (16 * (1 + ρ))
    let t : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
    let ε : ℝ := s * t / 4
    let mv : StochasticBandit 2 → Fin 2 → ℝ := fun ν i =>
      (∫ x, (x - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i
    let R : StochasticBandit 2 → History 2 n → ℝ := fun ν h =>
      (∑ i, (pullCount i h : ℝ) * (mv ν i - univ.inf' univ_nonempty (mv ν))) / n +
        2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
          (pullCount i h : ℝ) * pullCount j h * (ν.mean i - ν.mean j) ^ 2
    (∃ L : Measure ℝ, IsProbabilityMeasure L ∧ L (Set.Icc 0 1)ᶜ = 0 ∧
      ∫ x, x ∂L = 3 / 4 - s ∧ ∫ x, (x - (3 / 4 - s)) ^ 2 ∂L = s) ∧
    ∀ (νA νB : StochasticBandit 2) (qA qB : I), (qA : ℝ) = 3 / 4 - ε → (qB : ℝ) = 3 / 4 + ε →
      νA.law 0 = νB.law 0 → ∫ x, x ∂νA.law 0 = 3 / 4 - s →
      ∫ x, (x - (3 / 4 - s)) ^ 2 ∂νA.law 0 = s →
      νA.law 1 = bernoulliMeasure (1 : ℝ) 0 qA → νB.law 1 = bernoulliMeasure (1 : ℝ) 0 qB →
      ∀ π : Policy 2, 3 / (4096 * (1 + ρ) ^ 2) * t ≤
        max (∫ h, R νA h ∂canonicalLaw νA π n) (∫ h, R νB h ∂canonicalLaw νB π n) := by
  intro s t ε mv R
  have hρ1 : 0 < 1 + ρ := by linarith
  have hs0 : 0 < s := by positivity
  have hs : s * (1 + ρ) = 3 / 16 := by
    change 3 / (16 * (1 + ρ)) * (1 + ρ) = 3 / 16
    field_simp
  have hs1 : s ≤ 3 / 16 := by nlinarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos hn0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  have ht3 : (n : ℝ) * t ^ 3 = 1 := by
    have e : t ^ 3 = (n : ℝ) ^ (-(1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast hn0.le _ 3).symm
    rw [e, show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hn0.ne']
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 3 / 64 := by
    change s * t / 4 ≤ 3 / 64
    nlinarith
  have hεdef : ε = s * t / 4 := rfl
  clear_value s t ε
  refine ⟨?_, ?_⟩
  · -- A law on `[0, 1]` with mean `3/4 - s` and variance `s`: mass `w` at `b` and `1 - w` at `0`.
    set m : ℝ := 3 / 4 - s with hm
    have hm0 : 9 / 16 ≤ m := by rw [hm]; linarith
    have hmpos : 0 < m := by linarith
    set b : ℝ := m + s / m with hb
    set w : ℝ := m ^ 2 / (m ^ 2 + s) with hw
    have hb0 : 0 ≤ b := by positivity
    have hb1 : b ≤ 1 := by
      rw [hb, ← sub_nonneg]
      have : 1 - (m + s / m) = (m - m ^ 2 - s) / m := by field_simp; ring
      rw [this]
      refine div_nonneg ?_ hmpos.le
      rw [hm]
      nlinarith
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := by rw [hw, div_le_one (by positivity)]; linarith
    refine ⟨bernoulliMeasure b 0 ⟨w, hw0, hw1⟩, inferInstance, ?_, ?_, ?_⟩
    · have hbS : b ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun h => h ⟨hb0, hb1⟩
      have h0S : (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun h => h ⟨le_rfl, zero_le_one⟩
      classical
      rw [bernoulliMeasure_apply _ measurableSet_Icc.compl]
      simp [hbS, h0S]
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, mul_zero, add_zero]
      rw [hw, hb]
      field_simp
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      rw [hw, hb]
      field_simp
      ring
  intro νA νB qA qB hqA hqB hlaw0 hmean0 hvar0 hA1 hB1 π
  set m : ℝ := 3 / 4 - s with hm
  -- Means and mean-variances.
  have hmA0 : νA.mean 0 = m := hmean0
  have hmB0 : νB.mean 0 = m := by rw [StochasticBandit.mean, ← hlaw0]; exact hmean0
  have hmean1 : ∀ (ν : StochasticBandit 2) (q : I), ν.law 1 = bernoulliMeasure (1 : ℝ) 0 q →
      ν.mean 1 = q := fun ν q h => by
    rw [StochasticBandit.mean, h, integral_bernoulliMeasure]
    simp
  have hvar1 : ∀ (ν : StochasticBandit 2) (q : I), ν.law 1 = bernoulliMeasure (1 : ℝ) 0 q →
      mv ν 1 = q * (1 - q) - ρ * q := fun ν q h => by
    change (∫ x, (x - ν.mean 1) ^ 2 ∂ν.law 1) - ρ * ν.mean 1 = _
    rw [hmean1 ν q h, h, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  have hmvA0 : mv νA 0 = s - ρ * m := by
    change (∫ x, (x - νA.mean 0) ^ 2 ∂νA.law 0) - ρ * νA.mean 0 = _
    rw [hmA0, hvar0]
  have hmvB0 : mv νB 0 = s - ρ * m := by
    change (∫ x, (x - νB.mean 0) ^ 2 ∂νB.law 0) - ρ * νB.mean 0 = _
    rw [hmB0, ← hlaw0, hvar0]
  have hmvA1 := hvar1 νA qA hA1
  have hmvB1 := hvar1 νB qB hB1
  rw [hqA] at hmvA1
  rw [hqB] at hmvB1
  have hmA1 : νA.mean 1 = 3 / 4 - ε := by rw [hmean1 νA qA hA1, hqA]
  have hmB1 : νB.mean 1 = 3 / 4 + ε := by rw [hmean1 νB qB hB1, hqB]
  -- The gaps.
  set ΔA : ℝ := ε * (1 / 2 + ρ) - ε ^ 2 with hΔA
  set ΔB : ℝ := ε * (1 / 2 + ρ) + ε ^ 2 with hΔB
  have hgapA : mv νA 1 - mv νA 0 = ΔA := by
    rw [hmvA1, hmvA0, hΔA, hm]
    linear_combination -hs
  have hgapB : mv νB 0 - mv νB 1 = ΔB := by
    rw [hmvB1, hmvB0, hΔB, hm]
    linear_combination hs
  have hΔA0 : ε * (1 / 2 + ρ) / 2 ≤ ΔA := by rw [hΔA]; nlinarith
  have hΔB0 : ε * (1 / 2 + ρ) ≤ ΔB := by rw [hΔB]; nlinarith
  have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  -- The regrets in closed form.
  have hRA : ∀ h, R νA h = (pullCount 1 h : ℝ) * ΔA / n +
      4 * (pullCount 0 h : ℝ) * (pullCount 1 h) * (s - ε) ^ 2 / n ^ 2 := fun h => by
    have hinf : univ.inf' univ_nonempty (mv νA) = mv νA 0 :=
      le_antisymm (inf'_le _ (mem_univ 0)) (le_inf' _ _ fun i _ => by
        fin_cases i
        · exact le_rfl
        · change mv νA 0 ≤ mv νA 1
          linarith)
    change (∑ i, (pullCount i h : ℝ) * (mv νA i - univ.inf' univ_nonempty (mv νA))) / n +
        2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
          (pullCount i h : ℝ) * pullCount j h * (νA.mean i - νA.mean j) ^ 2 = _
    rw [hinf, Fin.sum_univ_two, Fin.sum_univ_two, herase0, herase1, sum_singleton,
      sum_singleton, hmA0, hmA1, ← hgapA, hm]
    field_simp
    ring
  have hRB : ∀ h, R νB h = (pullCount 0 h : ℝ) * ΔB / n +
      4 * (pullCount 0 h : ℝ) * (pullCount 1 h) * (s + ε) ^ 2 / n ^ 2 := fun h => by
    have hinf : univ.inf' univ_nonempty (mv νB) = mv νB 1 :=
      le_antisymm (inf'_le _ (mem_univ 1)) (le_inf' _ _ fun i _ => by
        fin_cases i
        · change mv νB 1 ≤ mv νB 0
          linarith
        · exact le_rfl)
    change (∑ i, (pullCount i h : ℝ) * (mv νB i - univ.inf' univ_nonempty (mv νB))) / n +
        2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
          (pullCount i h : ℝ) * pullCount j h * (νB.mean i - νB.mean j) ^ 2 = _
    rw [hinf, Fin.sum_univ_two, Fin.sum_univ_two, herase0, herase1, sum_singleton,
      sum_singleton, hmB0, hmB1, ← hgapB, hm]
    field_simp
    ring
  have hsum : ∀ h : History 2 n, (pullCount 0 h : ℝ) + pullCount 1 h = n := fun h => by
    have := sum_pullCount h
    rw [Fin.sum_univ_two] at this
    exact_mod_cast this
  -- The event and its probabilities.
  set S : Set (History 2 n) := {h | (pullCount 1 h : ℝ) < n * t / 2} with hS
  set M : ℕ := ⌈(n : ℝ) * t / 2⌉₊ with hM
  have hSM : S = {h | pullCount 1 h < M} := by
    ext h
    simp only [hS, hM, Set.mem_ofPred_eq, Nat.lt_ceil]
  have hSm : MeasurableSet S := by
    rw [hSM]; exact (measurable_pullCount 1) measurableSet_Iio
  have hRAint : Integrable (R νA) (canonicalLaw νA π n) := by
    have := integrable_closed (canonicalLaw νA π n) 1 ΔA ((s - ε) ^ 2)
    exact this.congr (ae_of_all _ fun h => (hRA h).symm)
  have hRBint : Integrable (R νB) (canonicalLaw νB π n) := by
    have := integrable_closed (canonicalLaw νB π n) 0 ΔB ((s + ε) ^ 2)
    exact this.congr (ae_of_all _ fun h => (hRB h).symm)
  have hRA0 : ∀ h, 0 ≤ R νA h := fun h => by
    rw [hRA]
    have : 0 ≤ ΔA := le_trans (by positivity) hΔA0
    positivity
  have hRB0 : ∀ h, 0 ≤ R νB h := fun h => by
    rw [hRB]
    have : 0 ≤ ΔB := le_trans (by positivity) hΔB0
    positivity
  obtain ⟨hcA1, hcA2⟩ := constA hρ hs hs0 ht0 ht1 hεdef
  have hcB := constB hρ hs ht0 hεdef
  by_cases hcase : (1 / 8 : ℝ) ≤ (canonicalLaw νA π n).real Sᶜ
  · -- Arm `1` is often played under the first bandit.
    have hb : ∀ h ∈ Sᶜ, 3 * t / (512 * (1 + ρ) ^ 2) ≤ R νA h := by
      intro h hh
      have hT1 : (n : ℝ) * t / 2 ≤ pullCount 1 h := by
        simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hh
        exact hh
      have hlow := lowerA (Γ := s - ε) hn0 (Nat.cast_nonneg _) (hsum h) hT1 ht0.le
        (le_trans (by positivity) hΔA0)
      rw [hRA]
      exact le_trans (le_min hcA1 (by rw [hΔA]; exact hcA2)) hlow
    have hE := (mul_le_mul_of_nonneg_left (measureReal_mono fun h hh => hb h hh)
      (by positivity)).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hRA0) hRAint _)
    refine le_trans ?_ (le_max_left _ _)
    calc 3 / (4096 * (1 + ρ) ^ 2) * t = 3 * t / (512 * (1 + ρ) ^ 2) * (1 / 8) := by
          field_simp; ring
      _ ≤ 3 * t / (512 * (1 + ρ) ^ 2) * (canonicalLaw νA π n).real Sᶜ :=
          mul_le_mul_of_nonneg_left hcase (by positivity)
      _ ≤ _ := hE
  · -- Arm `1` is rarely played under the first bandit, hence under the second.
    push Not at hcase
    have hPA : 7 / 8 < (canonicalLaw νA π n).real S := by
      rw [probReal_compl_eq_one_sub hSm] at hcase
      linarith
    have hqB0 : 0 < (qB : ℝ) := by rw [hqB]; linarith
    have hqB1 : (qB : ℝ) < 1 := by rw [hqB]; linarith
    set D : ℝ := (M : ℝ) * (((qA : ℝ) - qB) ^ 2 / (qB * (1 - qB))) with hD
    have hDle : D ≤ 27 / 256 := by
      have hchi := constChi hε0.le hε1 hεdef hqA hqB
      have hM : (M : ℝ) ≤ n * t / 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hchi0 : 0 ≤ ((qA : ℝ) - qB) ^ 2 / (qB * (1 - qB)) := by
        have : 0 < (qB : ℝ) * (1 - qB) := mul_pos hqB0 (by linarith)
        positivity
      exact (mul_le_mul hM hchi hchi0 (by positivity)).trans (constD hs0 hs1 ht0 ht1 ht3)
    have hbre := bre_event_le νA νB π hlaw0 hA1 hB1 M n
    have hbre' : MathlibExt.InformationTheory.binaryRelativeEntropy
        ⟨(canonicalLaw νA π n).real {h | pullCount 1 h < M}, by simp⟩
        ⟨(canonicalLaw νB π n).real {h | pullCount 1 h < M}, by simp⟩ ≤ ENNReal.ofReal D := by
      refine hbre.trans ?_
      rw [hD, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      gcongr
      exact bre_le_chiSq hqB0 hqB1
    have hPA' : 7 / 8 < (canonicalLaw νA π n).real {h | pullCount 1 h < M} := by
      rw [← hSM]; exact hPA
    have hPB := half_lt_of_bre_le (h := hbre') hPA' hDle
    change 1 / 2 < (canonicalLaw νB π n).real {h | pullCount 1 h < M} at hPB
    rw [← hSM] at hPB
    have hb : ∀ h ∈ S, 3 * t / 256 ≤ R νB h := by
      intro h hh
      have hT1 : (pullCount 1 h : ℝ) < n * t / 2 := hh
      have hlow := lowerB (Γ := s + ε) hn0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hsum h) hT1
        ht1 (le_trans (by positivity) hΔB0)
      rw [hRB]
      exact le_trans (by rw [hΔB]; exact hcB) hlow
    have hE := (mul_le_mul_of_nonneg_left (measureReal_mono fun h hh => hb h hh)
      (by positivity)).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hRB0) hRBint _)
    refine le_trans ?_ (le_max_right _ _)
    have hρ2 : 1 ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
    have hc : 3 / (4096 * (1 + ρ) ^ 2) ≤ 3 / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc 3 / (4096 * (1 + ρ) ^ 2) * t ≤ 3 / 512 * t := mul_le_mul_of_nonneg_right hc ht0.le
      _ = 3 * t / 256 * (1 / 2) := by ring
      _ ≤ 3 * t / 256 * (canonicalLaw νB π n).real S :=
          mul_le_mul_of_nonneg_left hPB.le (by positivity)
      _ ≤ _ := hE

end Cslib.MachineLearning.Bandit
