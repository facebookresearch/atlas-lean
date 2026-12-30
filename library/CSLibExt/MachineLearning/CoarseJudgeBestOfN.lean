/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import MathlibExt.Probability.Distributions.BetaOrderStatistic
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Best of several answers with a judge that has only K levels

For $n, K \ge 1$, a judge grades each of $n$ answers with one of $K$ levels, and best-of-$n$ keeps
an answer of the largest level. The true quality of answer $i$ is $U_i = (J_i + V_i)/K$, where its
level $J_i \in \{0, \dots, K - 1\}$ is uniform and its integrable offset $V_i$ has mean $1/2$; the
levels are independent. For any measurable choice of an answer of the largest level that is
independent of each offset, the chosen answer has mean quality
$1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$. This is at most $1 - 1/(2K)$, the mean of the
largest of $2K - 1$ independent uniform draws on $[0, 1]$, and tends to it as $n$ grows.

* `integral_chosen_quality`: for $n, K \ge 1$, independent uniform levels, integrable offsets of
  mean $1/2$ and a measurable choice of an answer of the largest level, independent of each offset,
  the chosen answer has mean quality $1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$.
* `coarse_le_perfect`: for $K \ge 1$ and every natural $n$, this number is at most $(2K - 1)/(2K)$,
  and it tends to it as $n \to \infty$. At $n = 0$, where there is no answer to choose, it is only a
  number.
* `integral_iSup_uniform`: for $m \ge 1$ independent uniform draws on $[0, 1]$, the mean of the
  largest is $m/(m + 1)$.
* `map_quality_uniform`: for $K \ge 1$, a uniform level and an independent offset uniform on
  $[0, 1]$, the quality $(J + V)/K$ is uniform on $[0, 1]$.

**Reading.** Under these assumptions, with $K = 10$ levels the mean quality of the chosen answer is
at most $19/20$ however many answers are compared, and $19/20$ is the mean of the largest of $19$
independent uniform draws on $[0, 1]$; with $K = 2$ levels and $n = 2$ answers the mean quality is
$5/8$ (tests).
-/

@[expose] public section

namespace Cslib.MachineLearning.CoarseJudge

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


-- a natural number below `K` is the number of `b ∈ [1, K)` with `b ≤` it
private theorem cast_eq_sum_ite {K M : ℕ} (hM : M < K) :
    (M : ℝ) = ∑ b ∈ Ico 1 K, if b ≤ M then (1 : ℝ) else 0 := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have : (Ico 1 K).filter (fun b => b ≤ M) = Icc 1 M := by
    ext b
    simp only [mem_filter, mem_Ico, mem_Icc]
    omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

-- a uniform level lies below `b ≤ K` with probability `b / K`
private theorem real_lt {n K : ℕ} {J : Fin n → Ω → Fin K} (hJ : ∀ i, Measurable (J i))
    (hlaw : ∀ i b, P.real (J i ⁻¹' {b}) = 1 / K) (i : Fin n) {b : ℕ} (hb : b ≤ K) :
    P.real (J i ⁻¹' {x | (x : ℕ) < b}) = b / K := by
  have hS : ({x : Fin K | (x : ℕ) < b} : Set (Fin K)) = ↑(univ.filter fun x : Fin K => x < b) := by
    ext x
    simp
  rw [hS, ← sum_measureReal_preimage_singleton _ fun x _ => hJ i (measurableSet_singleton x)]
  simp only [hlaw, sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hb]
  ring

/-- **For $n, K \ge 1$, independent uniform levels among $K$, integrable offsets of mean $1/2$ and a
measurable choice of an answer of the largest level, independent of each offset, the chosen answer
has mean quality $1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$.** On a probability space, let $n$
answers have levels $J_i \in \{0, \dots, K - 1\}$, measurable and independent, each with
$P(J_i = b) = 1/K$, and integrable offsets $V_i$ of mean $1/2$, and let the quality of answer $i$ be
$(J_i + V_i)/K$. Let the choice $C$ be measurable, of an answer of the largest level, and
independent of each offset $V_i$: this holds for any rule that chooses an answer of the largest
level, independent of the offsets. Then the mean quality of the chosen answer is
$1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$.

Source: derived here. -/
theorem integral_chosen_quality {n K : ℕ} {J : Fin n → Ω → Fin K} {V : Fin n → Ω → ℝ}
    {C : Ω → Fin n} (hJ : ∀ i, Measurable (J i)) (hind : iIndepFun J P)
    (hlaw : ∀ i b, P.real (J i ⁻¹' {b}) = 1 / K) (hV : ∀ i, Integrable (V i) P)
    (hVmean : ∀ i, ∫ ω, V i ω ∂P = 1 / 2) (hC : Measurable C)
    (hCmax : ∀ ω i, J i ω ≤ J (C ω) ω) (hCV : ∀ i, IndepFun C (V i) P) :
    ∫ ω, ((J (C ω) ω : ℕ) + V (C ω) ω) / K ∂P =
      1 - 1 / (2 * K) - (∑ b ∈ Ico 1 K, ((b : ℝ) / K) ^ n) / K := by
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := P)
    simp [Set.univ_eq_empty_iff.2 h] at this
  have hK : 0 < K := Fin.pos (J (C ω₀) ω₀)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set M : Ω → ℕ := fun ω => (J (C ω) ω : ℕ) with hMdef
  -- `b ≤ M` if and only if some level is at least `b`
  have hev : ∀ b : ℕ, {ω | b ≤ M ω} = ⋃ i, J i ⁻¹' {x | b ≤ (x : ℕ)} := fun b => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, hMdef]
    exact ⟨fun h => ⟨C ω, h⟩, fun ⟨i, h⟩ => h.trans (Fin.le_iff_val_le_val.1 (hCmax ω i))⟩
  have hmeas : ∀ b : ℕ, MeasurableSet {ω | b ≤ M ω} := fun b => by
    rw [hev]
    exact MeasurableSet.iUnion fun i => hJ i (Set.toFinite _).measurableSet
  -- the largest level reaches `b` with probability `1 - (b / K) ^ n`
  have hprob : ∀ b ∈ Ico 1 K, P.real {ω | b ≤ M ω} = 1 - ((b : ℝ) / K) ^ n := fun b hb => by
    have hcompl : {ω | b ≤ M ω}ᶜ = ⋂ i ∈ (univ : Finset (Fin n)), J i ⁻¹' {x | (x : ℕ) < b} := by
      rw [hev]
      ext ω
      simp
    have h1 : P.real {ω | b ≤ M ω}ᶜ = ((b : ℝ) / K) ^ n := by
      rw [hcompl, measureReal_def,
        hind.measure_inter_preimage_eq_mul _ fun i _ => (Set.toFinite _).measurableSet,
        ENNReal.toReal_prod]
      simp only [← measureReal_def, real_lt hJ hlaw _ (mem_Ico.1 hb).2.le, prod_const, card_univ,
        Fintype.card_fin]
    rw [measureReal_compl (hmeas b), probReal_univ] at h1
    linarith
  have hMsum : ∀ ω, (M ω : ℝ) = ∑ b ∈ Ico 1 K, {ω | b ≤ M ω}.indicator 1 ω := fun ω => by
    rw [cast_eq_sum_ite (J (C ω) ω).isLt]
    refine sum_congr rfl fun b _ => ?_
    simp [Set.indicator_apply, hMdef]
  have hMint : ∫ ω, (M ω : ℝ) ∂P = ∑ b ∈ Ico 1 K, (1 - ((b : ℝ) / K) ^ n) := by
    simp only [hMsum]
    rw [integral_finsetSum _ fun b _ =>
      Integrable.indicator (f := (1 : Ω → ℝ)) (integrable_const _) (hmeas b)]
    exact sum_congr rfl fun b hb => by rw [integral_indicator_one (hmeas b), hprob b hb]
  -- the offset of the chosen answer has mean `1 / 2`
  have hVsum : ∀ ω, V (C ω) ω = ∑ j, (if C ω = j then (1 : ℝ) else 0) * V j ω := fun ω => by
    simp [ite_mul]
  have hind1 : ∀ j, Measurable fun ω => if C ω = j then (1 : ℝ) else 0 := fun j =>
    (measurable_of_finite fun c : Fin n => if c = j then (1 : ℝ) else 0).comp hC
  have hterm : ∀ j, Integrable (fun ω => (if C ω = j then (1 : ℝ) else 0) * V j ω) P := fun j =>
    (hV j).bdd_mul (hind1 j).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun ω => by split_ifs <;> simp)
  have hVint : ∫ ω, V (C ω) ω ∂P = 1 / 2 := by
    simp only [hVsum]
    rw [integral_finsetSum _ fun j _ => hterm j]
    have hj : ∀ j, ∫ ω, (if C ω = j then (1 : ℝ) else 0) * V j ω ∂P =
        P.real (C ⁻¹' {j}) * (1 / 2) := fun j => by
      have hindep : IndepFun (fun ω => if C ω = j then (1 : ℝ) else 0) (V j) P :=
        (hCV j).comp (measurable_of_finite fun c : Fin n => if c = j then (1 : ℝ) else 0)
          measurable_id
      rw [hindep.integral_fun_mul_eq_mul_integral (hind1 j).aestronglyMeasurable
        (hV j).aestronglyMeasurable, hVmean]
      congr 1
      have : (fun ω => if C ω = j then (1 : ℝ) else 0) = (C ⁻¹' {j}).indicator 1 := by
        funext ω
        by_cases h : C ω = j <;> simp [h]
      rw [this, integral_indicator_one (hC (measurableSet_singleton j))]
    simp only [hj, ← sum_mul]
    rw [sum_measureReal_preimage_singleton _ fun j _ => hC (measurableSet_singleton j)]
    simp
  have hMi : Integrable (fun ω => (M ω : ℝ)) P := by
    simp only [hMsum]
    exact integrable_finsetSum _ fun b _ =>
      Integrable.indicator (f := (1 : Ω → ℝ)) (integrable_const _) (hmeas b)
  have hVC : Integrable (fun ω => V (C ω) ω) P := by
    simp only [hVsum]
    exact integrable_finsetSum _ fun j _ => hterm j
  rw [integral_div, integral_add hMi hVC, hMint, hVint, sum_sub_distrib, sum_const,
    Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hK]
  field_simp
  ring

-- the last order statistic is the largest value
private theorem orderStatistic_last {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    MathlibExt.Probability.Statistics.Measurement.orderStatistic x ⟨m - 1, by omega⟩ =
      ⨆ i, x i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold MathlibExt.Probability.Statistics.Measurement.orderStatistic
  refine le_antisymm (le_ciSup (Finite.bddAbove_range x) _) (ciSup_le fun j => ?_)
  have hmono := Tuple.monotone_sort x
  have hj : (Tuple.sort x).symm j ≤ ⟨m - 1, by omega⟩ :=
    Fin.le_iff_val_le_val.2 (by have := ((Tuple.sort x).symm j).isLt; simp only; omega)
  have := hmono hj
  simpa using this

omit [IsProbabilityMeasure P] in
/-- **For $m \ge 1$ independent uniform draws on $[0, 1]$, the mean of the largest is $m/(m + 1)$.**
On a measure space, let $X_1, \dots, X_m$, $m \ge 1$, be measurable, independent, each with the
uniform law on $[0, 1]$. Then the mean of $\max_i X_i$ is $m/(m + 1)$.

Source: derived here, from the beta law $\mathrm{Beta}(m, 1)$ of the largest of $m$
independent uniform draws and from the mean $m/(m + 1)$ of that law. -/
theorem integral_iSup_uniform {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ⨆ i, X i ω ∂P = m / (m + 1) := by
  have hlast := hasLaw_orderStatistic_betaMeasure hX hind hlaw ⟨m - 1, by omega⟩
  have hfun : (fun ω => ⨆ i, X i ω) = fun ω =>
      MathlibExt.Probability.Statistics.Measurement.orderStatistic (fun j => X j ω)
        ⟨m - 1, by omega⟩ := funext fun ω => (orderStatistic_last hm _).symm
  have ha : ((m - 1 : ℕ) : ℝ) + 1 = m := by
    rw [Nat.cast_sub hm]; ring
  have hb : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hm]; ring
  rw [hfun]
  have h := hlast.integral_eq
  simp only [ha, hb] at h
  exact h.trans (integral_id_betaMeasure (by exact_mod_cast hm) one_pos)

/-- **For $K \ge 1$, the number $1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$ is at most
$(2K - 1)/(2K)$ for every natural $n$ and tends to it as $n$ grows.** For $n \ge 1$ this number is
the mean quality of the chosen answer of best-of-$n$ with a judge of $K$ levels, for independent
uniform levels, integrable offsets of mean $1/2$ and a measurable choice of an answer of the largest
level that is independent of each offset; at $n = 0$ there is no answer to choose. The bound
$(2K - 1)/(2K) = (2K - 1)/((2K - 1) + 1)$ is the mean of the largest of $2K - 1$ independent uniform
draws on $[0, 1]$.

Source: derived here. -/
theorem coarse_le_perfect (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    1 - 1 / (2 * K) - (∑ b ∈ Ico 1 K, ((b : ℝ) / K) ^ n) / K ≤
      ((2 * K - 1 : ℕ) : ℝ) / ((2 * K - 1 : ℕ) + 1) ∧
    Tendsto (fun n : ℕ => 1 - 1 / (2 * K) - (∑ b ∈ Ico 1 K, ((b : ℝ) / K) ^ n) / K) atTop
      (𝓝 (((2 * K - 1 : ℕ) : ℝ) / ((2 * K - 1 : ℕ) + 1))) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hval : ((2 * K - 1 : ℕ) : ℝ) / ((2 * K - 1 : ℕ) + 1) = 1 - 1 / (2 * K) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [hval]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ (∑ b ∈ Ico 1 K, ((b : ℝ) / K) ^ n) / K :=
      div_nonneg (sum_nonneg fun b _ => by positivity) hKr.le
    linarith
  · have hlim : Tendsto (fun n : ℕ => ∑ b ∈ Ico 1 K, ((b : ℝ) / K) ^ n) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ b ∈ Ico 1 K, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun b hb => tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) ?_
      rw [div_lt_one hKr]
      exact_mod_cast (mem_Ico.1 hb).2
    have := ((tendsto_const_nhds (x := 1 - 1 / (2 * (K : ℝ)))).sub (hlim.div_const (K : ℝ)))
    simpa using this

-- the clamped ramps of the `K` levels add up to the clamped ramp of the interval `[0, K]`
private theorem sum_clamp (y : ℝ) (K : ℕ) :
    ∑ b ∈ range K, max 0 (min (y - b) 1) = max 0 (min y K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    rcases le_or_gt y K with h | h
    · have h1 : max 0 (min (y - K) 1) = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      rw [h1, add_zero, min_eq_left h, min_eq_left (by linarith : y ≤ (K : ℝ) + 1)]
    · have h1 : max 0 (min (y - K) 1) = min (y - K) 1 :=
        max_eq_right (le_min (by linarith) zero_le_one)
      have h2 : max 0 (min y ((K : ℝ) + 1)) = min y (K + 1) :=
        max_eq_right (le_min (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) (by positivity))
      rw [h1, h2, min_eq_right h.le, max_eq_right (Nat.cast_nonneg K), ← min_add_add_left]
      ring_nf

-- the uniform law on `[0, 1]` gives `(-∞, c]` the mass `max 0 (min c 1)`
private theorem real_Iic_uniform (c : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic c) = max 0 (min c 1) := by
  rw [measureReal_restrict_apply measurableSet_Iic,
    show Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min c 1) by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto,
    Real.volume_real_Icc, sub_zero, max_comm]

/-- **For $K \ge 1$, a uniform level among $K$ and an independent offset uniform on $[0, 1]$, the
quality $(J + V)/K$ is uniform on $[0, 1]$.** On a probability space, let
$J \in \{0, \dots, K - 1\}$ be measurable with $P(J = b) = 1/K$ for every $b$, and $V$ measurable
with the uniform law on $[0, 1]$, independent of $J$. Then $(J + V)/K$ has the uniform law on
$[0, 1]$.

Source: derived here. -/
theorem map_quality_uniform {K : ℕ} (hK : 1 ≤ K) {J : Ω → Fin K} {V : Ω → ℝ}
    (hJ : Measurable J) (hV : Measurable V) (hJV : IndepFun J V P)
    (hJlaw : ∀ b, P.real (J ⁻¹' {b}) = 1 / K) (hVlaw : P.map V = volume.restrict (Set.Icc 0 1)) :
    P.map (fun ω => ((J ω : ℕ) + V ω) / K) = volume.restrict (Set.Icc 0 1) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hf : Measurable fun ω => ((J ω : ℕ) + V ω) / (K : ℝ) :=
    (((measurable_of_finite fun b : Fin K => ((b : ℕ) : ℝ)).comp hJ).add hV).div_const _
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, real_Iic_uniform,
    map_measureReal_apply hf measurableSet_Iic]
  congr 1
  have hset : (fun ω => ((J ω : ℕ) + V ω) / (K : ℝ)) ⁻¹' Set.Iic x =
      ⋃ b ∈ (univ : Finset (Fin K)), J ⁻¹' {b} ∩ V ⁻¹' Set.Iic (K * x - (b : ℕ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff, mem_univ, exists_true_left, div_le_iff₀ hKr]
    exact ⟨fun h => ⟨J ω, rfl, by linarith⟩, fun ⟨b, hb, h⟩ => by rw [← hb] at h; linarith⟩
  have hterm : ∀ b : Fin K, P.real (J ⁻¹' {b} ∩ V ⁻¹' Set.Iic (K * x - (b : ℕ))) =
      1 / K * max 0 (min (K * x - (b : ℕ)) 1) := fun b => by
    rw [measureReal_def, hJV.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton b)
      measurableSet_Iic, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hJlaw,
      ← map_measureReal_apply hV measurableSet_Iic, hVlaw, real_Iic_uniform]
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin K)))
      fun b => J ⁻¹' {b} ∩ V ⁻¹' Set.Iic (K * x - (b : ℕ)) := by
    intro b _ c _ hbc
    refine Set.disjoint_left.2 fun ω h1 h2 => hbc ?_
    have e1 : J ω = b := h1.1
    have e2 : J ω = c := h2.1
    rw [← e1, ← e2]
  rw [hset, measureReal_biUnion_finset hdisj fun b _ => (hJ (measurableSet_singleton b)).inter
      (hV measurableSet_Iic)]
  simp only [hterm, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b => max 0 (min (K * x - b) 1)), sum_clamp]
  have hmin : min ((K : ℝ) * x) K = K * min x 1 := by
    rw [mul_min_of_nonneg _ _ hKr.le, mul_one]
  have hmax : max (0 : ℝ) (K * min x 1) = K * max 0 (min x 1) := by
    rw [mul_max_of_nonneg _ _ hKr.le, mul_zero]
  rw [hmin, hmax]
  field_simp

end Cslib.MachineLearning.CoarseJudge
