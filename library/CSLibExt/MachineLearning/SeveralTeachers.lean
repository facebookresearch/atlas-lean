/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
public import Mathlib.Analysis.MeanInequalities

/-!
# Several teachers and the two relative entropies

A student distribution $\rho$ on a finite set of answers is compared with several teacher
distributions $\pi_1, \dots, \pi_K$ with weights $w_i \ge 0$, $\sum_i w_i = 1$, through the weighted
relative entropies. The divergence can be taken from the student, $\sum_i w_i \mathrm{KL}(\rho
\parallel \pi_i)$, or from the teachers, $\sum_i w_i \mathrm{KL}(\pi_i \parallel \rho)$. This module
describes the minimizers of the two objectives.

* **From the student.** When $Z = \sum_y \prod_i \pi_i(y)^{w_i} > 0$, the objective is
  $\mathrm{KL}(\rho \parallel G) - \log Z$, where $G$ is the normalized weighted geometric mean
  $\prod_i \pi_i^{w_i} / Z$; its unique minimizer is $G$.
* **From the teachers.** The objective is $\mathrm{KL}(M \parallel \rho)$ plus a constant, where
  $M = \sum_i w_i \pi_i$ is the mixture; its unique minimizer is $M$.
* **How the two can differ.** When $Z > 0$, $G$ gives probability $0$ to an answer that one teacher
  of positive weight never gives, while $M$ keeps at least $w_i \pi_i$.
* **With a reward.** When $Z > 0$, maximizing the expected reward minus $\beta > 0$ times the
  divergence from the student has the same maximizer as with the single reference $G$: it is $G$
  tilted by $e^{r/\beta}$.

## Statements

* `several_teachers_student_divergence`: the divergence from the student.
* `several_teachers_teacher_divergence`: the divergence from the teachers.
* `several_teachers_reward`: the divergence from the student with a reward.

## Implementation notes

* **Student.** Assume $Z > 0$ and omit teachers of zero weight from the sums and products. For an
  answer charged by the student and every remaining teacher, $\sum_i w_i \log(\rho/\pi_i) =
  \log(\rho/G) - \log Z$, since $\log \prod_i \pi_i^{w_i} = \sum_i w_i \log \pi_i$. If the student
  charges an answer that a remaining teacher never gives, both the weighted divergence and
  $\mathrm{KL}(\rho \parallel G)$ are infinite. $Z \le 1$ is the inequality between the weighted
  geometric and arithmetic means.
* **Teachers.** When $\rho$ charges every answer charged by $M$, for each teacher of positive weight
  and each answer it charges, $\log(\pi_i/\rho) = \log(\pi_i/M) + \log(M/\rho)$. Averaging the
  contributions involving $\log(M/\rho)$ gives $\mathrm{KL}(M \parallel \rho)$. Otherwise both sides
  of the divergence identity are infinite.
* **Reward.** By the identity for the student, the objective is the objective with the single
  reference $G$ minus $\beta(-\log Z)$, whose maximizer is the tilted policy.

## References

* G. Hinton, O. Vinyals and J. Dean, *Distilling the Knowledge in a Neural Network*, 2015, Section
  5.4, p. 7 (not read; unverified).
* C. Genest and J. V. Zidek, *Combining Probability Distributions: A Critique and an Annotated
  Bibliography*, Statistical Science 1(1), 1986 (not read; unverified).
* A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, *Clustering with Bregman Divergences*, Journal
  of Machine Learning Research 6, 2005 (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition, 2024 (not
  read; unverified): Theorem 4.1, (4.2), p. 67, Corollary 4.2, (4.5), p. 68, and Part I, Exercise
  I.45(c), (I.14), p. 184.
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified).
-/

@[expose] public section

open MeasureTheory InformationTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.SeveralTeachers

variable {ι Y : Type*} [Fintype ι] [Fintype Y]

/-! ### The geometric and the arithmetic means of the teachers -/

/-- **Unnormalized weighted geometric mean of distributions.** For a finite set $I$ of indices with
weights $w_i \ge 0$ summing to $1$, distributions $\pi_i$, $i \in I$, on a set of answers and an
answer $y$, $g(y) = \prod_{i \in I} \pi_i(y)^{w_i}$, with $0^0 = 1$.

Source: introduced here. -/
noncomputable def geometricWeight (w : PMF ι) (π : ι → PMF Y) (y : Y) : ℝ :=
  ∏ i, (π i y).toReal ^ (w i).toReal

/-- **Normalizing constant of the weighted geometric mean of distributions.** For a finite set $I$
of indices with weights $w_i \ge 0$ summing to $1$ and distributions $\pi_i$, $i \in I$, on a finite
set $Y$ of answers, $Z = \sum_{y \in Y} \prod_{i \in I} \pi_i(y)^{w_i}$, with $0^0 = 1$.

Source: introduced here. -/
noncomputable def geometricNormalizer (w : PMF ι) (π : ι → PMF Y) : ℝ :=
  ∑ y, geometricWeight w π y

omit [Fintype Y] in
-- The geometric weights are nonnegative.
private theorem geometricWeight_nonneg (w : PMF ι) (π : ι → PMF Y) (y : Y) :
    0 ≤ geometricWeight w π y :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _

-- The weights of a distribution, as real numbers, add up to `1`.
private theorem sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

-- A weight is `0` as a real number exactly when it is `0`.
private theorem toReal_eq_zero_iff {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ p a = 0 := by
  rw [ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (p.apply_ne_top a), Or.inl⟩

omit [Fintype Y] in
-- The geometric weight vanishes at `y` exactly when a teacher of positive weight gives `y`
-- probability `0`.
private theorem geometricWeight_eq_zero_iff (w : PMF ι) (π : ι → PMF Y) (y : Y) :
    geometricWeight w π y = 0 ↔ ∃ i, w i ≠ 0 ∧ π i y = 0 := by
  rw [geometricWeight, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun i ↦ ?_
  rw [Real.rpow_eq_zero_iff_of_nonneg ENNReal.toReal_nonneg, toReal_eq_zero_iff,
    Ne, toReal_eq_zero_iff]
  exact and_comm

/-- **Normalized weighted geometric mean of distributions when the normalizer is positive, and the
mixture otherwise.** For a finite set $I$ of indices with weights $w_i \ge 0$ summing to $1$ and
distributions $\pi_i$, $i \in I$, on a finite set $Y$ of answers, let $g(y) = \prod_i
\pi_i(y)^{w_i}$, with $0^0 = 1$, and $Z = \sum_y g(y)$. If $Z > 0$, this is the distribution $G(y) =
g(y) / Z$; if $Z = 0$, it is the mixture $\sum_i w_i \pi_i$.

Source: for $Z > 0$, the normalized weighted geometric mean of distributions is the logarithmic
opinion pool; see C. Genest and J. V. Zidek, *Combining Probability Distributions: A Critique and an
Annotated Bibliography*, Statistical Science 1(1), 1986 (not read; unverified). The choice of the
mixture when $Z = 0$ is introduced here. -/
noncomputable def geometricTeacher (w : PMF ι) (π : ι → PMF Y) : PMF Y :=
  if hZ : 0 < geometricNormalizer w π then
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (geometricWeight w π y / geometricNormalizer w π)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        div_nonneg (geometricWeight_nonneg w π y) hZ.le, ← Finset.sum_div]
      change ENNReal.ofReal (geometricNormalizer w π / geometricNormalizer w π) = 1
      rw [div_self hZ.ne', ENNReal.ofReal_one])
  else w.bind π

-- The values of the geometric teacher.
private theorem geometricTeacher_toReal (w : PMF ι) (π : ι → PMF Y)
    (hZ : 0 < geometricNormalizer w π) (y : Y) :
    (geometricTeacher w π y).toReal = geometricWeight w π y / geometricNormalizer w π := by
  simp only [geometricTeacher, hZ, ↓reduceDIte]
  rw [PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (geometricWeight_nonneg w π y) hZ.le)]

-- The geometric teacher gives `y` probability `0` exactly when a teacher of positive weight does.
private theorem geometricTeacher_eq_zero_iff (w : PMF ι) (π : ι → PMF Y)
    (hZ : 0 < geometricNormalizer w π) (y : Y) :
    geometricTeacher w π y = 0 ↔ ∃ i, w i ≠ 0 ∧ π i y = 0 := by
  rw [← toReal_eq_zero_iff, geometricTeacher_toReal w π hZ, div_eq_zero_iff,
    or_iff_left hZ.ne', geometricWeight_eq_zero_iff]

omit [Fintype ι] [Fintype Y] in
-- Some teacher has positive weight.
private theorem exists_weight_ne_zero (w : PMF ι) : ∃ i, w i ≠ 0 := by
  by_contra h
  push Not at h
  have := w.tsum_coe
  simp [h] at this

-- `Z ≤ 1`: the geometric mean is at most the arithmetic mean.
private theorem geometricNormalizer_le_one (w : PMF ι) (π : ι → PMF Y) :
    geometricNormalizer w π ≤ 1 := by
  calc geometricNormalizer w π ≤ ∑ y, ∑ i, (w i).toReal * (π i y).toReal :=
        Finset.sum_le_sum fun y _ ↦ Real.geom_mean_le_arith_mean_weighted _ _ _
          (fun i _ ↦ ENNReal.toReal_nonneg) (sum_toReal w) fun i _ ↦ ENNReal.toReal_nonneg
    _ = 1 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, sum_toReal, mul_one]

/-! ### Relative entropies -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Fintype Y] in
-- Absolute continuity of the measures of two distributions, pointwise.
private theorem ac_iff {p q : PMF Y} :
    p.toMeasure ≪ q.toMeasure ↔ ∀ y, q y = 0 → p y = 0 := by
  rw [PMF.toMeasure_absolutelyContinuous_iff]
  refine ⟨fun h y hq ↦ ?_, fun h y hy ↦ ?_⟩
  · by_contra hp
    exact (PMF.mem_support_iff _ _).1 (h ((PMF.mem_support_iff _ _).2 hp)) hq
  · exact (PMF.mem_support_iff _ _).2 fun hq ↦ (PMF.mem_support_iff _ _).1 hy (h y hq)

omit [Fintype Y] in
-- The divergence between two distributions is finite when the first charges only what the
-- second charges.
private theorem klDiv_ne_top_of [Finite Y] {p q : PMF Y} (h : ∀ y, q y = 0 → p y = 0) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
  klDiv_ne_top (ac_iff.2 h) Integrable.of_finite

omit [Fintype Y] in
-- The divergence is infinite when the first distribution charges a point that the second does
-- not.
private theorem klDiv_eq_top_of {p q : PMF Y} {y : Y} (hq : q y = 0) (hp : p y ≠ 0) :
    klDiv p.toMeasure q.toMeasure = ⊤ :=
  klDiv_of_not_ac fun h ↦ hp (ac_iff.1 h y hq)

omit [Fintype Y] in
-- The divergence vanishes only between equal distributions.
private theorem eq_of_klDiv_eq_zero {p q : PMF Y} (h : klDiv p.toMeasure q.toMeasure = 0) :
    p = q :=
  PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h)

omit [Fintype Y] in
-- A weighted divergence as the image of a real number.
private theorem mul_klDiv_eq_ofReal [Finite Y] {p q : PMF Y} (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (h : a ≠ 0 → ∀ y, q y = 0 → p y = 0) :
    a * klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (a.toReal * (klDiv p.toMeasure q.toMeasure).toReal) := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal (klDiv_ne_top_of (h h0))]

-- `a + b = b` with `b` finite forces `a = 0`.
private theorem eq_zero_of_add_eq {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a + b = b) : a = 0 := by
  have : a + b = 0 + b := by rw [zero_add]; exact h
  exact (ENNReal.add_left_inj hb).1 this

/-! ### The divergence from the student -/

-- The real identity: when the student charges only answers that every teacher of positive
-- weight gives, `Σ_i w_i KL(ρ ‖ π_i) = KL(ρ ‖ G) - log Z`.
private theorem student_real (w : PMF ι) (π : ι → PMF Y) (hZ : 0 < geometricNormalizer w π)
    (ρ : PMF Y) (hac : ∀ y, ρ y ≠ 0 → ∀ i, w i ≠ 0 → π i y ≠ 0) :
    ∑ i, (w i).toReal * (klDiv ρ.toMeasure (π i).toMeasure).toReal =
      (klDiv ρ.toMeasure (geometricTeacher w π).toMeasure).toReal -
        Real.log (geometricNormalizer w π) := by
  set Z := geometricNormalizer w π with hZdef
  have hacG : ∀ y, geometricTeacher w π y = 0 → ρ y = 0 := by
    intro y hG
    obtain ⟨i, hi, hπ⟩ := (geometricTeacher_eq_zero_iff w π hZ y).1 hG
    by_contra hρ
    exact hac y hρ i hi hπ
  rw [toReal_klDiv_toMeasure hacG]
  -- each teacher of positive weight
  have hterm : ∀ i, (w i).toReal * (klDiv ρ.toMeasure (π i).toMeasure).toReal =
      (w i).toReal * ∑ y, (ρ y).toReal * Real.log ((ρ y).toReal / (π i y).toReal) := by
    intro i
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    · rw [toReal_klDiv_toMeasure fun y hπ ↦ by
        by_contra hρ
        exact hac y hρ i h0 hπ]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  -- each answer
  have hy : ∀ y, ∑ i, (w i).toReal * ((ρ y).toReal * Real.log ((ρ y).toReal / (π i y).toReal)) =
      (ρ y).toReal * Real.log ((ρ y).toReal / (geometricTeacher w π y).toReal) -
        (ρ y).toReal * Real.log Z := by
    intro y
    rcases eq_or_ne (ρ y) 0 with h0 | h0
    · simp [h0]
    have hr : 0 < (ρ y).toReal := ENNReal.toReal_pos h0 (ρ.apply_ne_top y)
    have hpos : ∀ i, w i ≠ 0 → 0 < (π i y).toReal := fun i hi ↦
      ENNReal.toReal_pos (hac y h0 i hi) ((π i).apply_ne_top y)
    have hfac : ∀ i, 0 < (π i y).toReal ^ (w i).toReal := by
      intro i
      rcases eq_or_ne (w i) 0 with hi | hi
      · simp [hi]
      · exact Real.rpow_pos_of_pos (hpos i hi) _
    have hg : 0 < geometricWeight w π y := Finset.prod_pos fun i _ ↦ hfac i
    have hlogg : Real.log (geometricWeight w π y) =
        ∑ i, (w i).toReal * Real.log (π i y).toReal := by
      rw [geometricWeight, Real.log_prod fun i _ ↦ (hfac i).ne']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_ne (w i) 0 with hi | hi
      · simp [hi]
      · exact Real.log_rpow (hpos i hi) _
    have hsplit : ∀ i, (w i).toReal * ((ρ y).toReal * Real.log ((ρ y).toReal / (π i y).toReal)) =
        (ρ y).toReal * ((w i).toReal * Real.log (ρ y).toReal) -
          (ρ y).toReal * ((w i).toReal * Real.log (π i y).toReal) := by
      intro i
      rcases eq_or_ne (w i) 0 with hi | hi
      · simp [hi]
      · rw [Real.log_div hr.ne' (hpos i hi).ne']
        ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul, ← hlogg,
      geometricTeacher_toReal w π hZ, Real.log_div hr.ne' (div_pos hg hZ).ne',
      Real.log_div hg.ne' hZ.ne']
    ring
  rw [Finset.sum_congr rfl fun y _ ↦ hy y, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
    one_mul]

-- The identity `Σ_i w_i KL(ρ ‖ π_i) = KL(ρ ‖ G) - log Z` in `[0, ∞]`, for every student.
private theorem student_identity (w : PMF ι) (π : ι → PMF Y) (hZ : 0 < geometricNormalizer w π)
    (ρ : PMF Y) :
    ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure =
      klDiv ρ.toMeasure (geometricTeacher w π).toMeasure +
        ENNReal.ofReal (-Real.log (geometricNormalizer w π)) := by
  have hc : 0 ≤ -Real.log (geometricNormalizer w π) :=
    neg_nonneg.2 (Real.log_nonpos hZ.le (geometricNormalizer_le_one w π))
  by_cases hac : ∀ y, ρ y ≠ 0 → ∀ i, w i ≠ 0 → π i y ≠ 0
  · have hacG : ∀ y, geometricTeacher w π y = 0 → ρ y = 0 := by
      intro y hG
      obtain ⟨i, hi, hπ⟩ := (geometricTeacher_eq_zero_iff w π hZ y).1 hG
      by_contra hρ
      exact hac y hρ i hi hπ
    have hL : ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure =
        ENNReal.ofReal (∑ i, (w i).toReal * (klDiv ρ.toMeasure (π i).toMeasure).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun i _ ↦ mul_klDiv_eq_ofReal _ (w.apply_ne_top i) ?_
      intro hi y hπ
      by_contra hρ
      exact hac y hρ i hi hπ
    rw [hL, student_real w π hZ ρ hac, sub_eq_add_neg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hc, ENNReal.ofReal_toReal (klDiv_ne_top_of hacG)]
  · push Not at hac
    obtain ⟨y, hρ, j, hj, hπ⟩ := hac
    have hL : ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = w j * klDiv ρ.toMeasure (π j).toMeasure := by
            rw [klDiv_eq_top_of hπ hρ, ENNReal.mul_top hj]
        _ ≤ _ := Finset.single_le_sum (f := fun i ↦ w i * klDiv ρ.toMeasure (π i).toMeasure)
            (fun i _ ↦ zero_le) (Finset.mem_univ j)
    rw [hL, klDiv_eq_top_of ((geometricTeacher_eq_zero_iff w π hZ y).2 ⟨j, hj, hπ⟩) hρ,
      top_add]

/-! ### The divergence from the teachers -/

omit [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The mixture gives `y` the probability `Σ_i w_i π_i(y)`.
private theorem bind_apply_eq (w : PMF ι) (π : ι → PMF Y) (y : Y) :
    w.bind π y = ∑ i, w i * π i y := by
  rw [PMF.bind_apply, tsum_fintype]

omit [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The values of the mixture, as real numbers.
private theorem bind_toReal (w : PMF ι) (π : ι → PMF Y) (y : Y) :
    (w.bind π y).toReal = ∑ i, (w i).toReal * (π i y).toReal := by
  rw [bind_apply_eq, ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (w.apply_ne_top i)
    ((π i).apply_ne_top y)]
  simp only [ENNReal.toReal_mul]

omit [Fintype ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The mixture gives `y` at least `w_i π_i(y)`.
private theorem mul_le_bind (w : PMF ι) (π : ι → PMF Y) (i : ι) (y : Y) :
    w i * π i y ≤ w.bind π y := by
  rw [PMF.bind_apply]
  exact le_tsum (fun i ↦ w i * π i y) i

omit [Fintype ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- A teacher of positive weight charges only what the mixture charges.
private theorem eq_zero_of_bind_eq_zero (w : PMF ι) (π : ι → PMF Y) {i : ι} (hi : w i ≠ 0)
    {y : Y} (h : w.bind π y = 0) : π i y = 0 := by
  have := mul_le_bind w π i y
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at this
  exact this.resolve_left hi

omit [Fintype Y] in
-- The real identity: when the mixture charges only answers that `ρ` charges,
-- `Σ_i w_i KL(π_i ‖ ρ) = KL(M ‖ ρ) + Σ_i w_i KL(π_i ‖ M)`.
private theorem teacher_real [Finite Y] (w : PMF ι) (π : ι → PMF Y) (ρ : PMF Y)
    (hac : ∀ y, ρ y = 0 → w.bind π y = 0) :
    ∑ i, (w i).toReal * (klDiv (π i).toMeasure ρ.toMeasure).toReal =
      (klDiv (w.bind π).toMeasure ρ.toMeasure).toReal +
        ∑ i, (w i).toReal * (klDiv (π i).toMeasure (w.bind π).toMeasure).toReal := by
  have := Fintype.ofFinite Y
  rw [toReal_klDiv_toMeasure hac]
  have hterm : ∀ i, (w i).toReal * (klDiv (π i).toMeasure ρ.toMeasure).toReal =
      ∑ y, (w i).toReal * ((π i y).toReal * Real.log ((π i y).toReal / (ρ y).toReal)) := by
    intro i
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    · rw [toReal_klDiv_toMeasure fun y hρ ↦ eq_zero_of_bind_eq_zero w π h0 (hac y hρ),
        Finset.mul_sum]
  have hterm' : ∀ i, (w i).toReal * (klDiv (π i).toMeasure (w.bind π).toMeasure).toReal =
      ∑ y, (w i).toReal * ((π i y).toReal * Real.log ((π i y).toReal / (w.bind π y).toReal)) := by
    intro i
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    · rw [toReal_klDiv_toMeasure fun y h ↦ eq_zero_of_bind_eq_zero w π h0 h, Finset.mul_sum]
  have hpt : ∀ i y, (w i).toReal * ((π i y).toReal * Real.log ((π i y).toReal / (ρ y).toReal)) =
      (w i).toReal * ((π i y).toReal * Real.log ((π i y).toReal / (w.bind π y).toReal)) +
        (w i).toReal * (π i y).toReal * Real.log ((w.bind π y).toReal / (ρ y).toReal) := by
    intro i y
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (π i y) 0 with h1 | h1
    · simp [h1]
    have hM : w.bind π y ≠ 0 := fun h ↦ h1 (eq_zero_of_bind_eq_zero w π h0 h)
    have hρ : ρ y ≠ 0 := fun h ↦ hM (hac y h)
    have ha := ENNReal.toReal_pos h1 ((π i).apply_ne_top y)
    have hm := ENNReal.toReal_pos hM ((w.bind π).apply_ne_top y)
    have hr := ENNReal.toReal_pos hρ (ρ.apply_ne_top y)
    rw [Real.log_div ha.ne' hr.ne', Real.log_div ha.ne' hm.ne', Real.log_div hm.ne' hr.ne']
    ring
  simp only [hterm, hterm', hpt, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, bind_toReal]

-- The identity `Σ_i w_i KL(π_i ‖ ρ) = KL(M ‖ ρ) + Σ_i w_i KL(π_i ‖ M)` in `[0, ∞]`, for every
-- student.
omit [Fintype Y] in
private theorem teacher_identity [Finite Y] (w : PMF ι) (π : ι → PMF Y) (ρ : PMF Y) :
    ∑ i, w i * klDiv (π i).toMeasure ρ.toMeasure =
      klDiv (w.bind π).toMeasure ρ.toMeasure +
        ∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure := by
  have hR : ∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure =
      ENNReal.ofReal (∑ i, (w i).toReal * (klDiv (π i).toMeasure (w.bind π).toMeasure).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ ↦ mul_klDiv_eq_ofReal _ (w.apply_ne_top i)
      fun hi y h ↦ eq_zero_of_bind_eq_zero w π hi h
  by_cases hac : ∀ y, ρ y = 0 → w.bind π y = 0
  · have hL : ∑ i, w i * klDiv (π i).toMeasure ρ.toMeasure =
        ENNReal.ofReal (∑ i, (w i).toReal * (klDiv (π i).toMeasure ρ.toMeasure).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ ↦ mul_klDiv_eq_ofReal _ (w.apply_ne_top i)
        fun hi y h ↦ eq_zero_of_bind_eq_zero w π hi (hac y h)
    rw [hL, hR, teacher_real w π ρ hac, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (klDiv_ne_top_of hac)]
  · push Not at hac
    obtain ⟨y, hρ, hM⟩ := hac
    rw [bind_apply_eq] at hM
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
    have hwj : w j ≠ 0 := left_ne_zero_of_mul hj
    have hπj : π j y ≠ 0 := right_ne_zero_of_mul hj
    have hL : ∑ i, w i * klDiv (π i).toMeasure ρ.toMeasure = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = w j * klDiv (π j).toMeasure ρ.toMeasure := by
            rw [klDiv_eq_top_of hρ hπj, ENNReal.mul_top hwj]
        _ ≤ _ := Finset.single_le_sum (f := fun i ↦ w i * klDiv (π i).toMeasure ρ.toMeasure)
            (fun i _ ↦ zero_le) (Finset.mem_univ j)
    have hMy : w.bind π y ≠ 0 := by
      rw [bind_apply_eq]
      exact fun h ↦ hj ((Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ j))
    rw [hL, klDiv_eq_top_of hρ hMy, top_add]

/-! ### A reward -/

/-- **Reward objective with several teachers.** For a finite set $I$ of indices with weights $w_i
\ge 0$ summing to $1$, distributions $\pi_i$, $i \in I$, and $\rho$ on a finite set $Y$ of answers,
a reward $r : Y \to \mathbb R$ and a real $\beta$, $J(\rho) = \sum_y \rho(y) r(y) - \beta \sum_i w_i
\mathrm{KL}(\rho \parallel \pi_i)$ in the extended reals. Here $\mathrm{KL}(\rho \parallel \pi_i)
\in [0, \infty]$ is infinite when $\rho$ charges an answer that $\pi_i$ does not, $0 \cdot \infty =
0$, and $\beta \cdot \infty$ is $\infty$ for $\beta > 0$ and $-\infty$ for $\beta < 0$.

Source: introduced here. -/
noncomputable def teachersObjective (w : PMF ι) (π : ι → PMF Y) (r : Y → ℝ) (β : ℝ)
    (ρ : PMF Y) : EReal :=
  ((∑ y, (ρ y).toReal * r y : ℝ) : EReal) -
    (β : EReal) * ((∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure : ℝ≥0∞) : EReal)

-- The objective is the objective with the single reference `G`, minus `β (-log Z)`.
private theorem teachersObjective_eq (w : PMF ι) (π : ι → PMF Y)
    (hZ : 0 < geometricNormalizer w π) (r : Y → ℝ) {β : ℝ} (hβ : 0 < β) (ρ : PMF Y) :
    teachersObjective w π r β ρ =
      KLRegularizedReward.promptObjective (fun p : Unit × Y ↦ r p.2)
          (fun _ ↦ geometricTeacher w π) β () ρ -
        ((β * -Real.log (geometricNormalizer w π) : ℝ) : EReal) := by
  rw [teachersObjective, student_identity w π hZ ρ, KLRegularizedReward.promptObjective]
  set c := -Real.log (geometricNormalizer w π) with hcdef
  have hc : 0 ≤ c := neg_nonneg.2 (Real.log_nonpos hZ.le (geometricNormalizer_le_one w π))
  by_cases htop : klDiv ρ.toMeasure (geometricTeacher w π).toMeasure = ⊤
  · rw [htop, top_add, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβ, EReal.sub_top,
      EReal.bot_sub]
  · rw [EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal htop, EReal.coe_ennreal_ofReal,
      max_eq_left hc, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    ring

/-! ### The theorems -/

/-- **Weighted relative entropies from the student: with $Z > 0$, the unique minimizer is the
normalized geometric mean of the teachers.** The teachers $\pi_1, \dots, \pi_K$ are distributions
on a finite set of answers, with weights $w_i \ge 0$, $\sum_i w_i = 1$. The relative entropy
$\mathrm{KL}(p \parallel q) = \sum_y p(y) \log(p(y)/q(y))$ takes values in $[0, \infty]$ and is
infinite when $p$ charges an answer that $q$ does not; with $0 \cdot \infty = 0$, a teacher of
weight $0$ does not count. Let $g(y) = \prod_i \pi_i(y)^{w_i}$, with $0^0 = 1$, and
$Z = \sum_y g(y)$. Assume $Z > 0$, that is, the teachers of positive weight have a common answer,
and let $G(y) = g(y)/Z$. Then:

1. $Z \le 1$;
2. for every distribution $\rho$,
   $$\sum_i w_i \mathrm{KL}(\rho \parallel \pi_i) = \mathrm{KL}(\rho \parallel G) - \log Z;$$
3. hence $\sum_i w_i \mathrm{KL}(\rho \parallel \pi_i) \ge -\log Z$, with equality exactly when
   $\rho = G$: the unique minimizer is $G$ and the minimum is $-\log Z \ge 0$;
4. $Z = 1$ exactly when the teachers of positive weight are all equal;
5. $G$ gives probability $0$ to every answer that a teacher of positive weight never gives.

Source: the minimum $-\log Z$ of the weighted relative entropies from the student and its attainment
at $G$ (item 3, without the uniqueness) are stated in Y. Polyanskiy and Y. Wu, *Information Theory:
From Coding to Learning*, author edition, 2024, Part I, Exercise I.45(c), (I.14), p. 184 (not read;
unverified). The distribution $G$ is the logarithmic opinion pool of the teachers; see C. Genest and
J. V. Zidek, *Combining Probability Distributions: A Critique and an Annotated Bibliography*,
Statistical Science 1(1), 1986 (not read; unverified). For equal weights, G. Hinton, O. Vinyals and
J. Dean, *Distilling the Knowledge in a Neural Network*, 2015, Section 5.4, p. 7 (not read;
unverified), state without proof that for this direction of the relative entropy the minimizer is
the geometric mean of the teachers. Derived here: items 1, 2 and 3 for teachers that may give an
answer probability $0$, the uniqueness in item 3, and items 4 and 5, with their proofs. -/
theorem several_teachers_student_divergence (w : PMF ι) (π : ι → PMF Y)
    (hZ : 0 < geometricNormalizer w π) :
    (∀ y, (geometricTeacher w π y).toReal = geometricWeight w π y / geometricNormalizer w π) ∧
    geometricNormalizer w π ≤ 1 ∧
    (∀ ρ : PMF Y, ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure =
      klDiv ρ.toMeasure (geometricTeacher w π).toMeasure +
        ENNReal.ofReal (-Real.log (geometricNormalizer w π))) ∧
    (∀ ρ : PMF Y, ENNReal.ofReal (-Real.log (geometricNormalizer w π)) ≤
      ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure) ∧
    (∀ ρ : PMF Y, ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure =
      ENNReal.ofReal (-Real.log (geometricNormalizer w π)) ↔ ρ = geometricTeacher w π) ∧
    (geometricNormalizer w π = 1 ↔ ∀ i j, w i ≠ 0 → w j ≠ 0 → π i = π j) ∧
    ∀ j y, w j ≠ 0 → π j y = 0 → geometricTeacher w π y = 0 := by
  have hid := student_identity w π hZ
  have hcfin : ENNReal.ofReal (-Real.log (geometricNormalizer w π)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hiff : ∀ ρ : PMF Y, ∑ i, w i * klDiv ρ.toMeasure (π i).toMeasure =
      ENNReal.ofReal (-Real.log (geometricNormalizer w π)) ↔ ρ = geometricTeacher w π := by
    intro ρ
    rw [hid]
    constructor
    · intro h
      exact eq_of_klDiv_eq_zero (eq_zero_of_add_eq hcfin h)
    · rintro rfl
      rw [klDiv_self, zero_add]
  refine ⟨geometricTeacher_toReal w π hZ, geometricNormalizer_le_one w π, hid,
    fun ρ ↦ by rw [hid]; exact le_add_self, hiff, ⟨fun h1 ↦ ?_, fun h ↦ ?_⟩,
    fun j y hj hπ ↦ (geometricTeacher_eq_zero_iff w π hZ y).2 ⟨j, hj, hπ⟩⟩
  · -- if `Z = 1`, every teacher of positive weight is `G`
    have h0 : ∑ i, w i * klDiv (geometricTeacher w π).toMeasure (π i).toMeasure = 0 := by
      rw [(hiff _).2 rfl, h1, Real.log_one, neg_zero, ENNReal.ofReal_zero]
    have hG : ∀ i, w i ≠ 0 → π i = geometricTeacher w π := by
      intro i hi
      have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      exact (eq_of_klDiv_eq_zero ((mul_eq_zero.1 this).resolve_left hi)).symm
    intro i j hi hj
    rw [hG i hi, hG j hj]
  · -- if the teachers of positive weight agree, `Z = 1`
    obtain ⟨i₀, hi₀⟩ := exists_weight_ne_zero w
    have h0 : ∑ i, w i * klDiv (π i₀).toMeasure (π i).toMeasure = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_ne (w i) 0 with hi | hi
      · rw [hi, zero_mul]
      · rw [h i₀ i hi₀ hi, klDiv_self, mul_zero]
    rw [hid] at h0
    have hc0 := (add_eq_zero.1 h0).2
    rw [ENNReal.ofReal_eq_zero, neg_nonpos] at hc0
    have hle := geometricNormalizer_le_one w π
    have hge : 1 ≤ geometricNormalizer w π := by
      by_contra hlt
      push Not at hlt
      linarith [Real.log_neg hZ hlt]
    linarith

omit [Fintype Y] in
/-- **Weighted relative entropies from the teachers: the unique minimizer is the mixture of the
teachers.** The teachers $\pi_1, \dots, \pi_K$ are distributions on a finite set of answers,
with weights $w_i \ge 0$, $\sum_i w_i = 1$, and $M = \sum_i w_i \pi_i$ is their mixture. The
relative entropy $\mathrm{KL}(p \parallel q) = \sum_y p(y) \log(p(y)/q(y))$ takes values in
$[0, \infty]$ and is infinite when $p$ charges an answer that $q$ does not; with
$0 \cdot \infty = 0$, a teacher of weight $0$ does not count. Then:

1. for every distribution $\rho$,
   $$\sum_i w_i \mathrm{KL}(\pi_i \parallel \rho) = \mathrm{KL}(M \parallel \rho)
   {} + \sum_i w_i \mathrm{KL}(\pi_i \parallel M),$$
   and the last sum is finite;
2. hence the unique minimizer of $\sum_i w_i \mathrm{KL}(\pi_i \parallel \rho)$ is $\rho = M$,
   with minimum $\sum_i w_i \mathrm{KL}(\pi_i \parallel M)$;
3. $M(y) \ge w_i \pi_i(y)$ for every teacher and answer: an answer that one teacher gives keeps at
   least $w_i$ times its probability under that teacher.

Source: items 1 and 2 are the golden formula and its corollary, Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition, 2024, Theorem 4.1, (4.2), p. 67, and
Corollary 4.2, (4.5), p. 68 (not read; unverified), with the index $i$ drawn with probability $w_i$,
the conditional laws $\pi_i$ and the reference $\rho$; in the finite Bregman divergence setting they
are also in A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, *Clustering with Bregman
Divergences*, Journal of Machine Learning Research 6, 2005 (not read; unverified). For equal
weights, G. Hinton, O. Vinyals and J. Dean, *Distilling the Knowledge in a Neural Network*, 2015,
Section 5.4, p. 7 (not read; unverified), state without proof that for this direction of the
relative entropy the minimizer is the arithmetic mean of the teachers. Derived here: the form with
possibly infinite relative entropies and teachers of weight $0$, the finiteness of the last sum in
item 1, and item 3, with their proofs. -/
theorem several_teachers_teacher_divergence [Finite Y] (w : PMF ι) (π : ι → PMF Y) :
    (∀ ρ : PMF Y, ∑ i, w i * klDiv (π i).toMeasure ρ.toMeasure =
      klDiv (w.bind π).toMeasure ρ.toMeasure +
        ∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure) ∧
    (∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure ≠ ⊤) ∧
    (∀ ρ : PMF Y, ∑ i, w i * klDiv (π i).toMeasure ρ.toMeasure =
      ∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure ↔ ρ = w.bind π) ∧
    ∀ i y, w i * π i y ≤ w.bind π y := by
  have hfin : ∑ i, w i * klDiv (π i).toMeasure (w.bind π).toMeasure ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ by
      rcases eq_or_ne (w i) 0 with hi | hi
      · rw [hi, zero_mul]
        exact ENNReal.zero_ne_top
      · exact ENNReal.mul_ne_top (w.apply_ne_top i)
          (klDiv_ne_top_of fun y h ↦ eq_zero_of_bind_eq_zero w π hi h)
  refine ⟨teacher_identity w π, hfin, fun ρ ↦ ?_, mul_le_bind w π⟩
  rw [teacher_identity w π ρ]
  constructor
  · intro h
    exact (eq_of_klDiv_eq_zero (eq_zero_of_add_eq hfin h)).symm
  · rintro rfl
    rw [klDiv_self, zero_add]

/-- **With a positive normalizer and a positive penalty coefficient, the reward objective with
divergence from the student has the same maximizer as with the normalized geometric mean as
reference.** The teachers $\pi_1, \dots, \pi_K$ are distributions on a finite set of answers, with
weights $w_i \ge 0$, $\sum_i w_i = 1$. The relative entropy $\mathrm{KL}(p \parallel q) = \sum_y
p(y) \log(p(y)/q(y))$ takes values in $[0, \infty]$; with $0 \cdot \infty = 0$, a teacher of weight
$0$ does not count. Let $g(y) = \prod_i \pi_i(y)^{w_i}$, with $0^0 = 1$, assume that $Z = \sum_y
g(y)$ is positive and let $G = g/Z$. For a reward $r(y)$ and a strength $\beta > 0$, the objective
of a distribution $\rho$ is $$J(\rho) = \sum_y \rho(y) r(y) - \beta \sum_i w_i \mathrm{KL}(\rho
\parallel \pi_i) \in [-\infty, \infty),$$ which is $-\infty$ when $\rho$ charges an answer that a
teacher of positive weight never gives. Let $T$ be the policy $T(y) = G(y) e^{r(y)/\beta} /
\sum_{y'} G(y') e^{r(y')/\beta}$, the maximizer of the objective with the single reference $G$.
Then:

1. $J(\rho) \le \beta \log \sum_y g(y) e^{r(y)/\beta}$ for every distribution $\rho$;
2. equality holds exactly when $\rho = T$;
3. $T(y) = g(y) e^{r(y)/\beta} / \sum_{y'} g(y') e^{r(y')/\beta}$.

Source: once the weighted relative entropies are written as $\mathrm{KL}(\rho \parallel G) - \log
Z$, items 1 to 3 follow from the theorem of the library on the maximizer of the KL-regularized
objective, applied with the single reference $G$, whose Source is: R. Rafailov, A. Sharma, E.
Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model
is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix
A.1 of the supplementary material (statements 1, 3 and 4, through Gibbs' inequality); M. Gheshlaghi
Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical
Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (the identity of
statement 2 and the maximizer of statement 3, for distributions on a finite set) (not read;
unverified). Derived here: the reduction to the single reference $G$ and the proof. -/
theorem several_teachers_reward (w : PMF ι) (π : ι → PMF Y) (hZ : 0 < geometricNormalizer w π)
    (r : Y → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∀ ρ : PMF Y, teachersObjective w π r β ρ ≤
      ((β * Real.log (∑ y, geometricWeight w π y * Real.exp (r y / β)) : ℝ) : EReal)) ∧
    (∀ ρ : PMF Y, teachersObjective w π r β ρ =
      ((β * Real.log (∑ y, geometricWeight w π y * Real.exp (r y / β)) : ℝ) : EReal) ↔
        ρ = KLRegularizedReward.optimalPolicy (fun p : Unit × Y ↦ r p.2)
          (fun _ ↦ geometricTeacher w π) β ()) ∧
    ∀ y, (KLRegularizedReward.optimalPolicy (fun p : Unit × Y ↦ r p.2)
        (fun _ ↦ geometricTeacher w π) β () y).toReal =
      geometricWeight w π y * Real.exp (r y / β) /
        ∑ y', geometricWeight w π y' * Real.exp (r y' / β) := by
  set Z := geometricNormalizer w π with hZdef
  set S := ∑ y, geometricWeight w π y * Real.exp (r y / β) with hSdef
  have hpart : KLRegularizedReward.partitionFunction (fun p : Unit × Y ↦ r p.2)
      (fun _ ↦ geometricTeacher w π) β () = S / Z := by
    rw [KLRegularizedReward.partitionFunction, hSdef, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [geometricTeacher_toReal w π hZ]
    ring
  have hpos := KLRegularizedReward.partitionFunction_pos (fun p : Unit × Y ↦ r p.2)
    (fun _ ↦ geometricTeacher w π) β ()
  rw [hpart] at hpos
  have hS : 0 < S := by
    have := mul_pos hpos hZ
    rwa [div_mul_cancel₀ S hZ.ne'] at this
  have hval : β * Real.log S = β * Real.log (S / Z) - β * -Real.log Z := by
    rw [Real.log_div hS.ne' hZ.ne']
    ring
  have hval' : ((β * Real.log S : ℝ) : EReal) =
      ((β * Real.log (S / Z) : ℝ) : EReal) - ((β * -Real.log Z : ℝ) : EReal) := by
    rw [← EReal.coe_sub, hval]
  refine ⟨fun ρ ↦ ?_, fun ρ ↦ ?_, fun y ↦ ?_⟩
  · rw [teachersObjective_eq w π hZ r hβ ρ, ← hZdef, hval']
    have := KLRegularizedReward.promptObjective_le (fun p : Unit × Y ↦ r p.2)
      (fun _ ↦ geometricTeacher w π) hβ () ρ
    rw [hpart] at this
    exact EReal.sub_le_sub this le_rfl
  · rw [teachersObjective_eq w π hZ r hβ ρ, ← hZdef, hval',
      ← KLRegularizedReward.promptObjective_eq_iff
      (fun p : Unit × Y ↦ r p.2) (fun _ ↦ geometricTeacher w π) hβ () ρ, hpart]
    constructor
    · intro h
      have := congrArg (· + ((β * -Real.log Z : ℝ) : EReal)) h
      simpa only [EReal.sub_add_cancel] using this
    · intro h
      rw [h]
  · rw [KLRegularizedReward.optimalPolicy_toReal, hpart, geometricTeacher_toReal w π hZ, ← hZdef]
    field_simp

end Cslib.MachineLearning.SeveralTeachers
