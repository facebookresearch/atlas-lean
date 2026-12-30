/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Failure of almost sure convergence under conditioning on small size alone

A lower bound on the extinction probability conditional on small size alone does not force
almost sure convergence of the sizes to zero or to infinity.

The proof uses Lebesgue measure on the open unit interval. A point `0 < ω < 1 / 2` has size one
while `ω * (n + 2) < 1` and size zero afterwards, so it dies out, and the set of such points still
alive at time `n` has joint mass `1 / (n + 2)` under the full unit-interval law. A point
`1 / 2 ≤ ω < 1` has size one at the times `⌊2 ^ k * ω⌋₊` and size `n + 1` at every other time `n`.
It never dies out, returns to size one infinitely often, and for `n ≥ 1` the upper-half return set
has joint mass at most `1 / n`. Hence the two kinds of points have comparable joint masses within
the positive-size event `0 < X n ≤ m`, giving conditional extinction probability ≥ `1 / (m + 4)`.

## Main results

* `ProbabilityTheory.PopulationProcess.exists_not_ae_tendsto_zero_or_atTop`: nonnegative random
  variables, absorbing at zero, whose extinction probabilities conditional on `0 < X n ≤ m` are
  bounded below uniformly in `n` for each real `m ≥ 1`, but which do not almost surely tend to zero
  or to infinity.

## References

* [Mike Steel, *Reflections on the extinction-explosion dichotomy*
  (§3, Example 2)][steel2014extinction] (not read; unverified).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.PopulationProcess

/-- The points for which `n` is one of the return times `⌊2 ^ k * ω⌋₊`. -/
private def returns (n : ℕ) : Set ℝ := {ω | ∃ k : ℕ, ⌊(2 : ℝ) ^ k * ω⌋₊ = n}

open scoped Classical in
/-- The size at time `n`: points with `0 < ω < 1 / 2` die out, and `ω ≥ 1 / 2` return to one. -/
private noncomputable def size (n : ℕ) (ω : ℝ) : ℝ≥0 :=
  if ω < 1 / 2 then if ω * (n + 2) < 1 then 1 else 0
  else if ω ∈ returns n then 1 else n + 1

private lemma measurableSet_returns (n : ℕ) : MeasurableSet (returns n) := by
  have h : returns n = ⋃ k : ℕ, (fun ω : ℝ => ⌊(2 : ℝ) ^ k * ω⌋₊) ⁻¹' {n} := by
    ext ω
    simp [returns]
  rw [h]
  exact .iUnion fun k =>
    (Nat.measurable_floor.comp (measurable_const_mul _)) (measurableSet_singleton n)

private lemma measurable_size (n : ℕ) : Measurable (size n) := by
  classical
  unfold size
  refine Measurable.ite measurableSet_Iio (Measurable.ite ?_ measurable_const measurable_const)
    (Measurable.ite (measurableSet_returns n) measurable_const measurable_const)
  exact measurableSet_lt (measurable_mul_const _) measurable_const

private lemma size_eq_zero_iff {n : ℕ} {ω : ℝ} :
    size n ω = 0 ↔ ω < 1 / 2 ∧ 1 ≤ ω * (n + 2) := by
  unfold size
  split_ifs <;> simp_all

private lemma size_absorbing {ω : ℝ} {i j : ℕ} (hij : i ≤ j) (h : size i ω = 0) :
    size j ω = 0 := by
  rw [size_eq_zero_iff] at h ⊢
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hω : 0 < ω := by
    by_contra hneg
    nlinarith [h.2]
  exact ⟨h.1, by nlinarith [h.2]⟩

/-- For `m ≥ 1`, the points of `(0, 1 / (n + 2))` have positive size at most `m` at time `n`, yet
die out. -/
private lemma early_subset {m : ℝ≥0} (hm : 1 ≤ m) (n : ℕ) :
    Ioo (0 : ℝ) (1 / (n + 2)) ⊆
      ({ω | size n ω ∈ Ioc 0 m} ∩ ⋃ r, {ω | size r ω = 0}) ∩ Ioo 0 1 := by
  rintro ω ⟨h0, h1⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hmul : ω * (n + 2) < 1 := (lt_div_iff₀ (by positivity)).mp h1
  have hhalf : ω < 1 / 2 := by nlinarith
  refine ⟨⟨?_, ?_⟩, h0, by linarith⟩
  · have hs : size n ω = 1 := by simp only [size, hhalf, hmul, ite_true]
    simpa [hs] using hm
  · obtain ⟨r, hr⟩ := exists_nat_ge (1 / ω)
    refine mem_iUnion.mpr ⟨r, size_eq_zero_iff.mpr ⟨hhalf, ?_⟩⟩
    have := (div_le_iff₀ h0).mp hr
    nlinarith

/-- For `n ≠ 0`, the points of `[1 / 2, 1)` with return time `n` lie in a single dyadic interval of
length `1 / 2 ^ (Nat.log 2 n + 1)`. -/
private lemma returns_subset {n : ℕ} (hn : n ≠ 0) :
    returns n ∩ Ico (1 / 2) 1 ⊆
      Ico ((n : ℝ) / 2 ^ (Nat.log 2 n + 1)) ((n + 1) / 2 ^ (Nat.log 2 n + 1)) := by
  rintro ω ⟨⟨k, hk⟩, hω, hω1⟩
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (by positivity)).mp hk
  obtain _ | k := k
  · rw [pow_zero, one_mul] at hl
    have : (n : ℝ) < (1 : ℕ) := by rw [Nat.cast_one]; exact hl.trans_lt hω1
    exact absurd (Nat.lt_one_iff.mp (Nat.cast_lt.mp this)) hn
  have hlog : Nat.log 2 n = k := by
    refine (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hn⟩)).mpr ⟨?_, ?_⟩
    · have : (2 : ℝ) ^ k < n + 1 := by
        refine lt_of_le_of_lt ?_ hu
        rw [pow_succ]
        nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · have : (n : ℝ) < 2 ^ (k + 1) := by nlinarith
      exact_mod_cast this
  rw [hlog]
  exact ⟨(div_le_iff₀ hp).mpr (by linarith), (lt_div_iff₀ hp).mpr (by linarith)⟩

/-- The points of `(0, 1)` with positive size at most `m` at time `n` have measure at most
`(m + 4) / (n + 2)`. -/
private lemma volume_small_le (m : ℝ≥0) (n : ℕ) :
    volume ({ω | size n ω ∈ Ioc 0 m} ∩ Ioo (0 : ℝ) 1) ≤
      ENNReal.ofReal ((m + 4) / (n + 2)) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases le_or_gt ((n : ℝ≥0) + 1) m with hnm | hnm
  · have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    calc
      _ ≤ volume (Ioo (0 : ℝ) 1) := measure_mono inter_subset_right
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((one_le_div₀ (by positivity)).mpr (by linarith))
  rcases eq_or_ne n 0 with rfl | hn
  · calc
      _ ≤ volume (Ioo (0 : ℝ) 1) := measure_mono inter_subset_right
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((one_le_div₀ (by positivity)).mpr (by push_cast; linarith [m.coe_nonneg]))
  have hsub : {ω | size n ω ∈ Ioc 0 m} ∩ Ioo (0 : ℝ) 1 ⊆ Ioo 0 (1 / ((n : ℝ) + 2)) ∪
      Ico ((n : ℝ) / 2 ^ (Nat.log 2 n + 1)) ((n + 1) / 2 ^ (Nat.log 2 n + 1)) := by
    rintro ω ⟨⟨hpos, hle⟩, h0, h1⟩
    by_cases hhalf : ω < 1 / 2
    · refine Or.inl ⟨h0, (lt_div_iff₀ (by positivity)).mpr ?_⟩
      by_contra hge
      exact hpos.ne' (size_eq_zero_iff.mpr ⟨hhalf, not_lt.mp hge⟩)
    · refine Or.inr (returns_subset hn ⟨?_, not_lt.mp hhalf, h1⟩)
      by_contra hret
      simp only [size, hhalf, hret, ite_false] at hle
      exact hnm.not_ge hle
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  calc
    _ ≤ ENNReal.ofReal (1 / (n + 2)) + ENNReal.ofReal (1 / 2 ^ (Nat.log 2 n + 1)) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
      rw [Real.volume_Ioo, Real.volume_Ico, sub_zero, ← sub_div, add_sub_cancel_left]
    _ = ENNReal.ofReal (1 / (n + 2) + 1 / 2 ^ (Nat.log 2 n + 1)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) / 2 ^ (Nat.log 2 n + 1) ≤ 1 / n :=
        one_div_le_one_div_of_le (by linarith) hpow
      have h2 : (1 : ℝ) / n ≤ 3 / (n + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc
        (1 : ℝ) / (n + 2) + 1 / 2 ^ (Nat.log 2 n + 1) ≤ 1 / (n + 2) + 3 / (n + 2) := by linarith
        _ = 4 / (n + 2) := by ring
        _ ≤ _ := by
          gcongr
          linarith [m.coe_nonneg]

/-- A point `ω ≥ 1 / 2` returns to size one infinitely often, so its sizes tend neither to zero nor
to infinity. -/
private lemma not_tendsto_size {ω : ℝ} (hω : 1 / 2 ≤ ω) :
    ¬(Tendsto (fun n => size n ω) atTop (𝓝 0) ∨ Tendsto (fun n => size n ω) atTop atTop) := by
  have ht : Tendsto (fun k : ℕ => ⌊(2 : ℝ) ^ k * ω⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith))
  have hs : ∀ k : ℕ, size ⌊(2 : ℝ) ^ k * ω⌋₊ ω = 1 := fun k => by
    have hret : ω ∈ returns ⌊(2 : ℝ) ^ k * ω⌋₊ := ⟨k, rfl⟩
    simp only [size, hω.not_gt, hret, ite_false, ite_true]
  rintro (h | h)
  · have h' := h.comp ht
    simp only [Function.comp_def, hs] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  · have h' := h.comp ht
    simp only [Function.comp_def, hs] at h'
    exact not_tendsto_const_atTop _ _ h'

/-- There is a probability space carrying nonnegative random variables $X_n$, indexed from
zero and absorbing at zero, with the following properties. For each real $m\ge1$, the
probability of ever hitting zero given $0<X_n\le m$ has a positive lower bound independent
of $n$ whenever the conditioning event has positive probability. Yet it is not almost sure
that the sizes tend to zero or tend to infinity.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§3, Example 2)][steel2014extinction] (not read; unverified). -/
theorem exists_not_ae_tendsto_zero_or_atTop :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ≥0), (∀ n, Measurable (X n)) ∧
      (∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0) ∧
      (∀ m : ℝ≥0, 1 ≤ m → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 m} →
        (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 m}]) ∧
      ¬(∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) ∨ Tendsto (fun n => X n ω) atTop atTop) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨ℝ, inferInstance, volume.restrict (Ioo 0 1), hprob, size, measurable_size,
    fun _ _ _ => size_absorbing, fun m hm => ⟨(m + 4)⁻¹, by positivity, fun n hpos => ?_⟩, ?_⟩
  · have hC : MeasurableSet {ω | size n ω ∈ Ioc 0 m} := measurable_size n measurableSet_Ioc
    have hE : MeasurableSet (⋃ r, {ω | size r ω = 0}) :=
      .iUnion fun r => measurable_size r (measurableSet_singleton 0)
    rw [cond_apply hC, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl (measure_ne_top _ _)),
      Measure.restrict_apply hC, Measure.restrict_apply (hC.inter hE)]
    have hm0 : (0 : ℝ) < m + 4 := by positivity
    calc
      _ ≤ ENNReal.ofReal (m + 4 : ℝ)⁻¹ * ENNReal.ofReal ((m + 4) / (n + 2)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        gcongr
        exact volume_small_le m n
      _ = volume (Ioo (0 : ℝ) (1 / (n + 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.volume_Ioo]
        congr 1
        field_simp
        ring
      _ ≤ _ := measure_mono (early_subset hm n)
  · intro h
    rw [ae_iff] at h
    have hle : volume.restrict (Ioo (0 : ℝ) 1) (Ioo (1 / 2) 1) ≤ 0 :=
      h ▸ measure_mono fun ω hω => not_tendsto_size hω.1.le
    rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo] at hle
    norm_num at hle

end ProbabilityTheory.PopulationProcess
