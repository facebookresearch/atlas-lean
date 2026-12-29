/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Fin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Failure probability and conditional mean of uniform probes

This module defines the one-based first-free probe index, with zero for total failure.
For a probability measure and measurable mutually independent probes with uniform
pushforwards into `Fin n`, assume `0 < n`, `1 ≤ k`, and
`ε = (free.card : ℝ) / (n : ℝ)` with `0 < ε ≤ 1`. The single fixed finset `free`
represents the free slots. The theorem computes failure probability, bounds it
exponentially, proves positive success probability, and bounds the conditional mean
by integrating first-success indicators and using a weighted geometric-sum identity.

Source: Martín Farach-Colton, Andrew Krapivin, and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024, arXiv:2501.02305.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The one-based index of the first probe in `free`, or zero if no probe is free. -/
def firstFreeProbeIndex {n k : ℕ} (free : Finset (Fin n)) (probe : Fin k → Fin n) : ℕ :=
  let successful := Finset.univ.filter fun i ↦ probe i ∈ free
  if h : successful.Nonempty then (successful.min' h).val + 1 else 0

private theorem firstFreeProbeIndex_sum {n k : ℕ} (free : Finset (Fin n))
    (p : Fin k → Fin n) :
    (firstFreeProbeIndex free p : ℝ) = ∑ i : Fin k,
      if p i ∈ free ∧ ∀ j : Fin k, j.val < i.val → p j ∉ free
        then (i.val + 1 : ℝ) else 0 := by
  classical
  let s := Finset.univ.filter fun i : Fin k ↦ p i ∈ free
  change ((if h : s.Nonempty then (s.min' h).val + 1 else 0 : ℕ) : ℝ) = _
  split_ifs with hs
  · let m := s.min' hs
    have hm : p m ∈ free := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hprev : ∀ j : Fin k, j.val < m.val → p j ∉ free := by
      intro j hj hp
      have hle := s.min'_le j (by simp [s, hp])
      exact (not_le_of_gt hj) hle
    rw [Finset.sum_eq_single m]
    · rw [ite_eq_left ⟨hm, hprev⟩]
      simp only [Nat.cast_add, Nat.cast_one]
      rfl
    · intro j _ hj
      have hnot : ¬ (p j ∈ free ∧ ∀ l : Fin k, l.val < j.val → p l ∉ free) := by
        rintro ⟨hp, hbefore⟩
        have hmj : m ≤ j := s.min'_le j (by simp [s, hp])
        have hjm : j ≤ m := by
          by_contra h
          exact hbefore m (lt_of_not_ge h) hm
        exact hj (le_antisymm hjm hmj)
      exact ite_eq_right hnot
    · simp
  · have hnone : ∀ i : Fin k, p i ∉ free := by
      intro i hp
      exact hs ⟨i, by simp [s, hp]⟩
    simp [hnone]

private theorem weighted_geometric_bound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℕ) :
    (∑ i ∈ Finset.range k, (i + 1 : ℝ) * ((1 - ε) ^ i * ε)) ≤
      ε⁻¹ * (1 - (1 - ε) ^ k) := by
  let q := 1 - ε
  have hq : 0 ≤ q := sub_nonneg.mpr hε1
  have hgeom : (∑ i ∈ Finset.range k, q ^ i) * ε = 1 - q ^ k := by
    simpa [q] using geom_sum_mul_neg q k
  have hinterval : (∑ i ∈ Finset.Icc 1 k, q ^ i) =
      q * ∑ i ∈ Finset.range k, q ^ i := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add, pow_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hw := sum_range_mul_geometric_add q k
  rw [hinterval] at hw
  have hqε : 1 - q = ε := by dsimp [q]; ring
  rw [hqε] at hw
  have hsum : (∑ i ∈ Finset.range k, (i + 1 : ℝ) * (q ^ i * ε)) +
      (k : ℝ) * q ^ k = ∑ i ∈ Finset.range k, q ^ i := by
    calc
      _ = (∑ i ∈ Finset.range k, (i : ℝ) * (q ^ i * ε)) +
          (∑ i ∈ Finset.range k, q ^ i) * ε + (k : ℝ) * q ^ k := by
        conv_rhs => rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by dsimp [q] at hw ⊢; nlinarith [hw]
  have hnonneg : 0 ≤ (k : ℝ) * q ^ k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)
  rw [mul_comm ε⁻¹, ← div_eq_mul_inv]
  apply (le_div_iff₀ hε).mpr
  change (∑ i ∈ Finset.range k, (i + 1 : ℝ) * (q ^ i * ε)) * ε ≤ 1 - q ^ k
  nlinarith [hsum, hgeom]

private theorem measurable_probe_prefix {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (free : Finset (Fin n)) (probe : Fin k → Ω → Fin n)
    (hprobe : ∀ i, Measurable (probe i)) (j : ℕ) :
    MeasurableSet {ω | ∀ i : Fin k, i.val < j → probe i ω ∉ free} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (hprobe i) free.measurableSet.compl

private theorem probe_prefix_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n k : ℕ} (free : Finset (Fin n)) (probe : Fin k → Ω → Fin n)
    (hindep : iIndepFun probe μ) (q : ℝ)
    (hbad : ∀ i, μ.real {ω | probe i ω ∉ free} = q) (j : ℕ) (hj : j ≤ k) :
    μ.real {ω | ∀ i : Fin k, i.val < j → probe i ω ∉ free} = q ^ j := by
  classical
  let S := Finset.univ.filter fun i : Fin k ↦ i.val < j
  have heq : {ω | ∀ i : Fin k, i.val < j → probe i ω ∉ free} =
      ⋂ i ∈ S, probe i ⁻¹' (free : Set (Fin n))ᶜ := by
    ext ω
    simp [S]
  have h := hindep.measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ (free : Set (Fin n))ᶜ) (fun _ _ ↦ free.measurableSet.compl)
  rw [← heq] at h
  change (μ _).toReal = _
  rw [h, ENNReal.toReal_prod]
  change (∏ i ∈ S, μ.real {ω | probe i ω ∉ free}) = _
  simp_rw [hbad]
  simp [S, Fin.card_filter_val_lt, min_eq_right hj]

/-- For `k ≥ 1` independent uniform probes into a fixed nonempty finite subarray with free-slot
fraction `0 < ε ≤ 1`, the probability of all probes hitting occupied slots is `(1 - ε)^k`,
bounded by `exp (-ε * k)`. Success within these probes has positive probability, and the
conditional expectation of the one-based first-free index is at most `ε⁻¹`.

The slots of the subarray are `Fin n`; the single fixed finset `free` encodes that the subarray
is unchanged. Measurability is made explicit for the probability-space formulation. Only
`0 < ε` and `ε = |free| / n` are assumed: they force `n ≠ 0` and `ε ≤ 1`, and the independence of
the probes makes `μ` a probability measure.

Source: Martín Farach-Colton, Andrew Krapivin, and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024, arXiv:2501.02305. -/
public theorem uniformProbes_failure_and_conditional_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n k : ℕ) (hk : 1 ≤ k) (free : Finset (Fin n)) (ε : ℝ)
    (hε_pos : 0 < ε)
    (hε_fraction : ε = (free.card : ℝ) / (n : ℝ))
    (probe : Fin k → Ω → Fin n) (hprobe : ∀ i, Measurable (probe i))
    (huniform : ∀ i, μ.map (probe i) = Measure.uniformOfFinset Finset.univ)
    (hindep : iIndepFun probe μ) :
    let failure : Set Ω := {ω | ∀ i, probe i ω ∉ free}
    let success : Set Ω := failureᶜ
    (μ failure).toReal = (1 - ε) ^ k ∧
      (1 - ε) ^ k ≤ Real.exp (-ε * (k : ℝ)) ∧
      0 < μ success ∧
      (∫ ω, (firstFreeProbeIndex free (fun i ↦ probe i ω) : ℝ)
        ∂cond μ success) ≤ ε⁻¹
    := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  -- `ε = |free| / n > 0` forces `n ≠ 0` (division by zero gives `0`) and `ε ≤ 1`.
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    simp only [Nat.cast_zero, div_zero] at hε_fraction
    linarith
  have hε_le_one : ε ≤ 1 := by
    rw [hε_fraction]
    exact div_le_one_of_le₀
      (by exact_mod_cast free.card_le_univ.trans_eq (Fintype.card_fin n)) (Nat.cast_nonneg n)
  let q := 1 - ε
  let F (j : ℕ) : Set Ω := {ω | ∀ i : Fin k, i.val < j → probe i ω ∉ free}
  let E (i : Fin k) : Set Ω :=
    {ω | probe i ω ∈ free ∧ ∀ j : Fin k, j.val < i.val → probe j ω ∉ free}
  have hFm (j : ℕ) : MeasurableSet (F j) :=
    measurable_probe_prefix free probe hprobe j
  have hfree (i : Fin k) : μ.real {ω | probe i ω ∈ free} = ε := by
    change (μ (probe i ⁻¹' (free : Set (Fin n)))).toReal = ε
    rw [← Measure.map_apply (hprobe i) free.measurableSet, huniform i,
      Measure.uniformOfFinset_apply, ENNReal.toReal_div]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_natCast]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply (div_eq_iff hnR).mpr
    rw [hε_fraction, div_mul_cancel₀ _ hnR]
  have hbad (i : Fin k) : μ.real {ω | probe i ω ∉ free} = q := by
    change μ.real ({ω | probe i ω ∈ free}ᶜ) = q
    rw [probReal_compl_eq_one_sub (s := {ω | probe i ω ∈ free})
      ((hprobe i) free.measurableSet), hfree i]
  have hF (j : ℕ) (hj : j ≤ k) : μ.real (F j) = q ^ j :=
    probe_prefix_probability μ free probe hindep q hbad j hj
  have hFk : F k = {ω | ∀ i, probe i ω ∉ free} := by
    ext ω
    simp [F]
  have hEm (i : Fin k) : MeasurableSet (E i) :=
    ((hprobe i) free.measurableSet).inter (hFm i.val)
  have hEeq (i : Fin k) : E i = F i.val \ F (i.val + 1) := by
    ext ω
    change (probe i ω ∈ free ∧ ∀ j : Fin k, j.val < i.val → probe j ω ∉ free) ↔
      (∀ j : Fin k, j.val < i.val → probe j ω ∉ free) ∧
        ¬ (∀ j : Fin k, j.val < i.val + 1 → probe j ω ∉ free)
    constructor
    · rintro ⟨hi, hprev⟩
      exact ⟨hprev, fun h ↦ h i (by omega) hi⟩
    · rintro ⟨hprev, hnext⟩
      refine ⟨?_, hprev⟩
      by_contra hi
      apply hnext
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using hi
      · exact hprev j (by have := Fin.val_injective.ne hji; omega)
  have hEp (i : Fin k) : μ.real (E i) = q ^ i.val * ε := by
    rw [hEeq, measureReal_sdiff]
    · rw [hF i.val (Nat.le_of_lt i.is_lt),
        hF (i.val + 1) (Nat.succ_le_of_lt i.is_lt), pow_succ]
      dsimp [q]
      ring
    · intro ω h j hj
      exact h j (by omega)
    · exact hFm _
  have hq0 : 0 ≤ q := sub_nonneg.mpr hε_le_one
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqk : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hfailure : (μ {ω | ∀ i, probe i ω ∉ free}).toReal = q ^ k := by
    simpa only [hFk, measureReal_def] using hF k le_rfl
  let success : Set Ω := {ω | ∀ i, probe i ω ∉ free}ᶜ
  have hsuccess : μ.real success = 1 - q ^ k := by
    rw [probReal_compl_eq_one_sub (hFk ▸ hFm k)]
    exact congrArg (1 - ·) hfailure
  have hpos : 0 < μ success := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have : μ.real success = 0 := by simp [measureReal_def, hzero]
    linarith
  have hES (i : Fin k) : E i ⊆ success := by
    intro ω h hfail
    exact hfail i h.1
  have hcond (i : Fin k) : (cond μ success).real (E i) =
      (μ.real success)⁻¹ * (q ^ i.val * ε) := by
    change ((cond μ success) (E i)).toReal = _
    rw [cond, smul_apply, Measure.restrict_apply (hEm i),
      Set.inter_eq_left.mpr (hES i)]
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, hEp]
  have : IsProbabilityMeasure (cond μ success) := cond_isProbabilityMeasure hpos.ne'
  have hindex (ω : Ω) :
      (firstFreeProbeIndex free (fun i ↦ probe i ω) : ℝ) =
        ∑ i : Fin k, (E i).indicator (fun _ ↦ (i.val + 1 : ℝ)) ω := by
    simpa only [E, Set.indicator, Set.mem_ofPred_eq] using
      firstFreeProbeIndex_sum free (fun i ↦ probe i ω)
  have hintegral : (∫ ω, (firstFreeProbeIndex free (fun i ↦ probe i ω) : ℝ)
      ∂cond μ success) = (μ.real success)⁻¹ *
        ∑ i ∈ Finset.range k, (i + 1 : ℝ) * (q ^ i * ε) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hindex),
      integral_finsetSum Finset.univ (fun i _ ↦
        (integrable_const (i.val + 1 : ℝ)).indicator (hEm i))]
    simp_rw [integral_indicator_const _ (hEm _), hcond, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    ring
  have hmean : (∫ ω, (firstFreeProbeIndex free (fun i ↦ probe i ω) : ℝ)
      ∂cond μ success) ≤ ε⁻¹ := by
    rw [hintegral, hsuccess]
    have hbound := weighted_geometric_bound ε hε_pos hε_le_one k
    change (1 - q ^ k)⁻¹ * _ ≤ ε⁻¹
    calc
      _ ≤ (1 - q ^ k)⁻¹ * (ε⁻¹ * (1 - q ^ k)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (by linarith))
      _ = ε⁻¹ := by
        rw [mul_left_comm, inv_mul_cancel₀ (by linarith : 1 - q ^ k ≠ 0), mul_one]
  have hexp : q ^ k ≤ Real.exp (-ε * (k : ℝ)) := by
    calc
      _ ≤ (Real.exp (-ε)) ^ k :=
        pow_le_pow_left₀ hq0 (Real.one_sub_le_exp_neg ε) k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨hfailure, hexp, hpos, hmean⟩

end ProbabilityTheory
