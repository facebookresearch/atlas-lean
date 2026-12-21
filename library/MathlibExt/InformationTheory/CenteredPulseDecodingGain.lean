/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

open MeasureTheory Set
open scoped BigOperators

namespace InformationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- A pulse of height s with the same offset b removed from every coordinate.
private def pulse (s b : ℝ) (m i : ι) : ℝ := (if i = m then s else 0) - b

private theorem pulse_energy (s b : ℝ) (m : ι) :
    (∑ i, pulse s b m i ^ 2) =
      (Fintype.card ι : ℝ) * b ^ 2 + (s ^ 2 - 2 * s * b) := by
  have cell (i : ι) :
      pulse s b m i ^ 2 = b ^ 2 + (if i = m then s ^ 2 - 2 * s * b else 0) := by
    by_cases h : i = m <;> simp [pulse, h]; ring
  simp only [cell, Finset.sum_add_distrib]
  simp [nsmul_eq_mul]

-- Difference between the squared distances to the competing word and
-- the transmitted word. The common offset drops out before summing.
private theorem pulse_gap (s b : ℝ) (m j : ι) (hj : j ≠ m) (z : ι → ℝ) :
    (∑ i, (pulse s b m i + z i - pulse s b j i) ^ 2) =
      (∑ i, z i ^ 2) + 2 * s * (s + z m - z j) := by
  have cell (i : ι) :
      (pulse s b m i + z i - pulse s b j i) ^ 2 =
        z i ^ 2 + (if i = m then s ^ 2 + 2 * s * z m else 0) +
          (if i = j then s ^ 2 - 2 * s * z j else 0) := by
    by_cases hm : i = m
    · subst i
      simp [pulse, Ne.symm hj]; ring
    · by_cases hi : i = j
      · subst i
        simp [pulse, hj]; ring
      · simp [pulse, hm, hi]
  simp only [cell, Finset.sum_add_distrib]
  simp; ring

private def successSet (C : ι → ι → ℝ) (m : ι) : Set (ι → ℝ) :=
  {z | ∀ j, j ≠ m → (∑ i, z i ^ 2) < ∑ i, (C m i + z i - C j i) ^ 2}

private def band (s : ℝ) (m : ι) : Set (ι → ℝ) :=
  {z | ∀ j, z j - z m < s}

private theorem pulse_success (s b : ℝ) (hs : 0 < s) (m : ι) :
    successSet (pulse s b) m = band s m := by
  ext z
  constructor
  · intro hz j
    by_cases h : j = m
    · simpa [h] using hs
    · have hh := hz j h
      rw [pulse_gap s b m j h z] at hh
      have hmul : 0 < 2 * s * (s + z m - z j) := by linarith only [hh]
      have ht := (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * s)).mp hmul
      linarith
  · intro hz j h
    rw [pulse_gap s b m j h z]
    have ht : 0 < s + z m - z j := by linarith only [hz j]
    linarith only [mul_pos (by positivity : 0 < 2 * s) ht]

omit [Fintype ι] [DecidableEq ι] in
private theorem band_open [Finite ι] (s : ℝ) (m : ι) : IsOpen (band s m) := by
  unfold band
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_apply j).sub (continuous_apply m)) continuous_const

omit [Fintype ι] [DecidableEq ι] in
private theorem band_measure_strict [Finite ι] [Nontrivial ι] {a t : ℝ}
    (ha : 0 < a) (hat : a < t) (m : ι)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    μ.real (band a m) < μ.real (band t m) := by
  classical
  obtain ⟨j, hj⟩ := exists_ne m
  let U : Set (ι → ℝ) := {z | a < z j - z m} ∩ band t m
  have hU : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply j).sub (continuous_apply m))).inter
      (band_open t m)
  let w : ι → ℝ := fun i => if i = j then (a + t) / 2 else 0
  have wm : w m = 0 := by simp [w, Ne.symm hj]
  have wj : w j = (a + t) / 2 := by simp [w]
  have hne : U.Nonempty := by
    refine ⟨w, ?_, ?_⟩
    · change a < w j - w m
      rw [wj, wm]
      linarith
    · intro i
      rw [wm, sub_zero]
      by_cases h : i = j
      · rw [h, wj]
        linarith
      · simp only [w, ite_eq_right h]
        exact ha.trans hat
  have hdisj : Disjoint (band a m) U := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hu
    exact (not_lt_of_ge (hz j).le) hu.1
  have hsub : band a m ⊆ band t m := fun _ hz i => (hz i).trans hat
  have hpos : 0 < μ.real U :=
    ENNReal.toReal_pos (hU.measure_pos μ hne).ne' (measure_ne_top μ U)
  calc
    μ.real (band a m) < μ.real (band a m) + μ.real U := by linarith
    _ = μ.real (band a m ∪ U) := (measureReal_union hdisj hU.measurableSet).symm
    _ ≤ μ.real (band t m) := measureReal_mono (Set.union_subset hsub Set.inter_subset_right)

/-- **Centering pulse-position signals improves nearest-neighbor decoding.**
Let $M=k+2$ and let $a>0$ be the height of an orthogonal pulse. Subtract
its centroid and rescale to obtain height $t=a\sqrt{M/(M-1)}$ and common
offset $t/M$. Each transmitted word still has squared energy $a^2$.

For message $m$, unique correct decoding under additive noise $z$ occurs
when $z_j-z_m$ is below the pulse height for every competing coordinate
$j$. The probability of this event strictly increases after rescaling
for every noise probability measure positive on nonempty open sets.
Ties are not counted as unique correct decisions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§21.1, (21.4) and Remark 21.2, p. 413, for centering and rescaling the
orthogonal pulses to satisfy the energy constraint. The exact thresholds,
arbitrary message count $M\ge2$, and strict comparison for full-support
noise are proved here. The simplex optimality conjecture is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem centered_pulse_decoding_gain (k : ℕ) (a : ℝ) (ha : 0 < a) (m : Fin (k + 2)) :
    let N : ℝ := ((k + 2 : ℕ) : ℝ)
    let t := a * Real.sqrt (N / (N - 1))
    let C := fun (s b : ℝ) (u i : Fin (k + 2)) => (if i = u then s else 0) - b
    let S := fun (c : Fin (k + 2) → Fin (k + 2) → ℝ) =>
      {z : Fin (k + 2) → ℝ | ∀ j, j ≠ m →
        (∑ i, z i ^ 2) < ∑ i, (c m i + z i - c j i) ^ 2}
    (∑ i, C a 0 m i ^ 2) = a ^ 2 ∧
    (∑ i, C t (t / N) m i ^ 2) = a ^ 2 ∧
    S (C a 0) = {z | ∀ j, z j - z m < a} ∧
    S (C t (t / N)) = {z | ∀ j, z j - z m < t} ∧
    ∀ (μ : Measure (Fin (k + 2) → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
      μ.real (S (C a 0)) < μ.real (S (C t (t / N))) := by
  classical
  let N : ℝ := ((k + 2 : ℕ) : ℝ)
  let t := a * Real.sqrt (N / (N - 1))
  have hN : 1 < N := by
    change (1 : ℝ) < ((k + 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 < k + 2 by omega)
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hNm : 0 < N - 1 := sub_pos.mpr hN
  have hr : 1 < N / (N - 1) := (lt_div_iff₀ hNm).mpr (by linarith)
  have hsqrt : 1 < Real.sqrt (N / (N - 1)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < _ := Real.sqrt_lt_sqrt zero_le_one hr
  have hat : a < t := by
    calc
      a = a * 1 := (mul_one a).symm
      _ < t := mul_lt_mul_of_pos_left hsqrt ha
  have ht2 : t ^ 2 = a ^ 2 * (N / (N - 1)) := by
    rw [show t = a * Real.sqrt (N / (N - 1)) from rfl, mul_pow,
      Real.sq_sqrt (div_nonneg hN0.le hNm.le)]
  have old := pulse_success a 0 ha m
  have new := pulse_success t (t / N) (ha.trans hat) m
  refine ⟨?_, ?_, old, new, ?_⟩
  · change (∑ i, pulse a 0 m i ^ 2) = a ^ 2
    rw [pulse_energy]
    ring
  · change (∑ i, pulse t (t / N) m i ^ 2) = a ^ 2
    rw [pulse_energy, Fintype.card_fin]
    change N * (t / N) ^ 2 + (t ^ 2 - 2 * t * (t / N)) = a ^ 2
    calc
      _ = t ^ 2 * (N - 1) / N := by field_simp [hN0.ne']; ring
      _ = a ^ 2 := by rw [ht2]; field_simp [hNm.ne', hN0.ne']
  · intro μ _ _
    change μ.real (successSet (pulse a 0) m) < μ.real (successSet (pulse t (t / N)) m)
    rw [old, new]
    exact band_measure_strict ha hat m μ

end InformationTheory
