/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Second moment lower bounds for the measure of a finite union

The Chung–Erdős inequality: if $Q = \sum_{i \in I} \mathbf{1}_{A_i}$, then
$\int Q = \sum_i \mu(A_i)$, $\int Q^2 = \sum_{i, j} \mu(A_i \cap A_j)$, and the Cauchy–Schwarz
inequality for $Q = Q \cdot \mathbf{1}_{\bigcup_i A_i}$ gives
$(\sum_i \mu(A_i))^2 \le \mu(\bigcup_i A_i) \sum_{i, j} \mu(A_i \cap A_j)$. Both the proof of
Koukoulopoulos–Maynard Theorem 1 (D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer
conjecture*, Ann. of Math. 192 (2020), Section 5) and its large-values case (their Lemma 5.2) use
it.

## Main results

* `sq_sum_measure_le`: the Chung–Erdős inequality, for any measure.
* `two_mul_sum_toReal_le`: the form
  $2c\sum_i \lambda(A_i) \le \sum_{i, j} \lambda(A_i \cap A_j) + c^2 \lambda(\bigcup_i A_i)$ for
  subsets of $[0, 1]$, in real numbers.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory

open Finset in
/-- **The Chung–Erdős inequality.** For finitely many measurable sets $E_i$, $i \in I$,
`(∑ μ(E_i))² ≤ μ(⋃ E_i) ∑_{i,j} μ(E_i ∩ E_j)` (Cauchy–Schwarz applied to `∑ 1_{E_i}`). -/
theorem sq_sum_measure_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    (∑ i ∈ I, μ (E i)) ^ 2 ≤ μ (⋃ i ∈ I, E i) * ∑ i ∈ I, ∑ j ∈ I, μ (E i ∩ E j) := by
  set f : Ω → ENNReal := fun x ↦ ∑ i ∈ I, (E i).indicator 1 x with hf
  set U := ⋃ i ∈ I, E i with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun i _ ↦ hE i
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ ↦ measurable_one.indicator (hE i)
  have h1 : ∫⁻ x, f x ∂μ = ∑ i ∈ I, μ (E i) := by
    rw [lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hE i)]
    exact sum_congr rfl fun i _ ↦ lintegral_indicator_one (hE i)
  have h2 : ∫⁻ x, f x ^ (2 : ℝ) ∂μ = ∑ i ∈ I, ∑ j ∈ I, μ (E i ∩ E j) := by
    have : ∀ x, f x ^ (2 : ℝ) = ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator 1 x := by
      intro x
      rw [ENNReal.rpow_two, sq, hf, sum_mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [Set.inter_indicator_one]; rfl
    simp_rw [this]
    rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_one.indicator ((hE i).inter (hE j))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator ((hE i).inter (hE j))]
    exact sum_congr rfl fun j _ ↦ lintegral_indicator_one ((hE i).inter (hE j))
  have h3 : ∫⁻ x, (U.indicator 1 x : ENNReal) ^ (2 : ℝ) ∂μ = μ U := by
    have : ∀ x, (U.indicator 1 x : ENNReal) ^ (2 : ℝ) = U.indicator 1 x := by
      intro x
      by_cases hx : x ∈ U <;> simp [hx]
    simp_rw [this]; exact lintegral_indicator_one hUm
  have hfU : ∀ x, f x = (f * U.indicator (1 : Ω → ENNReal)) x := by
    intro x
    by_cases hx : x ∈ U
    · simp [hx]
    · have : f x = 0 := by
        rw [hf]
        refine sum_eq_zero fun i hi ↦ ?_
        have : x ∉ E i := fun h ↦ hx (Set.mem_biUnion hi h)
        simp [this]
      simp [this]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hfm.aemeasurable
    (measurable_one.indicator hUm).aemeasurable
  rw [← funext hfU, h1, h2, h3] at hH
  calc (∑ i ∈ I, μ (E i)) ^ 2
      ≤ ((∑ i ∈ I, ∑ j ∈ I, μ (E i ∩ E j)) ^ (1 / 2 : ℝ) * μ U ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) hH 2
    _ = μ U * ∑ i ∈ I, ∑ j ∈ I, μ (E i ∩ E j) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
        ring

/-- **The second moment lower bound for subsets of $[0, 1]$, in real numbers.** For measurable
sets $A_i \subseteq [0, 1]$, a finite set $I$ of indices and every real $c$,
$2c\sum_{i} \lambda(A_i) \le \sum_{i, j} \lambda(A_i \cap A_j) + c^2 \lambda(\bigcup_i A_i)$. It
follows from the Chung–Erdős inequality `sq_sum_measure_le` and
$2cS \le S^2/U + c^2 U$. -/
theorem two_mul_sum_toReal_le {I : Finset ℕ} {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ i, A i ⊆ Set.Icc 0 1) (c : ℝ) :
    2 * c * ∑ i ∈ I, (volume (A i)).toReal ≤
      ∑ i ∈ I, ∑ j ∈ I, (volume (A i ∩ A j)).toReal + c ^ 2 * (volume (⋃ i ∈ I, A i)).toReal := by
  have hfin : ∀ s ⊆ Set.Icc (0 : ℝ) 1, volume s ≠ ⊤ := fun s hs ↦
    ((measure_mono hs).trans_lt (by simp [Real.volume_Icc])).ne
  have hU : (⋃ i ∈ I, A i) ⊆ Set.Icc 0 1 := Set.iUnion₂_subset fun i _ ↦ hsub i
  have hint : ∀ i j, volume (A i ∩ A j) ≠ ⊤ := fun i j ↦
    hfin _ (Set.inter_subset_left.trans (hsub i))
  have hP : ∑ i ∈ I, ∑ j ∈ I, volume (A i ∩ A j) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.sum_ne_top.2 fun j _ ↦ hint i j
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin _ hU) hP)
    (sq_sum_measure_le volume I A hA)
  have eS : (∑ i ∈ I, volume (A i)).toReal = ∑ i ∈ I, (volume (A i)).toReal :=
    ENNReal.toReal_sum fun i _ ↦ hfin _ (hsub i)
  have eP : (∑ i ∈ I, ∑ j ∈ I, volume (A i ∩ A j)).toReal =
      ∑ i ∈ I, ∑ j ∈ I, (volume (A i ∩ A j)).toReal := by
    rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.sum_ne_top.2 fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_sum fun j _ ↦ hint i j
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, eS, eP] at h
  set S := ∑ i ∈ I, (volume (A i)).toReal
  set P := ∑ i ∈ I, ∑ j ∈ I, (volume (A i ∩ A j)).toReal
  set U := (volume (⋃ i ∈ I, A i)).toReal
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rcases (show (0 : ℝ) ≤ U from ENNReal.toReal_nonneg).eq_or_lt with hU0 | hUpos
  · have hS : S = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by rw [← hU0, zero_mul] at h; exact h) (sq_nonneg S))
    rw [hS, ← hU0]
    simpa using hP0
  · nlinarith [sq_nonneg (S - c * U), mul_pos hUpos hUpos]

end MathlibExt.NumberTheory.DuffinSchaeffer
