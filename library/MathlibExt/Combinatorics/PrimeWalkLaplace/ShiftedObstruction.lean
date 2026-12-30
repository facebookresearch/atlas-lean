/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.ShiftedPrimes
import Mathlib.Tactic

/-!
# Excluding a negative moment on all shifted primes

For `e = 0` or `e = 2`, fix a positive modulus and a number of scales. Sum the responses
and add four. Infinite order frequencies eventually give a nonnegative value. At roots
whose order does not divide the modulus we also add the prime mass in the chosen class.
Dominated convergence applied to the negative part gives an integral inequality. Taking
factorial moduli makes the measure of the remaining roots tend to zero. The number of
scales can be chosen separately for each modulus.
-/

open Filter MeasureTheory Finset
open scoped Topology

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

variable {μ : Measure Circle} [IsProbabilityMeasure μ] {e q : ℕ} {c : ℝ}

private lemma nonnegative_limit {f : ℝ → Circle → ℝ} {B L : ℝ}
    (hi : ∀ᶠ t in atTop, Integrable (f t) μ)
    (hb : ∀ᶠ t in atTop, ∀ z, -B ≤ f t z)
    (hp : ∀ z, ∀ᶠ t in atTop, 0 ≤ f t z)
    (ht : Tendsto (fun t => ∫ z, f t z ∂μ) atTop (𝓝 L)) : 0 ≤ L := by
  let g (t : ℝ) (z : Circle) := min (f t z) 0
  have hg : ∀ᶠ t in atTop, Integrable (g t) μ := by
    filter_upwards [hi] with t h
    exact h.inf (integrable_const _)
  have hh : Tendsto (fun t => ∫ z, g t z ∂μ) atTop (𝓝 (∫ _ : Circle, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |B|)
    · exact hg.mono fun _ h => h.aestronglyMeasurable
    · filter_upwards [hb] with t h
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (show g t z ≤ 0 from min_le_right ..)]
      exact neg_le.mpr (le_min ((neg_le_neg (le_abs_self B)).trans (h z))
        (neg_nonpos.mpr (abs_nonneg B)))
    · exact integrable_const _
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [hp z] with t h
    exact (min_eq_right h).symm
  rw [integral_zero] at hh
  apply le_of_tendsto_of_tendsto hh ht
  filter_upwards [hg, hi] with t h h'
  exact integral_mono h h' fun z => min_le_left ..

private def missed (q : ℕ) : Set Circle :=
  {z | IsOfFinOrder (z : ℂ) ∧ (z : ℂ) ^ q ≠ 1}

private def loss (q : ℕ) : Circle → ℝ := (missed q).indicator (fun _ => 1)

private lemma integrable_loss (μ : Measure Circle) [IsProbabilityMeasure μ] (q : ℕ) :
    Integrable (loss q) μ := by
  have hm (d : ℕ) : MeasurableSet {z : Circle | (z : ℂ) ^ d = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hf : MeasurableSet {z : Circle | IsOfFinOrder (z : ℂ)} := by
    simp only [isOfFinOrder_iff_pow_eq_one, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro d
    by_cases hd : 0 < d
    · simpa [hd] using hm d
    simp [hd]
  exact (integrable_const (1 : ℝ)).indicator (hf.inter (hm q).compl)

private lemma loss_limit (μ : Measure Circle) [IsProbabilityMeasure μ] :
    Tendsto (fun m : ℕ => ∫ z, loss (m + 1).factorial z ∂μ) atTop (𝓝 0) := by
  classical
  have ht (z : Circle) : ∀ᶠ m : ℕ in atTop, loss (m + 1).factorial z = 0 := by
    by_cases h : IsOfFinOrder (z : ℂ)
    · obtain ⟨d, hd, he⟩ := h.exists_pow_eq_one
      filter_upwards [eventually_ge_atTop d] with m hm
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hd (hm.trans (Nat.le_succ m))
      have he' : (z : ℂ) ^ (m + 1).factorial = 1 := by rw [hk, pow_mul, he, one_pow]
      simp [loss, missed, he']
    exact Eventually.of_forall fun _ => by simp [loss, missed, h]
  have he : Tendsto (fun m : ℕ => ∫ z, loss (m + 1).factorial z ∂μ)
      atTop (𝓝 (∫ _ : Circle, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (integrable_loss μ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro m
      refine Eventually.of_forall fun z => ?_
      rw [loss, Set.indicator_apply]
      split <;> simp
    exact Eventually.of_forall fun z => tendsto_const_nhds.congr' ((ht z).mono fun _ h => h.symm)
  rwa [integral_zero] at he


private def adjusted (q e : ℕ) (X : ℝ) (z : Circle) :=
  response q e X z + classMass (shiftClass q e) X * loss q z

private lemma adjusted_lower {X : ℝ} (hx : 0 < X) (q e : ℕ) (z : Circle) :
    -classMass (shiftClass q e) X ≤ adjusted q e X z ∧
    (IsOfFinOrder (z : ℂ) → 0 ≤ adjusted q e X z) ∧
    -|response q e X z| ≤ adjusted q e X z := by
  classical
  have ha := response_le hx q e z
  have h0 := (abs_nonneg _).trans ha
  have h₁ := neg_abs_le (response q e X z)
  have h₂ := (abs_le.mp ha).1
  by_cases h : IsOfFinOrder (z : ℂ)
  · by_cases he : (z : ℂ) ^ q = 1
    · simp only [adjusted, loss, Set.indicator_of_notMem (show z ∉ missed q by simp [missed, he]),
        mul_zero, add_zero, response_root he]
      exact ⟨by linarith, fun _ => h0, (neg_abs_le _)⟩
    rw [adjusted, loss, Set.indicator_of_mem (show z ∈ missed q from ⟨h, he⟩), mul_one]
    exact ⟨by linarith, fun _ => by linarith, by linarith⟩
  rw [adjusted, loss, Set.indicator_of_notMem (show z ∉ missed q from fun hh => h hh.1),
    mul_zero, add_zero]
  exact ⟨h₂, fun hh => (h hh).elim, h₁⟩

private lemma adjusted_integral (h : ∀ p : ℕ, p.Prime → ∫ z, wave e p z ∂μ = c)
    {X : ℝ} (hx : 0 < X) (q : ℕ) :
    Integrable (adjusted q e X) μ ∧ ∫ z, adjusted q e X z ∂μ =
      classMass (shiftClass q e) X * (c + ∫ z, loss q z ∂μ) := by
  have h₁ : Integrable (response q e X) μ :=
    (continuous_response hx q e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ := (integrable_loss μ q).const_mul (classMass (shiftClass q e) X)
  refine ⟨h₁.add h₂, ?_⟩
  unfold adjusted
  rw [integral_add h₁ h₂, integral_response h hx, integral_const_mul, mul_add]

private lemma moment_inequality [NeZero q] (he : e = 0 ∨ e = 2)
    (h : ∀ p : ℕ, p.Prime → ∫ z, wave e p z ∂μ = c) (K : ℕ) :
    0 ≤ (K : ℝ) * (classLimit q * (c + ∫ z, loss q z ∂μ)) + 4 := by
  let f (t : ℝ) (z : Circle) := (∑ i ∈ range K, adjusted q e (scale i t) z) + 4
  have ht := tendsto_classMass (unit_shiftClass q he)
  have hp {t : ℝ} (ht : 0 < t) (i : ℕ) : 0 < scale i t := by unfold scale; positivity
  have hi {t : ℝ} (ht : 0 < t) (i : ℕ) (_ : i ∈ range K) :=
    (adjusted_integral h (hp ht i) q).1
  apply nonnegative_limit (μ := μ) (f := f) (B := (K : ℝ) * (classLimit q + 1))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h'
    exact (integrable_finsetSum _ (hi h')).add (integrable_const _)
  · have hu : ∀ᶠ t : ℝ in atTop, ∀ i ∈ range K,
        classMass (shiftClass q e) (scale i t) ≤ classLimit q + 1 := by
      apply (eventually_all_finset _).mpr
      exact fun i _ => (ht.comp (tendsto_scale i)).eventually
        (ge_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
    filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with t hu' h'
    intro z
    have hb := sum_le_sum (s := range K) fun i hi =>
      (neg_le_neg (hu' i hi)).trans (adjusted_lower (hp h' i) q e z).1
    rw [sum_const, card_range, nsmul_eq_mul, mul_neg] at hb
    exact hb.trans (le_add_of_nonneg_right (by norm_num))
  · intro z
    by_cases hz : IsOfFinOrder (z : ℂ)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h'
      exact add_nonneg (sum_nonneg fun i _ => (adjusted_lower (hp h' i) q e z).2.1 hz)
        (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), response_bound (q := q) e K hz] with t h' hb
    have hl := sum_le_sum (s := range K) fun i _ => (adjusted_lower (hp h' i) q e z).2.2
    rw [sum_neg_distrib] at hl
    unfold f
    linarith
  have hlim := tendsto_finsetSum (range K) fun i _ => (ht.comp (tendsto_scale i)).mul_const
    (c + ∫ z, loss q z ∂μ)
  rw [sum_const, card_range, nsmul_eq_mul] at hlim
  apply (hlim.add_const 4).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h'
  unfold f
  rw [integral_add (integrable_finsetSum _ (hi h')) (integrable_const _),
    integral_finsetSum _ (hi h'), integral_const, probReal_univ, one_smul]
  exact congrArg (· + 4) (sum_congr rfl fun i _ => (adjusted_integral h (hp h' i) q).2.symm)


/-- If a probability measure on the circle has the same real moment `c` at every
distance `p + e - 1` for prime `p`, with `e = 0` or `e = 2`, then `c` is nonnegative. -/
public theorem shifted_moment_nonneg (he : e = 0 ∨ e = 2)
    (h : ∀ p : ℕ, p.Prime → ∫ z, wave e p z ∂μ = c) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨m, hm⟩ := ((loss_limit μ).eventually (gt_mem_nhds (neg_pos.mpr hc))).exists
  let q := (m + 1).factorial
  let : NeZero q := ⟨(Nat.factorial_pos _).ne'⟩
  have hl : c + (∫ z, loss q z ∂μ) < 0 := by unfold q; linarith
  have hp := neg_pos.mpr (mul_neg_of_pos_of_neg (classLimit_pos q) hl)
  obtain ⟨K, hk⟩ := exists_nat_gt (4 / -(classLimit q * (c + ∫ z, loss q z ∂μ)))
  rw [div_lt_iff₀ hp] at hk
  linarith [moment_inequality (q := q) he h K]

end
end MathlibExt.Combinatorics.PrimeWalk
