/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.DirichletMultinomial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A multinomial approximation to the three-state Dirichlet law

Condition on a probability vector `p` and draw multinomial counts. The conditional
mean-square error of each fraction is of order `1/n`. This gives convergence for bounded
continuous tests under one fixed mixing law, including when its density is unbounded.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ThreeTypes

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BoundedContinuousFunction

/-- Counts of individuals in the three cyclically ordered states. -/
abbrev Counts := Fin 3 → ℕ

/-- Coordinates of a population fraction vector in the ambient real space. -/
abbrev Frequencies := Fin 3 → ℝ

/-- The count vectors with total population `n`. -/
abbrev grid (n : ℕ) : Finset Counts := piAntidiag univ n

/-- Divide the counts by `n`. At `n = 0` this gives zero, not a point of the simplex. -/
def frac (n : ℕ) (x : Counts) : Frequencies := fun i => (x i : ℝ) / n

/-- At positive population size, each fraction is in `[0,1]` and the fractions sum to one. -/
theorem frac_simplex {n : ℕ} (hn : 0 < n) {x : Counts} (hx : x ∈ grid n) :
    (∀ i, frac n x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, frac n x i = 1 := by
  have ht := (mem_piAntidiag.mp hx).1
  have h : 0 < (n : ℝ) := by positivity
  constructor
  · intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.le, (div_le_one h).mpr ?_⟩
    exact_mod_cast (single_le_sum (fun j _ => Nat.zero_le (x j)) (mem_univ i)).trans_eq ht
  · simp only [frac, ← sum_div, ← Nat.cast_sum, ht, div_self h.ne']

private lemma mse {n : ℕ} (hn : 0 < n) {p : Frequencies} (hp : ∑ i, p i = 1) (i : Fin 3) :
    ∑ x ∈ grid n, (frac n x i - p i) ^ 2 * multinomialReal n p x = (p i - p i * p i) / n := by
  have h : 0 < (n : ℝ) := by positivity
  have q := sum_covariance_multinomialReal (N := n) hp i i
  simp only [ite_true] at q
  calc
    _ = (∑ x ∈ grid n, ((x i : ℝ) - n * p i) * ((x i : ℝ) - n * p i) *
        multinomialReal n p x) / (n : ℝ) ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      unfold frac
      field_simp
    _ = _ := by rw [q]; field_simp

private def average (f : Frequencies →ᵇ ℝ) (n : ℕ) (p : Frequencies) :=
  ∑ x ∈ grid n, f (frac n x) * multinomialReal n p x

private lemma average_bound (f : Frequencies →ᵇ ℝ) (n : ℕ) {p : Frequencies}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) : ‖average f n p‖ ≤ ‖f‖ := by
  unfold average
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ grid n, ‖f‖ * multinomialReal n p x := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (multinomialReal_nonneg hp x)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (multinomialReal_nonneg hp x)
    _ = _ := by rw [← mul_sum, sum_multinomialReal ht, mul_one]

/-- Multinomial sampling at a fixed probability vector `p` recovers the value of every
bounded continuous test there in the limit of large sample sizes. -/
theorem multinomial_test_limit (f : Frequencies →ᵇ ℝ) {p : Frequencies}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    Tendsto (fun n => ∑ x ∈ grid n, f (frac n x) * multinomialReal n p x) atTop (𝓝 (f p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hnear⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := p))
    (ε / 2) (half_pos hε)
  let C := 2 * ‖f‖ / δ ^ 2
  let V := ∑ i, (p i - p i * p i)
  have hC : 0 ≤ C := by unfold C; positivity
  have bound (v : Frequencies) : |f v - f p| ≤ ε / 2 + C * ∑ i, (v i - p i) ^ 2 := by
    rw [← Real.dist_eq]
    by_cases hv : dist v p < δ
    · exact (hnear hv).le.trans (le_add_of_nonneg_right
        (mul_nonneg hC (sum_nonneg fun i _ => sq_nonneg _)))
    rw [dist_pi_lt_iff hd, not_forall] at hv
    obtain ⟨i, hi⟩ := hv
    rw [Real.dist_eq, not_lt] at hi
    have hle : δ ^ 2 ≤ ∑ i, (v i - p i) ^ 2 := by
      refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg (v j - p j)) (mem_univ i))
      simpa only [sq_abs] using pow_le_pow_left₀ hd.le hi 2
    apply (f.dist_le_two_norm v p).trans
    have hmul := mul_le_mul_of_nonneg_left hle hC
    rw [show C * δ ^ 2 = 2 * ‖f‖ from div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (C * V)).eventually (gt_mem_nhds (half_pos hε))]
    with n hn hsmall
  have err : (∑ x ∈ grid n, (∑ i, (frac n x i - p i) ^ 2) * multinomialReal n p x) = V / n := by
    simp_rw [Finset.sum_mul]
    unfold V
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun i _ => mse hn ht i
  rw [Real.dist_eq]
  have total := sum_multinomialReal (N := n) ht
  have diff : (∑ x ∈ grid n, f (frac n x) * multinomialReal n p x) - f p =
      ∑ x ∈ grid n, (f (frac n x) - f p) * multinomialReal n p x := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, total, mul_one]
  rw [diff]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ x ∈ grid n, (ε / 2 + C * ∑ i, (frac n x i - p i) ^ 2) * multinomialReal n p x := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (multinomialReal_nonneg hp x)]
      exact mul_le_mul_of_nonneg_right (bound _) (multinomialReal_nonneg hp x)
    _ = ε / 2 + C * V / n := by
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, total, mul_one, err, mul_div_assoc]
    _ < ε := by linarith

private lemma continuous_mass (n : ℕ) (x : Counts) :
    Continuous fun p : Frequencies => multinomialReal n p x := by
  unfold multinomialReal
  split_ifs <;> fun_prop

private lemma average_integral {a : Frequencies} (ha : ∀ i, 0 < a i)
    (f : Frequencies →ᵇ ℝ) (n : ℕ) :
    ∫ p, average f n p ∂dirichletMeasure a =
      ∑ x ∈ grid n, f (frac n x) * dirichletMultinomialReal n a x := by
  have := isProbabilityMeasure_dirichletMeasure ha
  have hmem (x) (hx : x ∈ grid n) :
      Integrable (fun p => multinomialReal n p x) (dirichletMeasure a) := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_mass n x).aestronglyMeasurable ?_
    filter_upwards [ae_dirichletMeasure a] with p hp
    have hnn (y) := multinomialReal_nonneg (N := n) (fun i => (hp.1 i).le) y
    rw [Real.norm_of_nonneg (hnn x)]
    exact (single_le_sum (fun y _ => hnn y) hx).trans_eq (sum_multinomialReal hp.2)
  unfold average
  rw [integral_finsetSum _ (fun x hx => (hmem x hx).const_mul _)]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_const_mul]
  congr 1
  have hpos : 0 ≤ᵐ[dirichletMeasure a] fun p => multinomialReal n p x := by
    filter_upwards [ae_dirichletMeasure a] with p hp
    exact multinomialReal_nonneg (fun i => (hp.1 i).le) _
  rw [integral_eq_lintegral_of_nonneg_ae hpos (hmem x hx).aestronglyMeasurable,
    lintegral_multinomialReal_dirichletMeasure ha,
    ENNReal.toReal_ofReal (dirichletMultinomialReal_nonneg ha n x)]

/-- As the number of trials tends to infinity, the fractions under the Dirichlet–multinomial
law converge weakly to the mixing Dirichlet law for any three positive parameters. -/
theorem mixture_limit {a : Frequencies} (ha : ∀ i, 0 < a i) (f : Frequencies →ᵇ ℝ) :
    Tendsto (fun n => ∑ x ∈ grid n, f (frac n x) * dirichletMultinomialReal n a x)
      atTop (𝓝 (∫ p, f p ∂dirichletMeasure a)) := by
  have := isProbabilityMeasure_dirichletMeasure ha
  simp_rw [← average_integral ha]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_mass n x)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_dirichletMeasure a] with p hp
    exact average_bound f n (fun i => (hp.1 i).le) hp.2
  · filter_upwards [ae_dirichletMeasure a] with p hp
    exact multinomial_test_limit f (fun i => (hp.1 i).le) hp.2

end Domains.Biology.PopulationDynamics.ThreeTypes
