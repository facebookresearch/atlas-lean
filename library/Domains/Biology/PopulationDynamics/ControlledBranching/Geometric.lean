/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ControlledBranching.Transforms
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
import Domains.Biology.PopulationGenetics.Haldane
import MathlibExt.Probability.Percolation.TreePercolation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compound Poisson representation of the zero-inflated geometric law

The generating function of a geometric family kept with probability `p` is a ratio of
linear functions. The difference of the two logarithm series has nonnegative coefficients
in every positive degree. Allowing zero-size jumps also covers a constant generating function.
The explicit jump law below is derived here.

## References

* Peter Braunsteins, Sophie Hautphenne and James Kerlidis, *Linking population-size-dependent
  and controlled branching processes*, Stochastic Processes and their Applications 181 (2025),
  104556, <https://doi.org/10.1016/j.spa.2024.104556>, Proposition 3.8 in arXiv:2308.01150
  (not read; unverified).
-/

public section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory MathlibExt.Probability Set
open scoped ENNReal NNReal

private lemma jump_law {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    ∃ (r : ℝ≥0) (ν : Measure ℕ), IsProbabilityMeasure ν ∧
      ∀ s ∈ Icc (0 : ℝ) 1, r * (pgf id ν s - 1) =
        (Real.log (1 - a * s) - Real.log (1 - b * s)) -
          (Real.log (1 - a) - Real.log (1 - b)) := by
  let w : ℕ → ℝ := fun n => if n = 0 then 1 else (b ^ n - a ^ n) / n
  let L := fun s : ℝ => 1 + (Real.log (1 - a * s) - Real.log (1 - b * s))
  have wn (n : ℕ) : 0 ≤ w n := by
    unfold w
    split
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) (Nat.cast_nonneg _)
  have sums (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasSum (fun n => w n * s ^ n) (L s) := by
    have small (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ b) : |u * s| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hu hs.1)]
      exact (mul_le_of_le_one_right hu hs.2).trans_lt (hu'.trans_lt hb)
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one (small b (ha.trans hab) le_rfl)).sub
      (Real.hasSum_pow_div_log_of_abs_lt_one (small a ha hab))
    have h' := (hasSum_nat_add_iff (f := fun n => w n * s ^ n) 1).mp
      (h.congr_fun fun n => by simp only [w, Nat.succ_ne_zero, ite_false, mul_pow,
        Nat.cast_add, Nat.cast_one]; ring)
    convert h' using 1
    simp only [L, Finset.sum_range_one, w, ite_true, pow_zero, mul_one]
    ring
  have h1 : HasSum w (L 1) := by simpa using sums 1 ⟨zero_le_one, le_rfl⟩
  have hL : 0 < L 1 := by
    exact lt_of_lt_of_le (show 0 < w 0 by simp [w]) (le_hasSum h1 0 (fun i _ => wn i))
  let ν := Measure.sum fun n => ENNReal.ofReal (w n / L 1) • Measure.dirac n
  have norm : HasSum (fun n => w n / L 1) 1 := by simpa [hL.ne'] using h1.div_const (L 1)
  refine ⟨⟨L 1, hL.le⟩, ν, norm.isProbabilityMeasure_sum_dirac
    (fun n => div_nonneg (wn n) hL.le), ?_⟩
  intro s hs
  have hs' : pgf id ν s = L s / L 1 := by
    unfold ν
    rw [pgf, integral_sum_dirac (by simp)]
    refine (HasSum.tsum_eq ?_)
    apply ((sums s hs).div_const (L 1)).congr_fun
    intro n
    rw [ENNReal.toReal_ofReal (div_nonneg (wn n) hL.le), smul_eq_mul, id_eq]
    ring
  rw [hs']
  change L 1 * (L s / L 1 - 1) = _
  rw [mul_sub, mul_div_cancel₀ _ hL.ne', mul_one]
  simp only [L, mul_one]
  ring

/-- For `0 ≤ p ≤ 1` and `0 < q ≤ 1`, the generating function of a family with geometric
size on the nonnegative integers and retention probability `p` is compound Poisson: there
are a nonnegative rate and a probability law on jump sizes with this identity on `[0,1]`. -/
theorem geometric_jump_representation {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∃ (r : ℝ≥0) (ν : Measure ℕ), IsProbabilityMeasure ν ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Real.exp (r * (pgf id ν s - 1)) =
        1 - p + p * (q / (1 - (1 - q) * s)) := by
  let b := 1 - q
  let c := 1 - p + p * q
  let a := (1 - p) * b / c
  have hb : 0 ≤ b := sub_nonneg.mpr hq.2
  have hb' : b < 1 := sub_lt_self _ hq.1
  have hc : 0 < c := by
    have h : p * b ≤ b := mul_le_of_le_one_left hb hp.2
    unfold b at h
    unfold c
    linarith [hq.1]
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hb) hc.le
  have hab : a ≤ b := by
    unfold a
    rw [div_le_iff₀ hc, mul_comm b]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hp.1 hq.1.le)) hb
  obtain ⟨r, ν, hn, h⟩ := jump_law ha hab hb'
  refine ⟨r, ν, hn, ?_⟩
  intro s hs
  have hb1 : 0 < 1 - b := sub_pos.mpr hb'
  have ha1 : 0 < 1 - a := sub_pos.mpr (hab.trans_lt hb')
  have has' : 0 < 1 - a * s := sub_pos.mpr
    ((mul_le_of_le_one_right ha hs.2).trans_lt (hab.trans_lt hb'))
  have hbs : 0 < 1 - b * s := sub_pos.mpr ((mul_le_of_le_one_right hb hs.2).trans_lt hb')
  rw [h s hs, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log has', Real.exp_log hbs,
    Real.exp_log ha1, Real.exp_log hb1]
  have eq : (1 - a) * c = 1 - b := by
    unfold a
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
    unfold c b
    ring
  change (1 - a * s) / (1 - b * s) / ((1 - a) / (1 - b)) = 1 - p + p * (q / (1 - b * s))
  rw [← eq, div_mul_eq_div_div, div_self ha1.ne', one_div, div_inv_eq_mul]
  field_simp
  unfold a
  field_simp
  unfold b c
  ring

open MathlibExt.Biology.PopulationGenetics.Haldane (pgf_poissonMeasure)
open ProbabilityTheory StatMech.Percolation

private lemma geometric_pgf {q : unitInterval} (hq : 0 < (q : ℝ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pgf id (geometricMeasure q) s = q / (1 - (1 - (q : ℝ)) * s) := by
  have h₀ := sub_nonneg.mpr q.property.2
  have h₁ : (1 - (q : ℝ)) * s < 1 :=
    (mul_le_of_le_one_right h₀ hs.2).trans_lt (sub_lt_self _ hq)
  rw [pgf, integral_geometricMeasure (unitInterval.coe_ne_zero.mp hq.ne'), div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one (mul_nonneg h₀ hs.1) h₁).mul_left (q : ℝ)).congr_fun
    (fun k => ?_) |>.tsum_eq
  rw [smul_eq_mul, mul_pow, id_eq]
  ring

/-- For any number `m` of binomial trials, retention probability `p` and `0 < q ≤ 1`,
the sum of a binomial number of independent geometric family sizes on `{0,1,…}` is
infinitely divisible on the nonnegative integers. -/
theorem geometric_infinitelyDivisible (m : ℕ) (p q : unitInterval) (hq : 0 < (q : ℝ)) :
    ((binomial m p).bind (geometricMeasure q).convPow).IsInfinitelyDivisible := by
  obtain ⟨r, ν, hν, h⟩ := geometric_jump_representation p.property ⟨hq, q.property.2⟩
  have := compound_probability (binomial m p) (geometricMeasure q)
  have := compound_probability (poissonMeasure (m • r)) ν
  have he : (binomial m p).bind (geometricMeasure q).convPow =
      (poissonMeasure (m • r)).bind ν.convPow := by
    refine eq_of_pgf fun s hs => ?_
    have hle : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    rw [pgf_compound _ _ hs.1 (integrable_pow_of_abs_le_one measurable_id hle),
      pgf_compound _ _ hs.1 (integrable_pow_of_abs_le_one measurable_id hle),
      pgf_binomial_eq_treeGF, treeGF, geometric_pgf hq hs, pgf_poissonMeasure, ← h s hs,
      ← Real.exp_nat_mul, nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
  rw [he]
  exact compound_infinitelyDivisible (Measure.isInfinitelyDivisible_poissonMeasure _) ν

end Domains.Biology.PopulationDynamics.ControlledBranching
