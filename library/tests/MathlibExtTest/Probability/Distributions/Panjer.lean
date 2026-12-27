/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.Panjer
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

/-! # Zero jumps, an even lattice, and indistinguishable Poisson rates -/

noncomputable section
open MeasureTheory ProbabilityTheory Panjer Finset
open MathlibExt.Probability (pgf pgf_eq_tsum)
open scoped NNReal ENNReal
namespace MathlibExtTest.Probability.Panjer

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev p := geometricMeasure half
private abbrev f (k : ℕ) := bernoulliMeasure k 0 half
private abbrev g (n : ℕ) := (p.bind (f 2).convPow).real {n}

private lemma geo (k : ℕ) : p.real {k} = (1 / 2 : ℝ) ^ k * (1 / 2) := by
  rw [geometricMeasure_real_singleton (p := half)
      (by intro h; have hh := congrArg Subtype.val h; norm_num [half] at hh)]; norm_num [half]
private lemma fj (k s : ℕ) (hk : 0 < k) :
    (f k).real {s} = if s = k ∨ s = 0 then 1 / 2 else 0 := by
  classical
  rw [measureReal_def, bernoulliMeasure_apply half (measurableSet_singleton s)]
  by_cases h : s = k <;> by_cases h' : s = 0 <;>
    simp_all [half, eq_comm, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num

-- A geometric count with parameter 1/2, and independent jumps equally likely to be zero
-- or two. The count has mass 1/2 at zero but the aggregate has mass 2/3 there.
example (k : ℕ) : g (2 * k) = (2 / 3 : ℝ) * (1 / 3) ^ k ∧ g (2 * k + 1) = 0 := by
  have hp (k : ℕ) : p.real {k + 1} = ((1 / 2 : ℝ) + 0 / ((k : ℝ) + 1)) * p.real {k} := by
    simp [geo, pow_succ]; ring
  obtain ⟨h₀, hr⟩ := compound_recursion p (f 2) hp
  have hbase : g 0 = 2 / 3 := by
    rw [show g 0 = _ from h₀, fj 2 0 (by decide)]
    norm_num only [or_true, ite_true]
    rw [pgf_eq_tsum id p measurable_id (by norm_num)]
    change (∑' j : ℕ, (1 / 2 : ℝ) ^ j * p.real {j}) = _
    simp_rw [geo, ← mul_assoc, ← mul_pow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hstep (s : ℕ) : g (s + 2) = g s / 3 := by
    have H := hr (s + 1); simp_rw [fj 2 _ (by decide)] at H
    rw [sum_eq_single 1 (fun j hj h ↦ by
      simp [show ¬ j + 1 = 2 by omega]) (fun h ↦ False.elim (h (mem_range.2 (by omega))))] at H
    simp only [Nat.succ_ne_zero, or_false, zero_mul, add_zero, Nat.reduceAdd,
      ite_true, Nat.add_sub_cancel] at H
    change _ * _ * g (s + 2) = _ * _ * g s at H
    push_cast at H; field_simp at H ⊢; norm_num at H; linarith
  have h1 : g 1 = 0 := by
    have H := hr 0; norm_num [fj 2 _ (by decide), g] at H ⊢; linarith
  induction k with
  | zero => simpa using And.intro hbase h1
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep,
      show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega, hstep, ih.1, ih.2]
    rw [pow_succ]; constructor <;> ring

-- Doubling the Poisson rate is invisible if half the jumps are zero. With no zero jumps
-- the same comparison recovers the ordinary Poisson law of rate one.
example : (poissonMeasure 2).bind (f 1).convPow = poissonMeasure 1 := by
  have H := (compoundPoisson_eq_iff 2 1 (f 1) (Measure.dirac 1)).2 (fun j ↦ by
    rw [fj 1 (j + 1) (by decide), measureReal_def,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hj : j = 0 <;> simp [hj])
  have he : (Measure.dirac 1 : Measure ℕ).convPow = Measure.dirac := by
    funext n; rw [Measure.convPow_dirac]; simp
  rwa [he, Measure.bind_dirac] at H

end MathlibExtTest.Probability.Panjer
