/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Merging buyers with linear revenue curves

For the linear revenue curve `b (1 - q)` with `b ≥ 0`, the buyer accepts a price `p > 0` with
probability `b / (p + b)`. Its refusal probability is `p / (p + b)` and its expected receipt is
`p * b / (p + b)`. For `b > 0` the receipt is strictly below `b` at every finite positive price
and tends to `b` as the price tends to infinity. For `b = 0` it is zero at every positive price.
This is the limiting triangular buyer, the source's special buyer. It is not the classical
equal-revenue law, whose revenue curve is constant on positive quantiles: at `b = 1` and `p = 2`
the linear curve earns `2/3`, not `1`.
This file proves two facts about such buyers.

* `prod_equalRevenue_le`: for `p > 0` and masses `bᵢ ≥ 0` indexed by a finite set `s`,
  `∏ᵢ p / (p + bᵢ) ≤ p / (p + ∑ᵢ bᵢ)`. So one buyer with the curve `(∑ᵢ bᵢ) (1 - q)` refuses `p` at
  least as often as the independent buyers with the curves `bᵢ (1 - q)` together, and the
  posted-price receipt `p (1 - ·)` is at most theirs. Both sides equal `1` for an empty `s` and
  for zero masses.
* `virtualQuantile_equalRevenue` and `virtualLaw_real_Ici_equalRevenue`: for `b ≥ 0` the right
  derivative of `b (1 - q)` is `-b ≤ 0`, so the curve has no virtual value at least `x` for any
  `x > 0`.

The declaration names keep the word `equalRevenue` for compatibility. Throughout, it names the
linear curve `b (1 - q)` and not the classical equal-revenue law.

Source: Step I of the proof plan of Main Lemma 1 (§4.2) of Y. Jin, P. Lu, Q. Qi, Z. G. Tang and
T. Xiao, "Tight approximation ratio of anonymous pricing", STOC 2019, arXiv:1811.00763. After
Lemma 2, each buyer with monopoly quantile `0` has the curve `rᵢ(0) (1 - q)`, and Step I merges
them into one special buyer with `F₀(p) = p / (p + ∑ rᵢ(0))`. Feasibility is the inequality
`F₀(p) ≥ ∏ Fᵢ(p)` for `p ∈ (0, ∞)`. Optimality uses `Dᵢ(p) = 1` for `p > 0`, where
`Dᵢ(x) = Pr[Φ < x] = 1 - Pr[Φ ≥ x]` as in `virtualLaw_real_Iio`. Only these analytic facts are
proved here. The equality of optimal revenues is not, and neither is the identification of
`p / (p + b)` with the refusal probability `μ(Iio p)` of a value law in the receipt formula of
`AnonymousPostedPrice`. -/

open Set

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- For `p > 0` and masses `b i ≥ 0` on a finite set `s`,
`∏ i ∈ s, p / (p + b i) ≤ p / (p + ∑ i ∈ s, b i)`: one buyer with the linear revenue curve
`(∑ i ∈ s, b i) (1 - q)` refuses the price `p` at least as often as the independent buyers with
the curves `b i (1 - q)` together. -/
theorem prod_equalRevenue_le {ι : Type*} (s : Finset ι) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    {p : ℝ} (hp : 0 < p) : ∏ i ∈ s, p / (p + b i) ≤ p / (p + ∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne']
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hbj : 0 ≤ b j := hb j (Finset.mem_insert_self j s)
    have hS : 0 ≤ ∑ i ∈ s, b i :=
      Finset.sum_nonneg fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    calc p / (p + b j) * ∏ i ∈ s, p / (p + b i) ≤ p / (p + b j) * (p / (p + ∑ i ∈ s, b i)) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ ≤ p / (p + (b j + ∑ i ∈ s, b i)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hbj hS, mul_nonneg (mul_nonneg hbj hS) hp.le]

/-- The right derivative of the linear curve `c (1 - q)` is `-c` at every point. -/
theorem rightSlope_equalRevenue (c u : ℝ) : rightSlope (fun q => c * (1 - q)) u = -c := by
  have h : HasDerivAt (fun q => c * (1 - q)) (c * (-1)) u :=
    ((hasDerivAt_id' u).const_sub 1).const_mul c
  rw [show -c = c * (-1) by ring]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- For `b ≥ 0` and `x > 0`, no quantile of the linear revenue curve `b (1 - q)` has right slope
at least `x`, so `virtualQuantile (fun q => b * (1 - q)) x = 0`. -/
theorem virtualQuantile_equalRevenue {b : ℝ} (hb : 0 ≤ b) {x : ℝ} (hx : 0 < x) :
    virtualQuantile (fun q => b * (1 - q)) x = 0 := by
  have : virtualSet (fun q => b * (1 - q)) x = ∅ := by
    ext u
    simp only [virtualSet, mem_ofPred_eq, rightSlope_equalRevenue, mem_empty_iff_false,
      iff_false, not_and]
    intro _; linarith
  rw [virtualQuantile, this, insert_empty_eq, csSup_singleton]

/-- For `b ≥ 0` and `x > 0`, the virtual value of the linear revenue curve `b (1 - q)` at a uniform
quantile is at least `x` with probability `0`. -/
theorem virtualLaw_real_Ici_equalRevenue {b : ℝ} (hb : 0 ≤ b) {x : ℝ} (hx : 0 < x) :
    (virtualLaw (fun q => b * (1 - q))).real (Ici x) = 0 := by
  have hconc : ConcaveOn ℝ (Icc 0 1) (fun q => b * (1 - q)) :=
    ⟨convex_Icc 0 1, fun y _ z _ s t _ _ hst => le_of_eq (by
      simp only [smul_eq_mul]
      have : t = 1 - s := by linarith
      subst this; ring)⟩
  rw [virtualLaw_real_Ici hconc, virtualQuantile_equalRevenue hb hx]

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
