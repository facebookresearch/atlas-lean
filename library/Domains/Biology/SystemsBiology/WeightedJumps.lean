/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# First moment of the weighted count in stochastic jump kinetics

`firstMoment` bounds the mean at each nonnegative time from the drift alone. It uses the
canonical `StochasticCRN.path` law. Given the current state with positive total rate `q`,
the waiting time is a unit exponential divided by `q`, independent of the next reaction.
The disjoint mark intervals in `markInterval_law` give the probabilities in `reactionPMF`,
which `jumpPMF` maps to the next state. At rate zero the chain uses self-loops, so the
state stays fixed.

In the convention that a jump subtracts a stoichiometric column, that column is the source
minus the product. Conversely, its positive and negative parts can serve as the source and
product. A rate must vanish when its jump would leave the nonnegative state space.

## References

The ATLAS page *First-moment bound for stochastic jump kinetics* credits Stefan Engblom,
"On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239,
<https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Assumption 4.1
and Proposition 4.2 (not read; unverified).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNLLN (reactionVector)

namespace Domains.Biology.SystemsBiology.WeightedJumps

/-- Nonnegative integer copy numbers for `d` species. -/
abbrev State (d : ℕ) := Fin d → ℕ

/-- A network with `d` species and `r` reactions, with nonnegative propensities that vanish
whenever the source of the reaction exceeds the available counts in any coordinate. -/
abbrev System (d r : ℕ) := StochasticCRN (Fin d) (Fin r)

/-- Positive species weights normalized to have minimum one. -/
structure Weights (d : ℕ) where
  /-- Weight of each species. -/
  l : Fin d → ℝ
  /-- Each weight is at least one. -/
  lower : ∀ i, 1 ≤ l i
  /-- Some species attains the minimum. -/
  attains : ∃ i, l i = 1

variable {d r : ℕ} (N : System d r) (l : Weights d)

/-- Weighted copy number `lᵀx`. -/
def W (x : State d) : ℝ := ∑ i, l.l i * (x i : ℝ)

/-- Signed change in the weighted count on firing reaction `j`, using product minus source. -/
def step (j : Fin r) : ℝ := ∑ i, l.l i * reactionVector N.network j i

/-- Rate-weighted sum of the changes in the weighted count. -/
def drift (x : State d) : ℝ := ∑ j, N.propensity j x * step N l j

/-- The order-`p` moment of the weighted count at time `t` starting at `x`, as a nonnegative
extended integral under the jump–hold law. No integrability assumption is implicit. -/
def moment (x : State d) (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (W l (N.path x ω t) ^ p) ∂N.inputMeasure

/-- The mark interval for reaction `j` in state `x`, open on the left and closed on the
right. Its endpoints are the normalized cumulative rates before and through `j`. -/
def markInterval (x : State d) (j : Fin r) : Set ℝ :=
  Set.Ioc ((∑ k ∈ Iio j, N.propensity k x) / N.totalRate x)
    ((∑ k ∈ Iic j, N.propensity k x) / N.totalRate x)

/-- At positive total rate the ordered mark intervals are disjoint, and a uniform mark on
`[0,1]` falls in each interval with the probability assigned by the reaction kernel. -/
theorem markInterval_law (x : State d) (hq : 0 < N.totalRate x) :
    (∀ j k, j < k → Disjoint (markInterval N x j) (markInterval N x k)) ∧
    ∀ j, volume.restrict (Set.Icc (0 : ℝ) 1) (markInterval N x j) = N.reactionPMF x hq.ne' j := by
  constructor
  · intro j k hjk
    apply Set.Ioc_disjoint_Ioc_of_le
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (fun _ hi => mem_Iio.mpr ((mem_Iic.mp hi).trans_lt hjk))
      (fun i _ _ => N.propensity_nonneg i x)) hq.le
  · intro j
    have hs : markInterval N x j ⊆ Set.Icc 0 1 := by
      intro z hz
      exact ⟨(div_nonneg (sum_nonneg fun i _ => N.propensity_nonneg i x) hq.le).trans hz.1.le,
        hz.2.trans ((div_le_one hq).mpr (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun i _ _ => N.propensity_nonneg i x))⟩
    have hm : MeasurableSet (markInterval N x j) := measurableSet_Ioc
    rw [Measure.restrict_apply hm, Set.inter_eq_self_of_subset_left hs,
      markInterval, Real.volume_Ioc, ← sub_div, ← insert_Iio j, sum_insert (by simp),
      add_sub_cancel_right, StochasticCRN.reactionPMF, PMF.ofFintype_apply]

/-- The normalized weighted count dominates the total number of copies. -/
theorem sum_le_W (x : State d) : (∑ i, (x i : ℝ)) ≤ W l x :=
  sum_le_sum fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (l.lower i)

/-- Weighted copy numbers are nonnegative. -/
theorem W_nonneg (x : State d) : 0 ≤ W l x :=
  (sum_nonneg fun _ _ => Nat.cast_nonneg _).trans (sum_le_W l x)

/-- When the source counts are available, the change of `W` is exactly the weighted
reaction vector. -/
theorem W_jump (x : State d) (j : Fin r) (hj : N.network.src j ≤ x) :
    W l (N.jump j x) - W l x = step N l j := by
  rw [W, W, ← sum_sub_distrib, step]
  refine sum_congr rfl fun i _ => ?_
  simp only [StochasticCRN.jump, Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (hj i),
    reactionVector]
  ring

/-- The generator applied to `W` equals the weighted drift, including at states where
some reactions lack their source counts. -/
theorem generator_W (x : State d) : N.generator (W l) x = drift N l x := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : N.network.src j ≤ x
  · rw [W_jump N l x j hj]
  · simp [N.propensity_eq_zero j x hj]

-- Absorb the additive drift in a finite shift before applying the exponential path bound.
private theorem shifted_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hd : ∀ y, drift N l y ≤ A + b * W l y) (x : State d) {t : ℝ} (ht : 0 ≤ t) :
    moment N l x 1 t ≤ ENNReal.ofReal
      (W l x * Real.exp (b * t) + A * (Real.exp (b * t) - 1) / b) := by
  have hc := div_nonneg hA.le hb.le
  let V : State d → ℝ≥0 := fun y => ⟨W l y + A / b, add_nonneg (W_nonneg l y) hc⟩
  have hg (y : State d) : N.generator (fun z => (V z : ℝ)) y ≤ b * V y := by
    change N.generator (fun z => W l z + A / b) y ≤ b * (W l y + A / b)
    rw [N.generator_add_const, generator_W, mul_add, mul_div_cancel₀ _ hb.ne', add_comm]
    exact hd y
  have h := N.lintegral_path_le V hb.le hg (N.bddRate_of_coercive (fun y => V y)
    (fun y => (sum_le_W l y).trans (le_add_of_nonneg_right hc))) x ht
  have he (y : State d) : (V y : ℝ≥0∞) = ENNReal.ofReal (W l y) + ENNReal.ofReal (A / b) := by
    rw [← ENNReal.ofReal_add (W_nonneg l y) hc]
    exact (ENNReal.ofReal_coe_nnreal (p := V y)).symm
  simp_rw [he] at h
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_add (W_nonneg l x) hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  have hr := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le ht))
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := A / b))
  rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg (W_nonneg l x) (Real.exp_pos _).le)
    (div_nonneg (mul_nonneg hA.le hr) hb.le)) hc]
  simp only [moment, pow_one]
  rw [show W l x * Real.exp (b * t) + A * (Real.exp (b * t) - 1) / b + A / b =
    Real.exp (b * t) * (W l x + A / b) by ring]
  exact h

/-- If the weighted drift at every state is at most `A + a * W` for `A > 0` and any real
`a`, the expected weighted count starting from `x` at time `t ≥ 0` is bounded by
`W l x * exp (b*t) + A * (exp (b*t) - 1) / b` for `b = max a 0 > 0`, and by
`W l x + A*t` when `a ≤ 0`. Only the first-moment drift condition is required.

Source: Stefan Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics
05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in
arXiv:1202.3892: Assumption 4.1 and Proposition 4.2 (not read; unverified). -/
theorem firstMoment (N : System d r) (l : Weights d) (A a : ℝ) :
  0 < A → (∀ x, drift N l x ≤ A + a * W l x) → ∀ x t, 0 ≤ t →
    let b := max a 0
    moment N l x 1 t ≤ ENNReal.ofReal (W l x * Real.exp (b*t) +
      if b = 0 then A*t else A*(Real.exp (b*t)-1)/b) := by
  intro hA hd x t ht
  dsimp only
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, ite_eq_left rfl, zero_mul, Real.exp_zero, mul_one]
    -- Take the limit from strictly positive slopes; the shift itself need not stay bounded.
    have hder : HasDerivAt (fun b : ℝ => Real.exp (b * t)) t 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const t).exp
    have hs : Tendsto (fun b => (Real.exp (b * t) - 1) / b) (𝓝[>] 0) (𝓝 t) := by
      exact (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2.congr fun b => by
        simp [slope_def_field]
    have he : Tendsto (fun b => Real.exp (b * t)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hder.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlim := ENNReal.tendsto_ofReal ((he.const_mul (W l x)).add (hs.const_mul A))
    rw [mul_one] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hdb (y : State d) := (hd y).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (ha.trans (le_of_lt hb)) (W_nonneg l y)) A)
    simpa only [mul_div_assoc] using shifted_bound N l hA hb hdb x ht
  · rw [max_eq_left ha.le, ite_eq_right ha.ne']
    exact shifted_bound N l hA ha hd x ht

end Domains.Biology.SystemsBiology.WeightedJumps
