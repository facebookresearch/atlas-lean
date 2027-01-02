/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Service at the drift-balance ratio in slotted Aloha

For a positive arrival rate below $e^{-1}$, suppose the estimate is at least the arrival
rate and at most $e^{-1}$. At the unique nonnegative zero of the drift, the service rate
strictly exceeds the arrival rate, including when the zero is at one.
-/

@[expose] public section

open Real Set

namespace Cslib.Algorithms.Networking.SlottedMultiaccess

/-- The pseudo-Bayesian drift at ratio `a`, with `s` the estimated arrival rate minus
the arrival rate. The formula is defined on the reals and used on the nonnegative half-line.

Source: J. N. Tsitsiklis, "Analysis of a Multiaccess Control Scheme", IEEE Transactions on
Automatic Control 32(11) (1987), 1017–1020, author's copy:
https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf; Section III, equation (3.3) and
Lemma 3.2, pp. 1018–1019 (not read; unverified). -/
noncomputable def pseudoBayesianDrift (s a : ℝ) : ℝ :=
  s - exp (-a) + (1 - (1 + a) * exp (-a)) / (exp 1 - 2)

/-- At ratio one the drift equals the difference `s` between the estimated and actual
arrival rates. In particular, the drift vanishes there for equal rates. -/
theorem pseudoBayesianDrift_one (s : ℝ) : pseudoBayesianDrift s 1 = s := by
  have he : 0 < exp 1 - 2 := sub_pos.mpr exp_one_gt_two
  unfold pseudoBayesianDrift
  rw [exp_neg]
  field_simp
  ring

private theorem strictAntiOn_one_add_mul_exp_neg :
    StrictAntiOn (fun a : ℝ => (1 + a) * exp (-a)) (Ici 0) := by
  intro x hx y _ hxy
  have hx₀ : 0 ≤ x := hx
  have h : 1 + y < (1 + x) * exp (y - x) := by
    calc
      1 + y ≤ (1 + x) * (y - x + 1) := by
        nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hxy.le)]
      _ < _ := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr hxy.ne'))
        (add_pos_of_pos_of_nonneg one_pos hx₀)
  calc
    (1 + y) * exp (-y) < (1 + x) * exp (y - x) * exp (-y) :=
      mul_lt_mul_of_pos_right h (exp_pos _)
    _ = (1 + x) * exp (-x) := by rw [mul_assoc, ← exp_add, show y - x + -y = -x by ring]

private theorem service_gt_rate {rate estimate β : ℝ} (hr : rate < exp (-1))
    (hu : estimate ≤ exp (-1)) (hβ : β ∈ Ioc (0 : ℝ) 1)
    (hz : pseudoBayesianDrift (estimate - rate) β = 0) : rate < β * exp (-β) := by
  rcases hβ.2.eq_or_lt with heq | hlt
  · simpa [heq] using hr
  have hg : 2 * exp (-1) < (1 + β) * exp (-β) := by
    simpa only [one_add_one_eq_two] using
      strictAntiOn_one_add_mul_exp_neg hβ.1.le zero_le_one hlt
  have he : 0 < exp 1 - 2 := sub_pos.mpr exp_one_gt_two
  have hid : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hprod := mul_lt_mul_of_pos_left hg (show 0 < exp 1 - 1 by linarith only [he])
  have hest := mul_le_mul_of_nonneg_left hu he.le
  -- At the root, (e - 2) times the excess service equals
  -- (e - 1)(1 + β) exp(-β) - 1 - (e - 2) estimate.
  unfold pseudoBayesianDrift at hz
  field_simp at hz
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [hz, hprod, hest, hid]

/-- Suppose the actual arrival rate is strictly between zero and $e^{-1}$ and its
estimate lies between the actual rate and $e^{-1}$, inclusively. The drift with offset
`estimate - rate` is strictly increasing on the nonnegative half-line. Its unique zero
there, the drift-balance ratio $\beta$, belongs to $(0,1]$ and gives service $\beta e^{-\beta}$
strictly above the actual arrival rate.

Source: J. N. Tsitsiklis, "Analysis of a Multiaccess Control Scheme", IEEE Transactions on
Automatic Control 32(11) (1987), 1017–1020, author's copy:
https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf; Section III, equation (3.3) and
Lemma 3.2, pp. 1018–1019 (not read; unverified). -/
theorem exists_driftBalanceRatio {rate estimate : ℝ} (hr₀ : 0 < rate)
    (hr : rate < exp (-1)) (hle : rate ≤ estimate) (hu : estimate ≤ exp (-1)) :
    StrictMonoOn (pseudoBayesianDrift (estimate - rate)) (Ici 0) ∧
      ∃ β ∈ Ioc (0 : ℝ) 1, pseudoBayesianDrift (estimate - rate) β = 0 ∧
        (∀ a ∈ Ici (0 : ℝ), pseudoBayesianDrift (estimate - rate) a = 0 → a = β) ∧
        rate < β * exp (-β) := by
  have he : 0 < exp 1 - 2 := sub_pos.mpr exp_one_gt_two
  have hmono : StrictMonoOn (pseudoBayesianDrift (estimate - rate)) (Ici 0) := by
    intro x hx y hy hxy
    have h := strictAntiOn_one_add_mul_exp_neg hx hy hxy
    exact add_lt_add (sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg hxy)) _)
      (div_lt_div_of_pos_right (sub_lt_sub_left h _) he)
  have hzero : pseudoBayesianDrift (estimate - rate) 0 < 0 := by
    simp [pseudoBayesianDrift]
    linarith only [hr₀, hu, exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)]
  have hone : 0 ≤ pseudoBayesianDrift (estimate - rate) 1 := by
    rw [pseudoBayesianDrift_one]
    exact sub_nonneg.mpr hle
  have hc : Continuous (pseudoBayesianDrift (estimate - rate)) := by
    unfold pseudoBayesianDrift
    fun_prop
  obtain ⟨β, hβ, hz⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (pseudoBayesianDrift (estimate - rate) 0)
      (pseudoBayesianDrift (estimate - rate) 1) from
        ⟨hzero.le, hone⟩)
  have hb : β ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hβ.1 ?_, hβ.2⟩
    rintro rfl
    exact hzero.ne hz
  exact ⟨hmono, β, hb, hz, fun _ ha h => hmono.injOn ha hβ.1 (h.trans hz.symm),
    service_gt_rate hr hu hb hz⟩

end Cslib.Algorithms.Networking.SlottedMultiaccess
