/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ChargeBalance
public import MathlibExt.Probability.PercolationLocality.GhostClusterImbalance

/-! # The signed combination of incident root charges is bounded by the terminal imbalance -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech Filter
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private theorem scaled_imbalance {p t a k d f : ℝ} (ht : 0 < t) (hk : 0 < k) (hf : 0 ≤ f)
    (hvol : t ≤ d * k) : p*(2*t*(f/k)) - (2*a)*(f/k) ≤ (2*d) * (|a-p*t| * (f/t)) := by
  have hu : p*t-a ≤ |a-p*t| := (abs_sub_comm a (p*t)) ▸ le_abs_self _
  have hmult := mul_le_mul_of_nonneg_right hu hf
  have hs := mul_le_mul_of_nonneg_left hvol (mul_nonneg (abs_nonneg (a-p*t)) hf)
  calc _ = 2 * ((p*t-a)*f/k) := by ring
       _ ≤ 2 * ((|a-p*t| * f)/k) := by gcongr
       _ ≤ (2*d) * (|a-p*t| * (f/t)) := by
         field_simp
         linarith only [hs]

/-- **Net root charge.** If degrees are at most $d$, $p$ times the all-bonds charge minus the
open-bonds charge at the root is pointwise at most $2d$ times the terminal ghost imbalance.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem rootCharge_sub_le {d : ℕ} (hd : ∀ x, G.degree x ≤ d) (p : ℝ≥0) {h : ℝ} (hh : 0 ≤ h)
    (o : V) (ω : Sym2 V → Bool) : (p : ℝ) * rootCharge G h (fun _ => true) o ω -
      rootCharge G h id o ω ≤ (2 * d : ℝ) * ghostReward p h (terminalRecord G o ω) := by
  classical
  let K := finiteCarrier G o ω
  let T := touching G K
  let a := selectedCount T id ω
  have hT : selectedCount T (fun _ => true) ω = T.card := by simp [selectedCount]
  change (p : ℝ) * (2 * (selectedCount T (fun _ => true) ω : ℝ) * (hitFactor h T.card / K.card)) -
      2 * (a : ℝ) * (hitFactor h T.card / K.card) ≤
    (2 * d : ℝ) * (|((a : ℝ) - p*T.card)| * (hitFactor h T.card / T.card))
  rw [hT]
  by_cases ht : T.card = 0
  · have ho : a = 0 := Nat.eq_zero_of_le_zero ((Finset.card_filter_le ..).trans ht.le)
    simp [ho, ht]
  · have hvol : (T.card : ℝ) ≤ (d : ℝ) * K.card := by exact_mod_cast touching_card_le G hd K
    have ht' : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have hk : (0 : ℝ) < K.card := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d) hle]
    exact scaled_imbalance ht' hk (hitFactor_unit hh _).1 hvol

/-- **Integrability of the finite-cluster terminal reward.** On a countable locally finite graph
the bounded ghost imbalance of the actual finite carrier at the root $o$ is integrable.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem integrable_terminal_ghost [Countable V] (p : ℝ≥0) (hp : p ≤ 1) {h : ℝ} (hh : 0 ≤ h)
    (o : V) : Integrable (fun ω => ghostReward p h (terminalRecord G o ω))
      (bernoulliProductMeasure (E := Sym2 V) p hp) := by
  classical
  apply (integrable_const (1 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    apply measurable_on_carrier G o (fun K ω =>
      |(selectedCount (touching G K) id ω : ℝ) - p * (touching G K).card| *
        (hitFactor h (touching G K).card / (touching G K).card))
    intro K
    apply Measurable.mul _ measurable_const
    apply continuous_abs.measurable.comp
    apply Measurable.sub _ measurable_const
    simp only [selectedCount, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
      ((measurable_pi_apply i : Measurable fun ω : Sym2 V → Bool => ω i)
        (measurableSet_singleton true)) measurable_const measurable_const
  · exact .of_forall fun ω => (abs_of_nonneg (reward_unit p hp hh _).1).trans_le
      (reward_unit p hp hh _).2

end MathlibExt.Probability.PercolationLocality
