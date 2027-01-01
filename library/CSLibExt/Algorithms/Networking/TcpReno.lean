/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Square-root laws for TCP Reno

For a single connection with a fixed round-trip time and loss probability, we solve
both versions of Kelly's fluid equilibrium equation. For comparison, we derive the
small-loss asymptotic of the throughput formula of Padhye, Firoiu, Towsley and Kurose.
In the second model the leading constant depends on the number of packets per acknowledgement.
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.TcpReno

open Filter Asymptotics
open scoped Topology

/-- With constant round-trip time `R > 0` and loss probability `0 < q < 1`, the unique
positive equilibrium rate of a single fluid TCP Reno connection is `√2 / (R * √q)` in
the small-loss approximation and `√(2 * (1 - q)) / (R * √q)` with the full increase term.
Here an equilibrium is a zero of the rate derivative `a / R² - x² q / 2`, where `x`
is the sending rate and `a` is respectively `1` or the success probability `1 - q`.

Source: [F. Kelly, *Mathematical modelling of the Internet*
(§4, (9)–(10) and (14)–(15), with m = 1)][kelly2001internet]. -/
theorem fluid_equilibrium_iff {R q : ℝ} (hR : 0 < R) (hq : q ∈ Set.Ioo 0 1) :
    (∀ x : ℝ, 0 < x ∧ 1 / R ^ 2 - 1 / 2 * x ^ 2 * q = 0 ↔ x = √2 / (R * √q)) ∧
    (∀ x : ℝ, 0 < x ∧ (1 - q) / R ^ 2 - 1 / 2 * x ^ 2 * q = 0 ↔
      x = √(2 * (1 - q)) / (R * √q)) := by
  have hq₀ := hq.1
  have solve (a : ℝ) (ha : 0 < a) (x : ℝ) :
      0 < x ∧ a / R ^ 2 - 1 / 2 * x ^ 2 * q = 0 ↔ x = √(2 * a) / (R * √q) := by
    have hpos : 0 < √(2 * a) / (R * √q) := by positivity
    have balance : a / R ^ 2 - 1 / 2 * x ^ 2 * q = 0 ↔ x ^ 2 = (√(2 * a) / (R * √q)) ^ 2 := by
      rw [sub_eq_zero, eq_comm, div_pow, mul_pow, Real.sq_sqrt hq₀.le,
        Real.sq_sqrt (by positivity)]
      field_simp
    rw [balance]
    constructor
    · exact fun ⟨hx, he⟩ => (sq_eq_sq₀ hx.le hpos.le).mp he
    · rintro rfl
      exact ⟨hpos, rfl⟩
  exact ⟨by simpa only [mul_one] using solve 1 one_pos, solve (1 - q) (sub_pos.mpr hq.2)⟩

/-- Throughput approximation for a saturated TCP Reno sender with only triple-duplicate
ACK loss indications and no receiver window limit. For mean round-trip time `R > 0`,
`b > 0` packets per ACK and conditional loss probability `p ∈ (0, 1)`, put `c = (2 + b) / 6`.
Then `X = c + √(2 b (1 - p) / (3 p) + c²)` estimates the mean number of rounds up to
and including the first loss in a period. The mean packet count `(1 - p) / p + 2 / b * X`
is divided by the mean period duration `R * (X + 1)`. Loss is conditional on being first
in a round or following a success. For all real inputs the formula uses `x / 0 = 0` and
`√x = 0` for negative `x`.

Source: [J. Padhye, V. Firoiu, D. Towsley and J. Kurose, *Modeling TCP Throughput:
A Simple Model and its Empirical Validation* (§2.1, (6), (11), (15) and (18))][padhye1998tcp]. -/
noncomputable def tripleDuplicateThroughput (R b p : ℝ) : ℝ :=
  let X := (2 + b) / 6 + √(2 * b * (1 - p) / (3 * p) + ((2 + b) / 6) ^ 2)
  ((1 - p) / p + 2 / b * X) / (R * (X + 1))

/-- For fixed mean round-trip time `R > 0` and `b > 0` packets per ACK, the throughput
formula for triple-duplicate ACKs differs from `√(3 / (2 * b)) / (R * √p)` by
`o(1 / √p)` as the conditional loss probability `p` tends to zero from the right.
This concerns the explicit approximation, not a sample-path limit of a stochastic process.

Source: [J. Padhye, V. Firoiu, D. Towsley and J. Kurose, *Modeling TCP Throughput:
A Simple Model and its Empirical Validation* (§2.1, (18)–(20))][padhye1998tcp]. -/
theorem tripleDuplicateThroughput_sub_isLittleO {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    (fun p => tripleDuplicateThroughput R b p - √(3 / (2 * b)) / (R * √p)) =o[𝓝[>] (0 : ℝ)]
      (fun p => 1 / √p) := by
  let c := (2 + b) / 6
  let X (p : ℝ) := c + √(2 * b * (1 - p) / (3 * p) + c ^ 2)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun p : ℝ => √p) (𝓝[>] 0) (𝓝 0) := by simpa using hp.sqrt
  -- Move the factor √p into the radical to remove the pole in the mean round count.
  have hx : Tendsto (fun p => √p * X p) (𝓝[>] 0) (𝓝 (√(2 * b / 3))) := by
    have h := (hs.mul_const c).add
      ((((hp.const_sub 1).const_mul (2 * b)).div_const 3).add (hp.mul_const (c ^ 2))).sqrt
    simp only [zero_mul, zero_add, sub_zero, mul_one, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    dsimp only [X]
    rw [mul_add, ← Real.sqrt_mul hp.le, mul_add, ← div_div, mul_div_cancel₀ _ hp.ne']
  -- Scale the mean packet count by p and the mean duration by √p.
  have hnum := (hp.const_sub 1).add ((hs.const_mul (2 / b)).mul hx)
  have hden := (hx.add hs).const_mul R
  simp only [sub_zero, mul_zero, zero_mul, add_zero] at hnum hden
  have ht : Tendsto (fun p => tripleDuplicateThroughput R b p * √p) (𝓝[>] 0)
      (𝓝 (√(3 / (2 * b)) / R)) := by
    rw [← inv_div (2 * b) 3, Real.sqrt_inv, inv_div_left, ← one_div]
    refine (hnum.div hden (by positivity)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    change (1 - p + 2 / b * √p * (√p * X p)) / (R * (√p * X p + √p)) =
      ((1 - p) / p + 2 / b * X p) / (R * (X p + 1)) * √p
    have hcount : 1 - p + 2 / b * √p * (√p * X p) = √p * (√p * ((1 - p) / p + 2 / b * X p)) := by
      rw [← mul_assoc (√p), Real.mul_self_sqrt hp.le, mul_add p, mul_div_cancel₀ _ hp.ne',
        mul_assoc (2 / b), ← mul_assoc (√p), Real.mul_self_sqrt hp.le, mul_left_comm (2 / b)]
    rw [hcount, ← mul_add_one, mul_left_comm R, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hp).ne',
      mul_div_assoc, mul_comm (√p)]
  apply isLittleO_of_tendsto'
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    exact fun h => absurd h (by positivity)
  have h := ht.sub_const (√(3 / (2 * b)) / R)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [div_div_eq_mul_div, div_one, sub_mul, ← div_div _ R (√p),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']

end Cslib.Algorithms.Networking.TcpReno
