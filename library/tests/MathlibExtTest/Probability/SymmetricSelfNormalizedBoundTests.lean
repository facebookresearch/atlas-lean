/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SymmetricSelfNormalizedBound
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A time-uniform self-normalized bound for symmetric increments: tests

* An exact enumeration for Rademacher increments (`±1` with probability `1/2` each, so
  `V_t = t`): over all `2¹⁴` sign sequences, the proportion of those for which
  `S_t / (t + m) > x` for some `t ≤ 14` is compared with `exp(-2 m x²)`, for nine pairs `(m, x)`.
  It throws if the proportion exceeds the bound. This is a floating-point diagnostic of a
  finite-horizon event, which is contained in the event of the theorem.
* Closed checks: the bound for centred Gaussian increments with a common variance; the bound for
  increments with a common law invariant under negation; and the same bound for the event that
  `S_t > x (V_t + m)` for some `t`, which is the same event.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.SymmetricSelfNormalizedBound

/-- The proportion of the `2 ^ T` sign sequences of length `T` whose walk satisfies
`S_t > x (t + m)` for some `t ≤ T`. -/
private meta def rademacherProportion (T : Nat) (m x : Float) : Float := Id.run do
  let mut hits : Nat := 0
  for code in [0:2 ^ T] do
    let mut s : Float := 0
    let mut hit := false
    for t in [0:T] do
      s := s + (if (code >>> t) % 2 == 1 then 1 else -1)
      if s > x * ((t + 1).toFloat + m) then hit := true
    if hit then hits := hits + 1
  return hits.toFloat / (2 ^ T).toFloat

#eval do
  let mut checks := 0
  for (m, x) in [((1 : Float), (0.75 : Float)), (1, 0.5), (2, 0.5), (4, 0.25), (4, 0.5),
      (8, 0.25), (0.5, 0.9), (2, 0.75), (16, 0.2)] do
    let p := rademacherProportion 14 m x
    let b := Float.exp (-2 * m * x ^ 2)
    unless p ≤ b do
      throw (IO.userError s!"proportion {p} exceeds the bound {b} at m = {m}, x = {x}")
    checks := checks + 1
  IO.println s!"Rademacher increments: {checks} exact finite-horizon proportions below the bound"

/-- Centred Gaussian increments with a common variance. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (v : NNReal)
    (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 v) (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    μ {ω | ∃ t : ℕ,
        x < (∑ i ∈ Finset.range t, X i ω) / (∑ i ∈ Finset.range t, X i ω ^ 2 + m)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * x ^ 2)) := by
  refine measure_exists_lt_div_le_of_symmetric μ X hmeas hindep (fun i => ?_) m x hm hx
  rw [show (fun ω => -X i ω) = (fun y : ℝ => -y) ∘ X i from rfl,
    ← Measure.map_map measurable_neg (hmeas i), hlaw i, gaussianReal_map_neg, neg_zero]

/-- Increments with a common law `ν` invariant under negation. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (ν : Measure ℝ)
    (hν : ν.map (fun y => -y) = ν) (hlaw : ∀ i, μ.map (X i) = ν) (m x : ℝ) (hm : 0 ≤ m)
    (hx : 0 ≤ x) :
    μ {ω | ∃ t : ℕ,
        x < (∑ i ∈ Finset.range t, X i ω) / (∑ i ∈ Finset.range t, X i ω ^ 2 + m)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * x ^ 2)) := by
  refine measure_exists_lt_div_le_of_symmetric μ X hmeas hindep (fun i => ?_) m x hm hx
  rw [show (fun ω => -X i ω) = (fun y : ℝ => -y) ∘ X i from rfl,
    ← Measure.map_map measurable_neg (hmeas i), hlaw i, hν]

/-- The event that `S_t > x (V_t + m)` for some `t` has the same bound: for `m, x ≥ 0` it is the
event of the theorem, since `V_t + m = 0` forces `S_t = 0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (fun ω => -X i ω) = μ.map (X i)) (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    μ {ω | ∃ t : ℕ,
        x * (∑ i ∈ Finset.range t, X i ω ^ 2 + m) < ∑ i ∈ Finset.range t, X i ω} ≤
      ENNReal.ofReal (Real.exp (-2 * m * x ^ 2)) := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (measure_exists_lt_div_le_of_symmetric μ X hmeas hindep hsymm m x hm hx)
  obtain ⟨t, ht⟩ := hω
  refine ⟨t, ?_⟩
  have hV : 0 ≤ ∑ i ∈ Finset.range t, X i ω ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases (add_nonneg hV hm).eq_or_lt with h0 | hpos
  · -- `V_t + m = 0` forces every `X i ω` with `i < t` to vanish, so `S_t = 0`
    have hzero : ∀ i ∈ Finset.range t, X i ω = 0 := fun i hi => by
      have hVz : ∑ i ∈ Finset.range t, X i ω ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (X i ω)).1 hVz i hi)
    rw [Finset.sum_eq_zero hzero, ← h0, mul_zero] at ht
    exact absurd ht (lt_irrefl 0)
  · exact (lt_div_iff₀ hpos).2 ht

end MathlibExtTest.Probability.SymmetricSelfNormalizedBound
