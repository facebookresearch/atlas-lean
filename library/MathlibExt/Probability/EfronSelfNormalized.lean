/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.LearningTheory.Rademacher

/-!
# Efron's self-normalized inequality for symmetric summands

For independent real random variables `X₁, …, Xₙ` with symmetric laws, the sum exceeds
`x` times the square root of the sum of squares with probability at most `exp (-x² / 2)`, for
every `x ≥ 0`, without any moment assumption.

## Main results

* `ProbabilityTheory.measureReal_pi_mul_sqrt_sum_sq_lt_sum_le`: the inequality for the
  coordinates of a product of symmetric probability measures on `ℝ`.
* `ProbabilityTheory.measureReal_mul_sqrt_sum_sq_lt_sum_le`: the same for independent random
  variables with symmetric laws.

## Implementation notes

Changing the signs of any set of coordinates preserves a product of symmetric laws, so the
probability of the event is the average over the `2ⁿ` sign vectors of the probability of the event
for the signed coordinates. The sum of squares does not change under the signs, and for a fixed
point the proportion of sign vectors in the event is at most `exp (-x² / 2)`, by the exponential
moment of a Rademacher sum (`MathlibExt.Probability.Rademacher.mgf_vec_le`) and Markov's inequality
at the parameter `x / √(∑ yᵢ²)`. The inequality is strict: with all `Xᵢ = 0` the non-strict event
has probability `1`.

## References

* B. Efron, *Student's t-test under symmetry conditions*, Journal of the American Statistical
  Association 64 (1969) (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real
open MathlibExt.Probability.Rademacher (mgf_vec_le)

namespace ProbabilityTheory

-- Efron's inequality for the coordinates of a product of symmetric probability measures.
theorem measureReal_pi_mul_sqrt_sum_sq_lt_sum_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, (μ i).map (fun x ↦ -x) = μ i) {x : ℝ}
    (hx : 0 ≤ x) :
    (Measure.pi μ).real {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, y i} ≤
      exp (-(x ^ 2 / 2)) := by
  set P := Measure.pi μ with hP
  set A := {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, y i} with hA_def
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  -- Changing the signs of coordinates preserves `P`.
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let φ : (Fin n → Bool) → (Fin n → ℝ) → Fin n → ℝ := fun s y i ↦ sgn (s i) * y i
  have hφ : ∀ s, MeasurePreserving (φ s) P P := fun s ↦ by
    refine measurePreserving_pi μ μ (f := fun i y ↦ sgn (s i) * y) fun i ↦ ?_
    by_cases hs : s i
    · have h1 : (fun y : ℝ ↦ sgn (s i) * y) = id := funext fun y ↦ by simp [sgn, hs]
      rw [h1]
      exact MeasurePreserving.id (μ i)
    · have h1 : (fun y : ℝ ↦ sgn (s i) * y) = fun y ↦ -y := funext fun y ↦ by simp [sgn, hs]
      rw [h1]
      exact ⟨measurable_neg, hμ i⟩
  have hφA : ∀ s, MeasurableSet (φ s ⁻¹' A) := fun s ↦ (hφ s).measurable hA
  -- For each point, the proportion of sign vectors in the event is at most `exp (-x² / 2)`.
  have hpt : ∀ y : Fin n → ℝ,
      ∑ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ≤
        2 ^ n * exp (-(x ^ 2 / 2)) := by
    intro y
    have hsq : ∀ s : Fin n → Bool, ∑ i, φ s y i ^ 2 = ∑ i, y i ^ 2 := fun s ↦
      Finset.sum_congr rfl fun i _ ↦ by by_cases hs : s i <;> simp [φ, sgn, hs]
    have hmem : ∀ s : Fin n → Bool, φ s y ∈ A ↔
        x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, sgn (s i) * y i := fun s ↦ by
      change x * Real.sqrt (∑ i, φ s y i ^ 2) < ∑ i, φ s y i ↔ _
      rw [hsq s]
    set V := ∑ i, y i ^ 2 with hV
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rcases hV0.eq_or_lt with hV0' | hVpos
    · -- All coordinates vanish, so no sign vector is in the event.
      have hy : ∀ i, y i = 0 := fun i ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (y j))).1 hV0'.symm i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have h0 : ∀ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y = 0 := fun s ↦ by
        refine Set.indicator_of_notMem (fun h ↦ ?_) _
        have h' := (hmem s).1 h
        simp [hy, ← hV0'] at h'
      simp only [h0, Finset.sum_const_zero]
      positivity
    · set r := Real.sqrt V with hr
      have hrpos : 0 < r := Real.sqrt_pos.2 hVpos
      set t := x / r with ht
      have htx : t * (x * r) = x ^ 2 := by rw [ht]; field_simp
      have hind : ∀ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ≤
          exp (-x ^ 2) * exp (t * ∑ i, (if s i then (1 : ℝ) else -1) * y i) := by
        intro s
        rw [← exp_add]
        by_cases h : φ s y ∈ A
        · rw [Set.indicator_of_mem (show y ∈ φ s ⁻¹' A from h)]
          have hlt := (hmem s).1 h
          refine one_le_exp ?_
          have : t * (x * r) ≤ t * ∑ i, (if s i then (1 : ℝ) else -1) * y i :=
            mul_le_mul_of_nonneg_left hlt.le (div_nonneg hx hrpos.le)
          linarith
        · rw [Set.indicator_of_notMem (show y ∉ φ s ⁻¹' A from h)]
          exact (exp_pos _).le
      calc ∑ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y
          ≤ ∑ s : Fin n → Bool,
              exp (-x ^ 2) * exp (t * ∑ i, (if s i then (1 : ℝ) else -1) * y i) :=
            Finset.sum_le_sum fun s _ ↦ hind s
        _ = exp (-x ^ 2) *
              ∑ s : Fin n → Bool, exp (t * ∑ i, (if s i then (1 : ℝ) else -1) * y i) := by
            rw [Finset.mul_sum]
        _ ≤ exp (-x ^ 2) * (2 ^ n * exp (t ^ 2 * r ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left
              (mgf_vec_le t r y (by rw [hr, Real.sq_sqrt hV0])) (exp_pos _).le
        _ = 2 ^ n * exp (-(x ^ 2 / 2)) := by
            have : t ^ 2 * r ^ 2 = x ^ 2 := by rw [ht]; field_simp
            rw [this, mul_left_comm, ← exp_add]
            congr 2
            ring
  -- Average the event over the sign vectors and integrate the pointwise bound.
  have hint : ∀ s : Fin n → Bool,
      Integrable ((φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) P := fun s ↦
    (integrable_const (1 : ℝ)).indicator (hφA s)
  have hsum : ∫ y, ∑ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ∂P =
      2 ^ n * P.real A := by
    rw [integral_finsetSum _ fun s _ ↦ hint s]
    have : ∀ s : Fin n → Bool,
        ∫ y, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ∂P = P.real A := fun s ↦ by
      rw [integral_indicator_const _ (hφA s), smul_eq_mul, mul_one,
        (hφ s).measureReal_preimage hA.nullMeasurableSet]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : 2 ^ n * P.real A ≤ 2 ^ n * exp (-(x ^ 2 / 2)) := by
    rw [← hsum]
    calc ∫ y, ∑ s : Fin n → Bool, (φ s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ∂P
        ≤ ∫ _y, (2 : ℝ) ^ n * exp (-(x ^ 2 / 2)) ∂P :=
          integral_mono (integrable_finsetSum _ fun s _ ↦ hint s) (integrable_const _) hpt
      _ = 2 ^ n * exp (-(x ^ 2 / 2)) := by simp
  exact le_of_mul_le_mul_left hle (by positivity)

/-- **Efron's self-normalized inequality.** Let $X_1, \dots, X_n$ be independent real random
variables, each with a symmetric law: $-X_i$ has the same law as $X_i$. No moment is assumed.
Then for every $x \ge 0$,
$$\mathbb P\Bigl(\sum_{i=1}^n X_i > x \sqrt{\textstyle\sum_{i=1}^n X_i^2}\Bigr) \le
  e^{-x^2/2}.$$

Source: derived here. Background: B. Efron, *Student's t-test under symmetry conditions*, Journal
of the American Statistical Association 64 (1969) (not read; unverified). -/
theorem measureReal_mul_sqrt_sum_sq_lt_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hind : iIndepFun X μ) (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i)) {x : ℝ}
    (hx : 0 ≤ x) :
    μ.real {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < ∑ i, X i ω} ≤ exp (-(x ^ 2 / 2)) := by
  -- Independence makes `μ` a probability measure.
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hlaw : μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i)) :=
    hind.map_fun_eq_pi_map hX
  have hA : MeasurableSet {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, y i} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hpre : μ.real {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < ∑ i, X i ω} =
      (μ.map (fun ω i ↦ X i ω)).real
        {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, y i} := by
    rw [map_measureReal_apply_of_aemeasurable (AEMeasurable.of_eval hX) hA]
    rfl
  rw [hpre, hlaw]
  exact measureReal_pi_mul_sqrt_sum_sq_lt_sum_le _ hsymm hx

end ProbabilityTheory
