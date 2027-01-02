/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turnover of a fixed population on the line

One time step chooses a uniform ordered pair of different labels and replaces the first
position by the second plus an independent offset. Positions are in the original units;
linear contrasts are divided by the square root of the number of particles.

Source: Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a
continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical,
Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>;
numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Corollary 5.2
(not read; unverified).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Domains.Biology.PatternFormation.ActinTurnover

noncomputable section

variable {N : ℕ}

/-- An offset law is symmetric about zero, with mean zero and finite positive variance. -/
def IsOffset (η : ProbabilityMeasure ℝ) : Prop :=
  (η : Measure ℝ).map (fun x => -x) = η ∧ (∫ x, x ∂(η : Measure ℝ)) = 0 ∧
    Integrable (fun x => x ^ 2) (η : Measure ℝ) ∧ 0 < ∫ x, x ^ 2 ∂(η : Measure ℝ)

/-- The new configuration when label `i` copies label `j` with displacement `z.2`. -/
def replace (i j : Fin N) (z : (Fin N → ℝ) × ℝ) (k : Fin N) : ℝ :=
  if k = i then z.1 j + z.2 else z.1 k

/-- Replacing one position is measurable in the configuration and the displacement. -/
theorem measurable_replace (i j : Fin N) : Measurable (replace i j) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k = i <;> simp only [replace, h, ite_true, ite_false] <;> fun_prop

/-- The one-step law for a given ordered pair, with the offset independent of the input. -/
def pairLaw (η : ProbabilityMeasure ℝ) (q : ProbabilityMeasure (Fin N → ℝ))
    (i j : Fin N) : Measure (Fin N → ℝ) :=
  ((q : Measure _).prod (η : Measure ℝ)).map (replace i j)

/-- Each conditional update has total probability one. -/
instance pairLaw_probability (η : ProbabilityMeasure ℝ) (q : ProbabilityMeasure (Fin N → ℝ))
    (i j : Fin N) : IsProbabilityMeasure (pairLaw η q i j) := by
  constructor
  rw [pairLaw, Measure.map_apply (measurable_replace i j) MeasurableSet.univ]
  simp

/-- Turnover for `N ≥ 2`: average the updated laws uniformly over ordered distinct pairs. -/
def step (hN : 2 ≤ N) (η : ProbabilityMeasure ℝ) (q : ProbabilityMeasure (Fin N → ℝ)) :
    ProbabilityMeasure (Fin N → ℝ) :=
  ⟨((N : ℝ≥0∞) * ↑(N - 1))⁻¹ • ∑ i, ∑ j ∈ univ.erase i, pairLaw η q i j, by
    have h₁ : 0 < N := by omega
    have h₂ : 0 < N - 1 := by omega
    constructor
    simp only [_root_.smul_apply, _root_.sum_apply, measure_univ, sum_const,
      nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

/-- Distribution at time `t` from an arbitrary initial configuration law `q`, using fresh
independent draws from the fixed offset law `η` at each step. -/
def law (hN : 2 ≤ N) (η : ProbabilityMeasure ℝ) (q : ProbabilityMeasure (Fin N → ℝ))
    (t : ℕ) : ProbabilityMeasure (Fin N → ℝ) :=
  (step hN η)^[t] q

/-- For `N ≥ 2` and a measurable complex-valued function `f` with `‖f x‖ ≤ 1` for every `x`,
its integral against the next law is the average of the conditional integrals over all
ordered pairs of distinct labels. -/
theorem step_integral (hN : 2 ≤ N) (η : ProbabilityMeasure ℝ)
    (q : ProbabilityMeasure (Fin N → ℝ)) (f : (Fin N → ℝ) → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    (N : ℂ) * (N - 1 : ℂ) * (∫ x, f x ∂(step hN η q : Measure _)) =
      ∑ i, ∑ j ∈ univ.erase i, ∫ x, f x ∂pairLaw η q i j := by
  have h₁ : 0 < N := by omega
  have h₂ : 0 < N - 1 := by omega
  have h : ∀ i j, Integrable f (pairLaw η q i j) := fun _ _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  change (N : ℂ) * (N - 1 : ℂ) * (∫ x, f x ∂(((N : ℝ≥0∞) * ↑(N - 1))⁻¹ •
    ∑ i, ∑ j ∈ univ.erase i, pairLaw η q i j)) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_finsetSum_measure.mpr fun j _ => h i j)]
  simp_rw [integral_finsetSum_measure (fun j _ => h _ j)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  have he : (N : ℂ) - 1 = ↑(N - 1) := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [he]
  exact mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne')
    (Nat.cast_ne_zero.mpr h₂.ne')) _

variable {ι : Type*}

/-- A linear contrast on a finite set of labels `e i`, with the population scaling. -/
def contrast (s : Finset ι) (a : ι → ℝ) (e : ι → Fin N) (x : Fin N → ℝ) : ℝ :=
  (∑ i ∈ s, a i * x (e i)) / Real.sqrt N

/-- The complex exponential of a scaled contrast. -/
def phase (s : Finset ι) (a : ι → ℝ) (e : ι → Fin N) (x : Fin N → ℝ) : ℂ :=
  Complex.exp (contrast s a e x * Complex.I)

/-- The phase is continuous in the input configuration. -/
theorem continuous_phase (s : Finset ι) (a : ι → ℝ) (e : ι → Fin N) :
    Continuous (phase s a e) := by unfold phase contrast; fun_prop

/-- Expected phase, with distinct labels required only in the recursion. -/
def transform (q : ProbabilityMeasure (Fin N → ℝ)) (s : Finset ι) (a : ι → ℝ)
    (e : ι → Fin N) : ℂ := ∫ x, phase s a e x ∂(q : Measure _)

/-- Expected phases have modulus at most one. -/
theorem norm_transform_le (q : ProbabilityMeasure (Fin N → ℝ)) (s : Finset ι)
    (a : ι → ℝ) (e : ι → Fin N) : ‖transform q s a e‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [phase]

end

end Domains.Biology.PatternFormation.ActinTurnover
