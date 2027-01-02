/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LightTailUrn
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-!
# An infinite alphabet and a sharp one-draw error

Positive-rate Poisson labels have successive mass ratio $\lambda/(k+1)$. A separate example
puts all probability on label one: with one draw the occupied set is not a prefix beginning
at zero, so the finite interface error bound can be attained.
-/

namespace MathlibExtTest.LightTailUrn

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.LightTailUrn Filter
open scoped Topology NNReal

private lemma ratio (r : ℝ≥0) (hr : 0 < r) (k : ℕ) :
    (poissonMeasure r).real {k + 1} / (poissonMeasure r).real {k} = r / ((k : ℝ) + 1) := by
  have h : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp [h, Real.exp_ne_zero, Nat.factorial_ne_zero]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : ℕ → Ω → ℕ)
    (hi : iIndepFun X μ) (r : ℝ≥0) (hr : 0 < r)
    (hx : ∀ i, MeasurePreserving (X i) μ (poissonMeasure r)) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (fun n ↦ μ.real {ω |
      (poissonMeasure r).real (occupied X n ω : Set ℕ)ᶜ ∈
        ({(poissonMeasure r).real (Set.Ioi (u n)),
          (poissonMeasure r).real (Set.Ioi (u n + 1))} : Set ℝ)})
          atTop (𝓝 1) := by
  apply missingMass_two_tails _ _ hi hx (fun k ↦ poissonMeasure_real_singleton_pos k hr)
  simp_rw [ratio r hr]
  simpa [Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).comp (tendsto_add_atTop_nat 1)

-- The actual set is {1}, not {0,1}; the one-label mixture at k=1 assigns it no mass.
example : let ν := Measure.dirac (1 : ℕ)
    let X := fun (_ : ℕ) (_ : Unit) ↦ 1
    let μ := Measure.dirac ()
    μ.real {ω | occupied X 1 ω ≠ range 1 ∧ occupied X 1 ω ≠ range 2} = 1 ∧
      (∑ j ∈ range 1, (1 - ν.real {j}) ^ 1) + (1 : ℝ) * ν.real (Set.Ici 2) = 1 := by
  dsimp only
  have h₁ : ({1} : Finset ℕ) ≠ range 1 := by decide
  have h₂ : ({1} : Finset ℕ) ≠ range 2 := by decide
  norm_num [occupied, h₁, h₂, measureReal_def, Measure.dirac_apply, Set.indicator_apply]

-- Two fair draws: the shorter proxy prefix has weight 1/4, the longer one 3/4.
-- The true longer prefix has weight 2/4: the missing 1/4 is precisely the bad outcome (1,1).
private def twoDraws (i : ℕ) (ω : Fin 4) : ℕ := if i = 0 then ω.val / 2 else ω.val % 2

example : let outcomes := univ (α := Fin 4)
    (outcomes.filter fun ω => 1 ∉ occupied twoDraws 2 ω).card = 1 ∧
    (outcomes.filter fun ω => occupied twoDraws 2 ω = range 2).card = 2 ∧
    (outcomes.filter fun ω => occupied twoDraws 2 ω ≠ range 1 ∧
      occupied twoDraws 2 ω ≠ range 2).card = 1 := by decide +kernel

end MathlibExtTest.LightTailUrn
