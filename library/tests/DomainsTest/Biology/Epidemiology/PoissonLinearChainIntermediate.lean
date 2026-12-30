/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PoissonLinearChainIntermediate
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Intermediate sub-states on concrete instances

Both rates equal $1$, there is no inflow and $x_0 = 1$.

* One event on each clock ($k_0 = k_1 = 1$): the base sub-state is $x_{0(1,1)}(t) = e^{-2t}$ and
  the dwell-time-preserving intermediate sub-state is $x_{I1}(t) = e^{-t} - e^{-2t}$. The examples
  check that these solve the equations, that the amount in X is then the survival function
  $e^{-t}$ of the first event time with rate $1$, and that the same $x_{I1}$, read as a one-stage
  resetting chain with rate $1$, satisfies the mean-field equation of the intermediate state.
* Two events on each clock ($k_0 = k_1 = 2$), the page's example in which $x_{0(1,2)}$ feeds
  $x_{I1}$ and $x_{0(2,2)}$ feeds $x_{I2}$: the base sub-states are $x_{0(1,1)}(t) = e^{-2t}$,
  $x_{0(1,2)}(t) = x_{0(2,1)}(t) = t e^{-2t}$ and $x_{0(2,2)}(t) = t^2 e^{-2t}$, and the preserving
  sub-states are $x_{I1}(t) = e^{-t} - (1 + t) e^{-2t}$ and
  $x_{I2}(t) = t e^{-t} - (t^2 + t) e^{-2t}$. The examples check that these solve the equations
  and that the amount in X is then the survival function $(1 + t) e^{-t}$ of the second event time
  with rate $1$.
-/

namespace DomainsTest.Biology.Epidemiology.PoissonLinearChainIntermediate

open MeasureTheory
open scoped BigOperators
open Domains.Biology.Epidemiology.PoissonLinearChain
open Domains.Biology.Epidemiology.PoissonLinearChainIntermediate

private noncomputable def unit : EventTime where
  r := fun _ => 1
  k := 1
  one_le_k := le_rfl
  r_nonneg := fun _ _ => zero_le_one
  intervalIntegrable_r := fun _ _ => intervalIntegrable_const

private noncomputable def P : Params where
  IX := fun _ => 0
  x₀ := 1
  T₀ := unit
  T₁ := unit
  IX_nonneg := fun _ _ => le_rfl
  intervalIntegrable_IX := fun _ _ => intervalIntegrable_const
  x₀_nonneg := zero_le_one

private noncomputable def base : ℕ → ℕ → ℝ → ℝ := fun _ _ t => Real.exp (-(2 * t))

private noncomputable def interm : ℕ → ℝ → ℝ := fun _ t => Real.exp (-t) - Real.exp (-(2 * t))

private theorem hasDerivAt_base (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(2 * t))) (-(2 * Real.exp (-(2 * t)))) t := by
  have h : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) t := by
    convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).neg using 1
    ring
  exact h.exp.congr_deriv (by ring)

private theorem hasDerivAt_interm (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-t) - Real.exp (-(2 * t)))
      (Real.exp (-(2 * t)) - (Real.exp (-t) - Real.exp (-(2 * t)))) t :=
  ((hasDerivAt_neg' t).exp.sub (hasDerivAt_base t)).congr_deriv (by ring)

private theorem baseGrid : BaseGrid P base := by
  rw [baseGrid_iff]
  intro a b ha hak hb hbk
  obtain rfl : a = 1 := le_antisymm hak ha
  obtain rfl : b = 1 := le_antisymm hbk hb
  refine ⟨by simp [base, P], fun T _ => ?_, Filter.Eventually.of_forall fun t => ?_⟩
  · exact (by fun_prop : ContDiff ℝ 1 fun t : ℝ => Real.exp (-(2 * t))).contDiffOn
      |>.absolutelyContinuousOnInterval
  · show HasDerivAt (fun t => Real.exp (-(2 * t))) _ t
    refine (hasDerivAt_base t).congr_deriv ?_
    simp [base, P, unit]
    ring

private theorem preservingChain : PreservingChain P base interm := by
  rw [preservingChain_iff]
  intro k hk hkk
  obtain rfl : k = 1 := le_antisymm hkk hk
  refine ⟨by simp [interm], fun T _ => ?_, Filter.Eventually.of_forall fun t => ?_⟩
  · exact (by fun_prop : ContDiff ℝ 1 fun t : ℝ => Real.exp (-t) - Real.exp (-(2 * t))).contDiffOn
      |>.absolutelyContinuousOnInterval
  · show HasDerivAt (fun t => Real.exp (-t) - Real.exp (-(2 * t))) _ t
    refine (hasDerivAt_interm t).congr_deriv ?_
    simp [base, interm, P, unit]

-- The amount in X is the survival function of the first event time with rate `1`.
example (t : ℝ) (ht : 0 ≤ t) :
    base 1 1 t + interm 1 t = survival (fun _ => 1) 1 t 0 := by
  have h := ((intermediate_subStates P baseGrid).2.2 interm preservingChain t ht).2.1
  simpa [P, unit] using h

-- The amount in X is `e^{-t}`.
example (t : ℝ) : base 1 1 t + interm 1 t = Real.exp (-t) := by
  simp [base, interm]

-- The same amount, as a one-stage resetting chain with rate `1`, satisfies the mean-field
-- equation of the intermediate state.
example (t : ℝ) (ht : 0 ≤ t) : interm 1 t = ∫ s in 0..t,
    P.T₁.r s * (∑ a ∈ Finset.Icc 1 P.T₀.k, base a P.T₁.k s) * survival unit.r unit.k t s := by
  refine ((intermediate_subStates P baseGrid).1 unit).1 (interm 1) |>.2 ⟨interm, ?_, ?_⟩ t ht
  · refine ⟨⟨by simp [interm], fun T _ => ?_, Filter.Eventually.of_forall fun s => ?_⟩,
      fun j hj hj1 => absurd (hj.trans hj1) (by norm_num [unit])⟩
    · exact (by fun_prop : ContDiff ℝ 1 fun t : ℝ => Real.exp (-t) - Real.exp (-(2 * t)))
        |>.contDiffOn.absolutelyContinuousOnInterval
    · show HasDerivAt (fun t => Real.exp (-t) - Real.exp (-(2 * t))) _ s
      refine (hasDerivAt_interm s).congr_deriv ?_
      simp [base, interm, P, unit]
  · intro s _
    change _ = ∑ j ∈ Finset.Icc 1 1, interm j s
    simp

/-! ### Two events on each clock -/

private noncomputable def two : EventTime where
  r := fun _ => 1
  k := 2
  one_le_k := one_le_two
  r_nonneg := fun _ _ => zero_le_one
  intervalIntegrable_r := fun _ _ => intervalIntegrable_const

private noncomputable def P₂ : Params where
  IX := fun _ => 0
  x₀ := 1
  T₀ := two
  T₁ := two
  IX_nonneg := fun _ _ => le_rfl
  intervalIntegrable_IX := fun _ _ => intervalIntegrable_const
  x₀_nonneg := zero_le_one

private noncomputable def base₂ (a b : ℕ) (t : ℝ) : ℝ :=
  if a = 1 ∧ b = 1 then Real.exp (-(2 * t))
  else if a = 2 ∧ b = 2 then t ^ 2 * Real.exp (-(2 * t)) else t * Real.exp (-(2 * t))

private noncomputable def interm₂ (k : ℕ) (t : ℝ) : ℝ :=
  if k = 1 then Real.exp (-t) - (1 + t) * Real.exp (-(2 * t))
  else t * Real.exp (-t) - (t ^ 2 + t) * Real.exp (-(2 * t))

private theorem hasDerivAt_lin (t : ℝ) :
    HasDerivAt (fun t => t * Real.exp (-(2 * t)))
      (Real.exp (-(2 * t)) - 2 * (t * Real.exp (-(2 * t)))) t :=
  ((hasDerivAt_id' t).mul (hasDerivAt_base t)).congr_deriv (by ring)

private theorem hasDerivAt_sq (t : ℝ) :
    HasDerivAt (fun t => t ^ 2 * Real.exp (-(2 * t)))
      (2 * (t * Real.exp (-(2 * t))) - 2 * (t ^ 2 * Real.exp (-(2 * t)))) t :=
  ((hasDerivAt_pow 2 t).mul (hasDerivAt_base t)).congr_deriv (by norm_num; ring)

private theorem hasDerivAt_y₁ (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-t) - (1 + t) * Real.exp (-(2 * t)))
      (t * Real.exp (-(2 * t)) - (Real.exp (-t) - (1 + t) * Real.exp (-(2 * t)))) t :=
  ((hasDerivAt_neg' t).exp.sub (((hasDerivAt_id' t).const_add 1).mul
    (hasDerivAt_base t))).congr_deriv (by ring)

private theorem hasDerivAt_y₂ (t : ℝ) :
    HasDerivAt (fun t => t * Real.exp (-t) - (t ^ 2 + t) * Real.exp (-(2 * t)))
      (t ^ 2 * Real.exp (-(2 * t)) + (Real.exp (-t) - (1 + t) * Real.exp (-(2 * t))) -
        (t * Real.exp (-t) - (t ^ 2 + t) * Real.exp (-(2 * t)))) t :=
  (((hasDerivAt_id' t).mul (hasDerivAt_neg' t).exp).sub
    (((hasDerivAt_pow 2 t).add (hasDerivAt_id' t)).mul (hasDerivAt_base t))).congr_deriv
    (by norm_num; ring)

private theorem base₂_one_one : base₂ 1 1 = fun t => Real.exp (-(2 * t)) :=
  funext fun t => by simp [base₂]

private theorem base₂_one_two : base₂ 1 2 = fun t => t * Real.exp (-(2 * t)) :=
  funext fun t => by simp [base₂]

private theorem base₂_two_one : base₂ 2 1 = fun t => t * Real.exp (-(2 * t)) :=
  funext fun t => by simp [base₂]

private theorem base₂_two_two : base₂ 2 2 = fun t => t ^ 2 * Real.exp (-(2 * t)) :=
  funext fun t => by simp [base₂]

private theorem interm₂_one :
    interm₂ 1 = fun t => Real.exp (-t) - (1 + t) * Real.exp (-(2 * t)) :=
  funext fun t => by simp [interm₂]

private theorem interm₂_two :
    interm₂ 2 = fun t => t * Real.exp (-t) - (t ^ 2 + t) * Real.exp (-(2 * t)) :=
  funext fun t => by simp [interm₂]

private theorem baseGrid₂ : BaseGrid P₂ base₂ := by
  rw [baseGrid_iff]
  intro a b ha hak hb hbk
  have hak' : a ≤ 2 := hak
  have hbk' : b ≤ 2 := hbk
  interval_cases a <;> interval_cases b <;>
    simp only [base₂_one_one, base₂_one_two, base₂_two_one, base₂_two_two, P₂, two,
      Nat.add_one_sub_one] <;> norm_num
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      Real.exp (-(2 * t))).contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_base t).congr_deriv (by ring)⟩
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      t * Real.exp (-(2 * t))).contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_lin t).congr_deriv (by ring)⟩
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      t * Real.exp (-(2 * t))).contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_lin t).congr_deriv (by ring)⟩
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      t ^ 2 * Real.exp (-(2 * t))).contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_sq t).congr_deriv (by ring)⟩

-- The entry positions: `x_{0(1,2)}` feeds `x_{I1}` and `x_{0(2,2)}` feeds `x_{I2}`.
private theorem preservingChain₂ : PreservingChain P₂ base₂ interm₂ := by
  rw [preservingChain_iff]
  intro k hk hkk
  have hkk' : k ≤ 2 := hkk
  interval_cases k <;>
    simp only [base₂_one_two, base₂_two_two, interm₂_one, interm₂_two, P₂, two,
      Nat.add_one_sub_one] <;> norm_num
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      Real.exp (-t) - (1 + t) * Real.exp (-(2 * t))).contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_y₁ t).congr_deriv (by ring)⟩
  · refine ⟨by simp, fun T _ => (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      t * Real.exp (-t) - (t ^ 2 + t) * Real.exp (-(2 * t))).contDiffOn
        |>.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t => (hasDerivAt_y₂ t).congr_deriv (by ring)⟩

-- The amount in X is the survival function of the second event time with rate `1`.
example (t : ℝ) (ht : 0 ≤ t) :
    (∑ a ∈ Finset.Icc 1 2, ∑ b ∈ Finset.Icc 1 2, base₂ a b t) +
        ∑ k ∈ Finset.Icc 1 2, interm₂ k t = survival (fun _ => 1) 2 t 0 := by
  have h := ((intermediate_subStates P₂ baseGrid₂).2.2 interm₂ preservingChain₂ t ht).2.1
  simpa [P₂, two] using h

-- The amount in X is `(1 + t) e^{-t}`.
example (t : ℝ) :
    (∑ a ∈ Finset.Icc 1 2, ∑ b ∈ Finset.Icc 1 2, base₂ a b t) +
        ∑ k ∈ Finset.Icc 1 2, interm₂ k t = (1 + t) * Real.exp (-t) := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]
  simp [base₂, interm₂]
  ring

end DomainsTest.Biology.Epidemiology.PoissonLinearChainIntermediate
