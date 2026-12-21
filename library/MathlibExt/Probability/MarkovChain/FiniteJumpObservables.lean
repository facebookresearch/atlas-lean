/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite jump generators on observables

A jump channel has a state-dependent rate and destination. The generator is the rate-weighted
sum of increments; its product defect is the rate-weighted sum of products of increments.
These are algebraic identities, so nonnegative rates are needed only for the Markov interpretation.
-/

@[expose] public section

namespace FiniteJump

variable {I X : Type*} [Fintype I]

/-- Given finitely many channels, real rates `r x i` and destination states `J x i`, the operator
on a real observable `f` at `x` is `∑ i, r x i * (f (J x i) - f x)`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.3); the finite-channel abstraction is derived here. -/
def generator (r : X → I → ℝ) (J : X → I → X) (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, r x i * (f (J x i) - f x)

/-- For finite channels, arbitrary real rates and real observables `f,g`, the product defect
`L(fg) - f Lg - g Lf` equals `∑ i, rᵢ Δᵢf Δᵢg` at every state. No sign assumptions are needed.
Sources: general jump-product identity derived here from the form of the generator in
Yu-Ting Chen, arXiv:2010.06025v3, (2.3). -/
theorem generator_mul_sub (r : X → I → ℝ) (J : X → I → X) (f g : X → ℝ) (x : X) :
    generator r J (fun y => f y * g y) x - f x * generator r J g x - g x * generator r J f x =
      ∑ i, r x i * (f (J x i) - f x) * (g (J x i) - g x) := by
  simp only [generator, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- For a finite state space, replacing coordinate `x` of `ξ` by `s` changes the weighted sum
of `f ∘ ξ` by `π x * (f s - f (ξ x))`, for arbitrary real weights `π` and observable `f`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.4), (3.4); generalized here. -/
theorem weighted_sum_update [DecidableEq I] {S : Type*} (π : I → ℝ) (f : S → ℝ)
    (ξ : I → S) (x : I) (s : S) :
    (∑ y, π y * f (Function.update ξ x s y)) - (∑ y, π y * f (ξ y)) = π x * (f s - f (ξ x)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · simp [mul_sub]
  · intro y _ h
    simp [Function.update_of_ne h]
  · simp

/-- If `1 - w*a ≠ 0`, then `q*(1-w*b)/(1-w*a)` has constant term `q`, linear term
`w*q*(a-b)`, and exact remainder `w²*q*a*(a-b)/(1-w*a)` for arbitrary real `q,w,a,b`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (3.8); the explicit remainder is derived here. -/
theorem tilted_ratio_expansion (q w a b : ℝ) (h : 1 - w * a ≠ 0) :
    q * (1 - w * b) / (1 - w * a) = q + w * q * (a - b) +
      w ^ 2 * q * a * (a - b) / (1 - w * a) := by
  field_simp [h]
  ring

end FiniteJump
