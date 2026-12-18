/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The invasion-time recursion of the adaptive-walk limit

Kraut and Bovier show that the high-frequency-mutation limit of a deterministic Lotka–Volterra
mutation system, on the time scale `ln (1/μ)`, jumps between Lotka–Volterra equilibria of coexisting
types. The next resident is chosen by an invasion time computed from the `μ`-exponents `ρ_y` of the
type sizes and the invasion fitnesses `f_y` against the current residents.

This module formalizes the one-step arithmetic of that recursion at a finite invasion, over a finite
type space with a distance `d` (the Hamming distance on the hypercube in the source). It does not
model the iterated process or the choice of the invader: `invasionStep` assumes some type has
positive fitness (otherwise the source sets the next invasion time to infinity), the minimum is
valid with ties although the source needs a unique minimizer to continue, and `d` is an arbitrary
input — no symmetry or triangle law is used, and only the zero-exponent lemma needs `d z z = 0`.
The same definitions cover finite directed path costs where those are finite; unreachable pairs are
not modeled. The locators below are those of the preprint arXiv:1810.13188v1; the numbering of the
journal version was not verified.

* `invasionFitness`: `f_y = r y − ∑_{x ∈ residents} α y x ξ̄ x`.
* `invasionStep`: the step `Δ = min_{y : f_y > 0} ρ_y / f_y`.
* `exponentStep`: the update `ρ'_y = min_z (ρ_z + d z y − Δ f_z)`.
* `exponentStep_nonneg`: the new exponents stay nonnegative.
* `exponentStep_invader`: the minimizer `y*` of the invasion step reaches exponent `0`.

The Lotka–Volterra equilibria, the initial condition, the convergence theorem for the rescaled
process and the construction of the jump process need an analysis of the ODE system that this module
does not contain; they are left as follow-up work and are not stated here.

## References

* A. Kraut and A. Bovier, "From adaptive dynamics to adaptive walks", J. Math. Biol. 79 (2019)
  1699–1747 (preprint arXiv:1810.13188v1), §3.1 Definition 3.4 and §3.2 Eqs. (3.14)–(3.18)
  (the invasion fitness, the invasion times and the exponents).
-/

open Finset

namespace Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion

variable {V : Type*} [Fintype V]

/-- The invasion fitness `f_{y, x} = r y − ∑_{x' ∈ residents} α y x' ξ̄ x'` of type `y` against the
resident set `residents` at its Lotka–Volterra equilibrium `ξ̄`, with growth rates `r` and
competition kernel `α`.

Source: A. Kraut and A. Bovier, "From adaptive dynamics to adaptive walks", J. Math. Biol. 79 (2019)
1699–1747, arXiv:1810.13188v1 §3.1, Definition 3.4 (the invasion fitness). -/
noncomputable def invasionFitness (r : V → ℝ) (α : V → V → ℝ) (residents : Finset V) (ξ : V → ℝ)
    (y : V) : ℝ :=
  r y - ∑ x ∈ residents, α y x * ξ x

/-- The invasion step `Δ = min_{y : f y > 0} ρ y / f y` over the types with positive invasion
fitness, given the exponents `ρ` and the fitnesses `f`.

Source: A. Kraut and A. Bovier, J. Math. Biol. 79 (2019) 1699–1747, arXiv:1810.13188v1 §3.2,
Eqs. (3.15)–(3.17) (the invader chosen by the argmin and the increment of `T_i`). -/
noncomputable def invasionStep (ρ f : V → ℝ) (hne : (univ.filter fun y => 0 < f y).Nonempty) : ℝ :=
  (univ.filter fun y => 0 < f y).inf' hne fun y => ρ y / f y

/-- The exponent update `ρ'_y = min_z (ρ z + d z y − Δ f z)` after an invasion step `Δ`, with
type distance `d`.

With `Δ = 0` the same expression is the initial envelope of Eq. (3.14); that specialization is
derived here.

Source: A. Kraut and A. Bovier, J. Math. Biol. 79 (2019) 1699–1747, arXiv:1810.13188v1 §3.2,
Eq. (3.18) (the recursion for the exponents `ρ^i_y`). -/
noncomputable def exponentStep [Nonempty V] (d : V → V → ℕ) (ρ f : V → ℝ) (Δ : ℝ) (y : V) : ℝ :=
  univ.inf' univ_nonempty fun z => ρ z + d z y - Δ * f z

/-- Every type with positive invasion fitness satisfies `Δ f y ≤ ρ y` for the invasion step `Δ`.

Derived here from the definition of the minimum. -/
theorem invasionStep_mul_le {ρ f : V → ℝ} (hne : (univ.filter fun y => 0 < f y).Nonempty) {y : V}
    (hy : 0 < f y) : invasionStep ρ f hne * f y ≤ ρ y := by
  have h : invasionStep ρ f hne ≤ ρ y / f y :=
    inf'_le (fun y => ρ y / f y) (mem_filter.mpr ⟨mem_univ y, hy⟩)
  calc invasionStep ρ f hne * f y ≤ ρ y / f y * f y := mul_le_mul_of_nonneg_right h hy.le
    _ = ρ y := div_mul_cancel₀ _ hy.ne'

/-- The invasion step is nonnegative when the exponents are.

Derived here: a minimum of nonnegative ratios `ρ y / f y` with `f y > 0`. -/
theorem invasionStep_nonneg {ρ f : V → ℝ} (hρ : ∀ y, 0 ≤ ρ y)
    (hne : (univ.filter fun y => 0 < f y).Nonempty) : 0 ≤ invasionStep ρ f hne := by
  rw [invasionStep, le_inf'_iff]
  intro y hy
  have := (mem_filter.mp hy).2
  exact div_nonneg (hρ y) this.le

/-- **The updated exponents stay nonnegative.** If the exponents `ρ` are nonnegative, the step
`Δ` is nonnegative and `Δ f z ≤ ρ z` for every type with positive fitness, then every updated
exponent is nonnegative.

Derived here from the recurrence, not from any statement about sizes. For types with `f z ≤ 0` the
term `ρ z + d z y − Δ f z` is at least `ρ z`; for types with `f z > 0` the hypothesis gives
`Δ f z ≤ ρ z`.

Source: A. Kraut and A. Bovier, J. Math. Biol. 79 (2019) 1699–1747, arXiv:1810.13188v1 §3.2,
Eqs. (3.17)–(3.18) (the recurrence for the exponents). -/
theorem exponentStep_nonneg [Nonempty V] (d : V → V → ℕ) {ρ f : V → ℝ} {Δ : ℝ}
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ) (hle : ∀ z, 0 < f z → Δ * f z ≤ ρ z) (y : V) :
    0 ≤ exponentStep d ρ f Δ y := by
  rw [exponentStep, le_inf'_iff]
  intro z _
  have hd : (0 : ℝ) ≤ d z y := Nat.cast_nonneg _
  rcases le_or_gt (f z) 0 with h | h
  · nlinarith [hρ z, mul_nonneg hΔ (neg_nonneg.mpr h)]
  · linarith [hle z h]

/-- **The invader reaches exponent zero.** If the invasion step `Δ` satisfies `Δ f y* = ρ y*` at the
minimizer `y*`, the distance from a type to itself is `0` and the updated exponents are
nonnegative, then the updated exponent of `y*` is exactly `0`.

Derived here from `exponentStep_nonneg`. This is arithmetic about the exponent recurrence only; it
does not model sizes, and does not by itself say the type becomes macroscopic.

Source: A. Kraut and A. Bovier, J. Math. Biol. 79 (2019) 1699–1747, arXiv:1810.13188v1 §3.2,
Eqs. (3.17)–(3.18) (the exponent of the chosen invader is reset by the recurrence). -/
theorem exponentStep_invader [Nonempty V] (d : V → V → ℕ) (hd : ∀ z, d z z = 0)
    {ρ f : V → ℝ} {Δ : ℝ} (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hle : ∀ z, 0 < f z → Δ * f z ≤ ρ z) {y : V} (hy : Δ * f y = ρ y) :
    exponentStep d ρ f Δ y = 0 := by
  apply le_antisymm
  · have h := inf'_le (fun z => ρ z + d z y - Δ * f z) (mem_univ y)
    have h2 : ρ y + (d y y : ℝ) - Δ * f y = 0 := by rw [hd y, hy]; simp
    exact h.trans_eq h2
  · exact exponentStep_nonneg d hρ hΔ hle y

end Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion
