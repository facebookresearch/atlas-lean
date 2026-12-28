/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.BurnsTannock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibria of a stem cell equation with uniformly distributed delay

The resting population has a Hill rate of entry into the cell cycle. The constant solutions
are zero and, when the maximum entry rate exceeds the loss rate, one positive density.

## References

* [M. Adimy, F. Crauste and S. Ruan, *Stability and Hopf bifurcation in a mathematical model
  of pluripotent stem cell dynamics* (§2, Proposition 2.1) (not read; unverified)][adimy2009stem].
-/

@[expose] public section

open Set
open Domains.Biology.Dynamics.BurnsTannock (entryRate)

namespace Domains.Biology.Dynamics.DistributedDelayStemCell

/-- Positive real maximum entry rate `β₀`, half-effect density `θ`, Hill exponent `n` and loss
rate `δ`, with cell-cycle durations in `[τmin, τ]` where `0 ≤ τmin ≤ τ`. Equal endpoints
represent a fixed duration, including the instantaneous case `τmin = τ = 0`. -/
structure Parameters where
  β₀ : ℝ
  θ : ℝ
  n : ℝ
  δ : ℝ
  τmin : ℝ
  τ : ℝ
  maxRate_pos : 0 < β₀
  scale_pos : 0 < θ
  exponent_pos : 0 < n
  loss_pos : 0 < δ
  min_nonneg : 0 ≤ τmin
  ordered : τmin ≤ τ

variable (p : Parameters)

/-- For resting density `x`, the daughter influx at time `t` is twice the uniform average
of `β(x(t-r)) x(t-r)` over `τmin ≤ r ≤ τ`, with `β(q) = β₀ θ^n / (θ^n + q^n)`. For equal
endpoints we use the value at the single delay instead of the average. The integral is zero
for a nonintegrable integrand. -/
noncomputable def daughterFlux (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  let f := fun r => entryRate p.β₀ p.θ p.n (x (t - r)) * x (t - r)
  if p.τmin = p.τ then 2 * f p.τ else 2 / (p.τ - p.τmin) * ∫ r in p.τmin..p.τ, f r

/-- A resting stem cell density `x` is continuous and nonnegative on `[-τ, ∞)`, with its
restriction to `[-τ, 0]` as history. Its right derivative at each `t ≥ 0` equals the daughter
influx from uniformly distributed delays in `[τmin, τ]` minus `(δ + β(x(t))) x(t)`, where
`β(q) = β₀ θ^n / (θ^n + q^n)`. A singleton delay interval denotes a point mass.

Source: [M. Adimy, F. Crauste and S. Ruan, *Stability and Hopf bifurcation in a mathematical
model of pluripotent stem cell dynamics* (§2, model for `τmin < τ`)
(not read; unverified)][adimy2009stem]. -/
def IsSolution (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici (-p.τ)) ∧ (∀ t ≥ -p.τ, 0 ≤ x t) ∧
    ∀ t ≥ 0, HasDerivWithinAt x
      (daughterFlux p x t - (p.δ + entryRate p.β₀ p.θ p.n (x t)) * x t) (Ici t) t

/-- A constant path of density `q` solves the stem cell equation exactly when `q ≥ 0` and
`(β(q) - δ) q = 0`, where `β(q) = β₀ θ^n / (θ^n + q^n)` is the cycle entry rate. -/
theorem isSolution_const_iff (q : ℝ) :
    IsSolution p (fun _ => q) ↔ 0 ≤ q ∧ (entryRate p.β₀ p.θ p.n q - p.δ) * q = 0 := by
  have flux (t : ℝ) : daughterFlux p (fun _ => q) t = 2 * (entryRate p.β₀ p.θ p.n q * q) := by
    simp only [daughterFlux, intervalIntegral.integral_const, smul_eq_mul]
    split
    · rfl
    · next h => rw [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
  have balance (t : ℝ) : daughterFlux p (fun _ => q) t - (p.δ + entryRate p.β₀ p.θ p.n q) * q =
      (entryRate p.β₀ p.θ p.n q - p.δ) * q := by rw [flux]; ring
  constructor
  · rintro ⟨_, hq, hx⟩
    refine ⟨hq _ le_rfl, ?_⟩
    rw [← balance 0]
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hx 0 le_rfl)
      (hasDerivWithinAt_const 0 (Ici 0) q)
  · rintro ⟨hq, he⟩
    refine ⟨continuousOn_const, fun _ _ => hq, fun t _ => ?_⟩
    rw [balance, he]
    exact hasDerivWithinAt_const _ _ _

/-- For positive loss rate `δ`, Hill scale `θ`, exponent `n` and maximum entry rate `β₀`,
a density `q` is a positive constant solution exactly when `δ < β₀` and
`q = θ (β₀ / δ - 1)^(1/n)`, independently of the delay interval. -/
theorem positive_equilibrium_iff (q : ℝ) :
    0 < q ∧ IsSolution p (fun _ => q) ↔
      p.δ < p.β₀ ∧ q = p.θ * (p.β₀ / p.δ - 1) ^ (1 / p.n) := by
  have hδ := p.loss_pos
  have hθ := Real.rpow_pos_of_pos p.scale_pos p.n
  have rate (hq : 0 < q) : entryRate p.β₀ p.θ p.n q = p.δ ↔
      q ^ p.n = p.θ ^ p.n * (p.β₀ / p.δ - 1) := by
    rw [entryRate, div_eq_iff (add_pos hθ (Real.rpow_pos_of_pos hq p.n)).ne']
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      field_simp at h
      linarith
  have threshold : 0 < p.β₀ / p.δ - 1 ↔ p.δ < p.β₀ := by
    rw [sub_pos, one_lt_div hδ]
  have root (h : p.δ < p.β₀) : 0 < (p.β₀ / p.δ - 1) ^ (1 / p.n) :=
    Real.rpow_pos_of_pos (threshold.mpr h) _
  have power (h : p.δ < p.β₀) : (p.θ * (p.β₀ / p.δ - 1) ^ (1 / p.n)) ^ p.n =
      p.θ ^ p.n * (p.β₀ / p.δ - 1) := by
    rw [Real.mul_rpow p.scale_pos.le (root h).le, one_div,
      Real.rpow_inv_rpow (threshold.mpr h).le p.exponent_pos.ne']
  rw [isSolution_const_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hq, _, he⟩
    have hpow := (rate hq).mp (he.resolve_right hq.ne')
    have h := threshold.mp (pos_of_mul_pos_right (hpow ▸ Real.rpow_pos_of_pos hq p.n) hθ.le)
    exact ⟨h, (Real.rpow_left_inj hq.le (mul_pos p.scale_pos (root h)).le
      p.exponent_pos.ne').mp (hpow.trans (power h).symm)⟩
  · rintro ⟨h, rfl⟩
    have hq := mul_pos p.scale_pos (root h)
    exact ⟨hq, hq.le, Or.inl ((rate hq).mpr (power h))⟩

/-- A positive constant solution exists exactly when the maximum entry rate `β₀` exceeds
the positive loss rate `δ`, for all positive Hill scales and exponents and `0 ≤ τmin ≤ τ`. -/
theorem exists_positive_equilibrium_iff :
    (∃ q, 0 < q ∧ IsSolution p (fun _ => q)) ↔ p.δ < p.β₀ := by
  simp only [positive_equilibrium_iff, exists_and_left, exists_eq, and_true]

/-- At any positive constant solution `q`, the derivative of the entry flux `x ↦ β(x) x`
is `δ (1 - n (β₀ - δ) / β₀)`, where `β(x) = β₀ θ^n / (θ^n + x^n)`. -/
theorem hasDerivAt_entryFlux {q : ℝ} (hq : 0 < q) (hx : IsSolution p (fun _ => q)) :
    HasDerivAt (fun x => entryRate p.β₀ p.θ p.n x * x)
      (p.δ * (1 - p.n * (p.β₀ - p.δ) / p.β₀)) q := by
  have he : entryRate p.β₀ p.θ p.n q = p.δ :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((isSolution_const_iff p q).mp hx).2).resolve_right hq.ne')
  have hd := add_pos (Real.rpow_pos_of_pos p.scale_pos p.n) (Real.rpow_pos_of_pos hq p.n)
  have den := (Real.hasDerivAt_rpow_const (p := p.n) (Or.inl hq.ne')).const_add (p.θ ^ p.n)
  have dβ := (hasDerivAt_const q (p.β₀ * p.θ ^ p.n)).div den hd.ne'
  convert (dβ.mul (hasDerivAt_id' q)) using 1
  · rfl
  simp only [Pi.div_apply, ← he, entryRate, Real.rpow_sub_one hq.ne']
  have hβ := p.maxRate_pos
  field_simp
  ring

end Domains.Biology.Dynamics.DistributedDelayStemCell
