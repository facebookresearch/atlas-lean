/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.Interval.Set.Basic

/-!
# Immiscible displacement and fractional flow

In the one-dimensional incompressible water–oil model without capillary, gravity or thermal
terms, the two Darcy fluxes share one pressure drive. The fractional-flow bounds are equivalent
to nonnegativity of both mobilities at saturations with strictly positive total mobility. With
positive constant porosity, constant total flux and saturations in the residual interval, the
local, source-free water balance gives the saturation equation on the spatial interior. The
fluxes are per unit cross-section; the total flux is the source's volumetric rate divided by
cross-sectional area.

## References

- PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4, “Buckley-Leverett Theory”,
  equations (4-2)–(4-5) for the phase rates and fractional flow and (4-8)–(4-13) for the
  water balance.
  <https://perminc.com/resources/fundamentals-of-fluid-flow-in-porous-media/chapter-4-immiscible-displacement/buckley-leverett-theory/>
-/

open Filter Set
open scoped Topology

namespace Engineering.Resource.ImmiscibleDisplacement

/-- **Immiscible displacement and fractional flow.** Let `mobW` and `mobO` be the water and oil
mobilities (relative permeabilities divided by viscosities), with strictly positive sum on the
residual saturation interval `[Swc, 1 - Sor]`. There `f(s) = mobW(s) / (mobW(s) + mobO(s))` is in
`[0, 1]` exactly when both mobilities are nonnegative. Only values with nonzero denominator are
used in these claims.

For constant porosity `φ > 0` at any fixed time `t`, suppose the saturation `S(t, x)` is in the
residual interval for `x ∈ (a, b)`. In the incompressible model neglecting capillarity, gravity
and thermal effects, take the phase fluxes `qw`, `qo` to be the respective mobilities times the
same pressure drive. Suppose their sum on `(a, b)` is the constant total flux `q` (per unit area,
possibly zero). Assume the source-free water balance there: the time derivative of stored water
`φ S` exists and is the negative of the spatial derivative of `qw`. Then on `(a, b)` the water
flux is `q f(S)` and the spatial derivative of `q f(S)` exists and equals `-φ S_t`, i.e.
`φ S_t + (q f(S))_x = 0`. The conservation identity needs only the positive total mobility, even
if an individual mobility is signed. No boundary conditions or solution existence are claimed.

Source: PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4, “Buckley-Leverett
Theory”, equations (4-2)–(4-5) and (4-8)–(4-13). -/
public theorem immiscible_displacement_and_fractional_flow {mobW mobO : ℝ → ℝ} {Swc Sor : ℝ}
    (htotal : ∀ s ∈ Icc Swc (1 - Sor), 0 < mobW s + mobO s) :
    let f (s : ℝ) := mobW s / (mobW s + mobO s)
    (∀ s ∈ Icc Swc (1 - Sor), f s ∈ Icc 0 1 ↔ 0 ≤ mobW s ∧ 0 ≤ mobO s) ∧
    (∀ {a b t φ q : ℝ} {S drive : ℝ → ℝ → ℝ},
      let qw (τ x : ℝ) := mobW (S τ x) * drive τ x
      let qo (τ x : ℝ) := mobO (S τ x) * drive τ x
      0 < φ →
      (∀ x ∈ Ioo a b, S t x ∈ Icc Swc (1 - Sor)) →
      (∀ x ∈ Ioo a b, qw t x + qo t x = q) →
      (∀ x ∈ Ioo a b, ∃ r : ℝ,
        HasDerivAt (fun τ ↦ φ * S τ x) r t ∧ HasDerivAt (qw t) (-r) x) →
      ∀ x ∈ Ioo a b, qw t x = q * f (S t x) ∧
        HasDerivAt (fun y ↦ q * f (S t y)) (-(φ * deriv (fun τ ↦ S τ x) t)) x) := by
  dsimp only
  constructor
  · intro s hs
    have h := htotal s hs
    simp only [mem_Icc, le_div_iff₀ h, zero_mul, div_le_one₀ h, le_add_iff_nonneg_right]
  · intro a b t φ q S drive hφ hS hq hbalance
    have hwater (y : ℝ) (hy : y ∈ Ioo a b) :
        mobW (S t y) * drive t y = q * (mobW (S t y) / (mobW (S t y) + mobO (S t y))) := by
      calc
        _ = (mobW (S t y) / (mobW (S t y) + mobO (S t y))) *
            ((mobW (S t y) + mobO (S t y)) * drive t y) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (htotal _ (hS y hy)).ne']
        _ = _ := by rw [add_mul, hq y hy, mul_comm]
    intro x hx
    obtain ⟨r, hstore, hflux⟩ := hbalance x hx
    have hSat : HasDerivAt (fun τ ↦ S τ x) (φ⁻¹ * r) t := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul] using hstore.const_mul φ⁻¹
    have heq : (fun y ↦ q * (mobW (S t y) / (mobW (S t y) + mobO (S t y)))) =ᶠ[𝓝 x]
        (fun y ↦ mobW (S t y) * drive t y) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hwater y hy).symm
    refine ⟨hwater x hx, ?_⟩
    simpa only [hSat.deriv, ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul] using
      hflux.congr_of_eventuallyEq heq

end Engineering.Resource.ImmiscibleDisplacement
