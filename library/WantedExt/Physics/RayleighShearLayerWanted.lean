/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential

/-! # Instability of Rayleigh's broken-line shear layer -/

namespace WantedExt.Physics

/-- **Rayleigh's shear layer, in the displacement formulation.** Let `b, V, k` be positive
reals and set `q = kb`. An inviscid incompressible fluid of constant density fills the plane.
Its base velocity is `(U(y), 0)`, with `U(y) = -V` for `y ≤ -b/2`, `U(y) = 2Vy/b` for
`|y| < b/2` and `U(y) = V` for `y ≥ b/2`. Consider two-dimensional linear disturbances that
move the corners without changing the vorticity within each layer. The normal mode factor is
`exp(i(kx + nt))` for wavenumber `k`, complex `n` and time `t`.

The mode condition here uses Rayleigh's two displacement equations rather than matching
velocity and pressure fields across interfaces. The complex amplitudes `H₊, H₋` at `b/2, -b/2`,
respectively, must not both vanish and must satisfy
`(q - 1 + nb/V) H₊ + exp(-q) H₋ = 0` and `exp(-q) H₊ + (q - 1 - nb/V) H₋ = 0`.

For each `n` a mode exists exactly when `n² = (V²/b²) ((q - 1)² - exp(-2q))`. A growing mode
(`Im n < 0`) exists exactly when `(1 - q)² < exp(-2q)`, equivalently when `0 < q < q_*`, where
`q_*` is the unique positive solution of `q_* - 1 = exp(-q_*)`.

Source: [Lord Rayleigh, *On the stability, or instability, of certain fluid motions*
(Scientific Papers, vol. 1, Cambridge, 1899, art. 66, pp. 475, 477–480, (2)–(3), (23)–(30)
and the discussion after the table; pp. 485–486, (51)–(55) and the restriction on
vorticity)][rayleigh1899scientificpapers1].

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover, 1945, §367, pp. 671–672,
(9)–(15))][lamb1945hydrodynamics] for the profile and dispersion relation with `2h = b`,
`u = V` and `σ = n`.

Source: [D. Chua, *Part III — Hydrodynamic Stability* (Cambridge, Michaelmas 2017, §1,
pp. 25–27, piecewise-linear profiles)][chua2017hydrodynamic] for the constant-density example
with `α = q/2`. These sources give numerical cutoffs, not a proof of the unique-root description. -/
public theorem_wanted rayleigh_shear_layer_instability (b V k : ℝ)
    (hb : 0 < b) (hV : 0 < V) (hk : 0 < k) :
    let q := k * b
    let hasMode (n : ℂ) : Prop := ∃ Hplus Hminus : ℂ, (Hplus ≠ 0 ∨ Hminus ≠ 0) ∧
      ((q : ℂ) - 1 + n * b / V) * Hplus + (Real.exp (-q) : ℂ) * Hminus = 0 ∧
      (Real.exp (-q) : ℂ) * Hplus + ((q : ℂ) - 1 - n * b / V) * Hminus = 0
    let unstable : Prop := ∃ n : ℂ, hasMode n ∧ n.im < 0
    (∀ n : ℂ, hasMode n ↔ n ^ 2 =
      ((V ^ 2 / b ^ 2 * ((q - 1) ^ 2 - Real.exp (-2 * q)) : ℝ) : ℂ)) ∧
    (unstable ↔ (1 - q) ^ 2 < Real.exp (-2 * q)) ∧
    ∃ qStar : ℝ, 0 < qStar ∧ qStar - 1 = Real.exp (-qStar) ∧
      (∀ r : ℝ, 0 < r → r - 1 = Real.exp (-r) → r = qStar) ∧
      (unstable ↔ 0 < q ∧ q < qStar)

end WantedExt.Physics
