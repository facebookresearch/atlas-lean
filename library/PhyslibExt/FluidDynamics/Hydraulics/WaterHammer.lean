/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ClassicalMechanics.WaveEquation.Scalar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Water-hammer wave-equation adapter

## i. Overview

For the linear frictionless water-hammer pair for head `h` and discharge
`q` (time first),
`h_t + (a^2 / (g * A)) * q_x = 0` and `q_t + (g * A) * h_x = 0`, with
wave speed `a > 0`, gravity `g > 0`, and pipe area `A > 0`, this file
eliminates one field to obtain the scalar second-order wave equations
`h_tt = a^2 * h_xx` and `q_tt = a^2 * q_xx`, and transports them to
Physlib's `ClassicalMechanics.WaveEquation` predicate at `d = 1` with
speed `a`. The convention is that of the sibling energy theorem
`FluidDynamics.WaterHammerEnergy.energy_hasDerivAt`; fields are on the
whole line and all partial derivatives are supplied fields with
`HasDerivAt` slice witnesses. Scalar fields are transported with the
generic one-dimensional adapter
`PhyslibExt.ClassicalMechanics.WaveEquation.Scalar.scalarWaveField`
from the wave-equation scalar module.

Given the other premises, the mixed-partial equalities are pointwise
equivalent to the corresponding wave equations; no claim is made that
data violating those equalities exist under the global premises. The
deriv-form shallow-water analogue is
`EarthScience.shallow_water_wave_eq`.

Not claimed: the Physlib predicate is pointwise on the whole line, so
this file carries no pipe-end, interval, or boundary-energy statement;
boundary energy flux stays with
`FluidDynamics.WaterHammerEnergy.energy_hasDerivAt`. No valve,
friction, or boundary model, and no adapter for `Space d` with `d ≠ 1`,
is given. Units: `h` is a head (length), `q` a discharge, `a` a speed,
and all derivative fields use the same coherent unit system as the
sibling energy theorem.

## ii. Key results

- `FluidDynamics.WaterHammer.head_wave_iff_mixed` and
  `FluidDynamics.WaterHammer.discharge_wave_iff_mixed`: pointwise
  mixed-partial criteria.
- `FluidDynamics.WaterHammer.head_wave` and
  `FluidDynamics.WaterHammer.discharge_wave`: the eliminations.
- `FluidDynamics.WaterHammer.waveEquation_head` and
  `FluidDynamics.WaterHammer.waveEquation_discharge`: the transported
  fields satisfy `ClassicalMechanics.WaveEquation` at speed `a`.

## iii. Table of contents

- A. Mixed-partial criteria and eliminations
- B. Physlib wave-equation maps

## iv. References

- E. B. Wylie and V. L. Streeter, *Fluid Transients in Systems*,
  Prentice Hall, 1993 (linear water-hammer equations).
- Physlib `ClassicalMechanics.WaveEquation.Basic` for the target
  predicate `ClassicalMechanics.WaveEquation`, and
  `PhyslibExt.ClassicalMechanics.WaveEquation.Scalar` for the generic
  scalar transport and derivative adapters.
-/

@[expose] public section

namespace FluidDynamics.WaterHammer

open Space Time
open PhyslibExt.ClassicalMechanics.WaveEquation.Scalar

/-! ## A. Mixed-partial criteria and eliminations -/

/-- If `f y + c * g y = 0` for every `y` and `g` has derivative `g'` at `x`, then `f` has
derivative `-(c * g')` at `x`. -/
private lemma hasDerivAt_neg_const_mul_of_add_eq_zero {f g : ℝ → ℝ} {g' c x : ℝ}
    (hg : HasDerivAt g g' x) (h : ∀ y, f y + c * g y = 0) :
    HasDerivAt f (-(c * g')) x :=
  (hg.const_mul c).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => eq_neg_of_add_eq_zero_left (h y))

set_option linter.unusedVariables false in
/-- Mixed-partial criterion for the head. For the water-hammer pair with first partials
`ht hx qt qx`, second derivatives `hxx = ∂ₓ hx`, `qxt = ∂ₜ qx` and `qtx = ∂ₓ qt`, the head
satisfies `h_tt = a² h_xx` at `(t, x)` exactly when `qxt t x = qtx t x`. The four basic
slice-derivative premises are interface premises and are idle in this pointwise criterion. -/
lemma head_wave_iff_mixed {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx hxx qxt qtx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hhxx : ∀ t x, HasDerivAt (fun y => hx t y) (hxx t x) x)
    (hqxt : ∀ t x, HasDerivAt (fun s => qx s x) (qxt t x) t)
    (hqtx : ∀ t x, HasDerivAt (fun y => qt t y) (qtx t x) x) (t x : ℝ) :
    HasDerivAt (fun s => ht s x) (a ^ 2 * hxx t x) t ↔ qxt t x = qtx t x := by
  have hd : (g * A) ≠ 0 := mul_ne_zero (ne_of_gt hg) (ne_of_gt hA)
  have hcd : (a ^ 2 / (g * A)) * (g * A) = a ^ 2 := div_mul_cancel₀ (a ^ 2) hd
  have ha2 : (a ^ 2) ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
  have hc : (a ^ 2 / (g * A)) ≠ 0 := div_ne_zero ha2 hd
  have hqx : qtx t x = -((g * A) * hxx t x) :=
    (hqtx t x).unique (hasDerivAt_neg_const_mul_of_add_eq_zero (hhxx t x) (fun y => hpde2 t y))
  have e2 : (a ^ 2 / (g * A)) * qtx t x = -(a ^ 2 * hxx t x) := by
    rw [hqx, mul_neg, ← mul_assoc, hcd]
  constructor
  · intro H
    have e1 : a ^ 2 * hxx t x = -((a ^ 2 / (g * A)) * qxt t x) :=
      H.unique (hasDerivAt_neg_const_mul_of_add_eq_zero (hqxt t x) (fun s => hpde1 s x))
    have key : (a ^ 2 / (g * A)) * qxt t x = (a ^ 2 / (g * A)) * qtx t x := by
      rw [e2, e1, neg_neg]
    exact mul_left_cancel₀ hc key
  · intro hmix1
    have hval : -((a ^ 2 / (g * A)) * qxt t x) = a ^ 2 * hxx t x := by
      rw [hmix1, e2, neg_neg]
    rw [← hval]
    exact hasDerivAt_neg_const_mul_of_add_eq_zero (hqxt t x) (fun s => hpde1 s x)

set_option linter.unusedVariables false in
/-- Mixed-partial criterion for the discharge. With `hxt = ∂ₜ hx`, `htx = ∂ₓ ht` and
`qxx = ∂ₓ qx`, the discharge satisfies `q_tt = a² q_xx` at `(t, x)` exactly when
`hxt t x = htx t x`. The four basic slice-derivative premises are interface premises and
are idle in this pointwise criterion. -/
lemma discharge_wave_iff_mixed {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx qxx hxt htx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hqxx : ∀ t x, HasDerivAt (fun y => qx t y) (qxx t x) x)
    (hhxt : ∀ t x, HasDerivAt (fun s => hx s x) (hxt t x) t)
    (hhtx : ∀ t x, HasDerivAt (fun y => ht t y) (htx t x) x) (t x : ℝ) :
    HasDerivAt (fun s => qt s x) (a ^ 2 * qxx t x) t ↔ hxt t x = htx t x := by
  have hd : (g * A) ≠ 0 := mul_ne_zero (ne_of_gt hg) (ne_of_gt hA)
  have hcd : (a ^ 2 / (g * A)) * (g * A) = a ^ 2 := div_mul_cancel₀ (a ^ 2) hd
  have ha2 : (a ^ 2) ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
  have hdc : (g * A) * (a ^ 2 / (g * A)) = a ^ 2 := by
    rw [mul_comm]
    exact hcd
  have htxeq : htx t x = -((a ^ 2 / (g * A)) * qxx t x) :=
    (hhtx t x).unique (hasDerivAt_neg_const_mul_of_add_eq_zero (hqxx t x) (fun y => hpde1 t y))
  have e2 : (g * A) * htx t x = -(a ^ 2 * qxx t x) := by
    rw [htxeq, mul_neg, ← mul_assoc, hdc]
  constructor
  · intro H
    have e1 : a ^ 2 * qxx t x = -((g * A) * hxt t x) :=
      H.unique (hasDerivAt_neg_const_mul_of_add_eq_zero (hhxt t x) (fun s => hpde2 s x))
    have key : (g * A) * hxt t x = (g * A) * htx t x := by
      rw [e2, e1, neg_neg]
    have key2 : a ^ 2 * hxt t x = a ^ 2 * htx t x := by
      calc a ^ 2 * hxt t x
          = (a ^ 2 / (g * A)) * ((g * A) * hxt t x) := by rw [← mul_assoc, hcd]
        _ = (a ^ 2 / (g * A)) * ((g * A) * htx t x) := by rw [key]
        _ = a ^ 2 * htx t x := by rw [← mul_assoc, hcd]
    exact mul_left_cancel₀ ha2 key2
  · intro hmix1
    have hval : -((g * A) * hxt t x) = a ^ 2 * qxx t x := by
      rw [hmix1, e2, neg_neg]
    rw [← hval]
    exact hasDerivAt_neg_const_mul_of_add_eq_zero (hhxt t x) (fun s => hpde2 s x)

/-- Head wave equation: eliminating `q` from the water-hammer pair, under the second
derivatives `hxx = ∂ₓ hx`, `qxt = ∂ₜ qx`, `qtx = ∂ₓ qt` and the mixed-partial equality
`qxt = qtx`, gives `h_tt = a² h_xx` (as a derivative of the time-derivative field `ht`). -/
theorem head_wave {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx hxx qxt qtx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hhxx : ∀ t x, HasDerivAt (fun y => hx t y) (hxx t x) x)
    (hqxt : ∀ t x, HasDerivAt (fun s => qx s x) (qxt t x) t)
    (hqtx : ∀ t x, HasDerivAt (fun y => qt t y) (qtx t x) x)
    (hmix : ∀ t x, qxt t x = qtx t x) (t x : ℝ) :
    HasDerivAt (fun s => ht s x) (a ^ 2 * hxx t x) t := by
  exact (head_wave_iff_mixed ha hg hA hht hqt hhx hqx hpde1 hpde2 hhxx hqxt hqtx t x).mpr
    (hmix t x)

/-- Discharge wave equation: eliminating `h`, under `qxx = ∂ₓ qx`, `hxt = ∂ₜ hx`,
`htx = ∂ₓ ht` and the mixed-partial equality `hxt = htx`, gives `q_tt = a² q_xx`. -/
theorem discharge_wave {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx qxx hxt htx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hqxx : ∀ t x, HasDerivAt (fun y => qx t y) (qxx t x) x)
    (hhxt : ∀ t x, HasDerivAt (fun s => hx s x) (hxt t x) t)
    (hhtx : ∀ t x, HasDerivAt (fun y => ht t y) (htx t x) x)
    (hmix : ∀ t x, hxt t x = htx t x) (t x : ℝ) :
    HasDerivAt (fun s => qt s x) (a ^ 2 * qxx t x) t := by
  exact (discharge_wave_iff_mixed ha hg hA hht hqt hhx hqx hpde1 hpde2 hqxx hhxt hhtx t x).mpr
    (hmix t x)

private lemma smul_toLp_const (c v : ℝ) :
    c • WithLp.toLp 2 (fun _ : Fin 1 => v) =
      WithLp.toLp 2 (fun _ : Fin 1 => c * v) := by
  rw [WithLp.ext_iff]
  funext i
  simp only [PiLp.smul_apply, smul_eq_mul]

/-! ## B. Physlib wave-equation maps -/

/-- Let `φ` be a scalar field with slice derivatives `φt = ∂ₜ φ` and `φx = ∂ₓ φ`, and with
`φxx = ∂ₓ φx`, everywhere. If `∂ₜ φt = a² φxx` everywhere, then the transported field
satisfies Physlib's `ClassicalMechanics.WaveEquation` at `d = 1` with speed `a`, at every
instant and point. -/
private lemma waveEquation_scalarWaveField {a : ℝ} {φ φt φx φxx : ℝ → ℝ → ℝ}
    (hφt : ∀ t x, HasDerivAt (fun s => φ s x) (φt t x) t)
    (hφx : ∀ t x, HasDerivAt (fun y => φ t y) (φx t x) x)
    (hφxx : ∀ t x, HasDerivAt (fun y => φx t y) (φxx t x) x)
    (hφtt : ∀ t x, HasDerivAt (fun s => φt s x) (a ^ 2 * φxx t x) t) :
    ∀ (t : Time) (x : Space 1), ClassicalMechanics.WaveEquation (scalarWaveField φ) t x a := by
  intro t x
  have hL : Δᵥ (scalarWaveField φ t) x = WithLp.toLp 2 (fun _ => φxx t.val (x 0)) :=
    laplacianVec_scalarWaveField (φ := φ) (φx := φx) (φxx := φxx) t x
      (fun y => hφx t.val y) (hφxx t.val (x 0))
  have hT : ∂ₜ (fun t => (∂ₜ (fun t => scalarWaveField φ t x) t)) t =
      WithLp.toLp 2 (fun _ => a ^ 2 * φxx t.val (x 0)) :=
    deriv_deriv_scalarWaveField (φ := φ) (φt := φt) (φtt := fun t x => a ^ 2 * φxx t x) t x
      (fun s => hφt s (x 0)) (hφtt t.val (x 0))
  show a ^ 2 • Δᵥ (scalarWaveField φ t) x -
      ∂ₜ (fun t => (∂ₜ (fun t => scalarWaveField φ t x) t)) t = 0
  rw [hL, hT, smul_toLp_const, sub_self]

/-- Under the hypotheses of `head_wave`, the transported head satisfies Physlib's
`ClassicalMechanics.WaveEquation` at `d = 1` with speed `a`, at every instant and point. -/
lemma waveEquation_head {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx hxx qxt qtx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hhxx : ∀ t x, HasDerivAt (fun y => hx t y) (hxx t x) x)
    (hqxt : ∀ t x, HasDerivAt (fun s => qx s x) (qxt t x) t)
    (hqtx : ∀ t x, HasDerivAt (fun y => qt t y) (qtx t x) x)
    (hmix : ∀ t x, qxt t x = qtx t x) :
    ∀ (t : Time) (x : Space 1), ClassicalMechanics.WaveEquation (scalarWaveField h) t x a :=
  waveEquation_scalarWaveField hht hhx hhxx
    (head_wave ha hg hA hht hqt hhx hqx hpde1 hpde2 hhxx hqxt hqtx hmix)

/-- Under the hypotheses of `discharge_wave`, the transported discharge satisfies Physlib's
`ClassicalMechanics.WaveEquation` at `d = 1` with speed `a`, at every instant and point. -/
lemma waveEquation_discharge {a g A : ℝ} (ha : 0 < a) (hg : 0 < g) (hA : 0 < A)
    {h q ht hx qt qx qxx hxt htx : ℝ → ℝ → ℝ}
    (hht : ∀ t x, HasDerivAt (fun s => h s x) (ht t x) t)
    (hqt : ∀ t x, HasDerivAt (fun s => q s x) (qt t x) t)
    (hhx : ∀ t x, HasDerivAt (fun y => h t y) (hx t x) x)
    (hqx : ∀ t x, HasDerivAt (fun y => q t y) (qx t x) x)
    (hpde1 : ∀ t x, ht t x + (a ^ 2 / (g * A)) * qx t x = 0)
    (hpde2 : ∀ t x, qt t x + (g * A) * hx t x = 0)
    (hqxx : ∀ t x, HasDerivAt (fun y => qx t y) (qxx t x) x)
    (hhxt : ∀ t x, HasDerivAt (fun s => hx s x) (hxt t x) t)
    (hhtx : ∀ t x, HasDerivAt (fun y => ht t y) (htx t x) x)
    (hmix : ∀ t x, hxt t x = htx t x) :
    ∀ (t : Time) (x : Space 1), ClassicalMechanics.WaveEquation (scalarWaveField q) t x a :=
  waveEquation_scalarWaveField hqt hqx hqxx
    (discharge_wave ha hg hA hht hqt hhx hqx hpde1 hpde2 hqxx hhxt hhtx hmix)

end FluidDynamics.WaterHammer
