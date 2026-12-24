/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FitzHughNagumo
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# FitzHugh–Nagumo coefficients near rest

The drift at a displacement from equilibrium splits into the Jacobian action and a cubic
remainder. We bound the latter in the Euclidean norm and give the recovery-channel noise
coefficients in the original and translated coordinates. These are pointwise results only.
-/

@[expose] public noncomputable section

open Filter WithLp
open scoped Topology

namespace MathlibExt.Biology.Biophysics.FitzHughNagumo

/-- The Jacobian at voltage `ve` applied to a displacement `z` in voltage and recovery,
with real feedback `b` and time-scale ratio `ε`. -/
def linearizedDrift (b ε ve : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let y := (jacobian b ε ve).mulVec ![z.1, z.2]
  (y 0, y 1)

/-- The nonlinear drift at voltage displacement `u` from `ve` is `−(u/3 + ve)u²`
in the voltage coordinate and zero in the recovery coordinate. -/
def driftRemainder (ve : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(z.1 / 3 + ve) * z.1 ^ 2, 0)

/-- For any equilibrium `(ve, we)` and any state `x`, the FitzHugh–Nagumo field at `x`
is the Jacobian at rest applied to `x − (ve, we)` plus the cubic drift remainder there. -/
theorem field_eq_linearizedDrift_add_remainder {a b ε I ve we : ℝ}
    (he : IsEquilibrium a b ε I ve we) (x : ℝ × ℝ) :
    field a b ε I x = linearizedDrift b ε ve (x - (ve, we)) + driftRemainder ve (x - (ve, we)) := by
  rw [field, vField_eq_restFactor he, wField_eq_shift he]
  ext <;> simp [linearizedDrift, jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    restFactor, driftRemainder] <;> ring

/-- The radius factor `γ(r) = r²/3 + |ve| r` for the drift remainder at voltage `ve`,
defined for every real `r`. -/
def remainderModulus (ve r : ℝ) : ℝ := r ^ 2 / 3 + |ve| * r

/-- For every real voltage `ve`, the radius factor tends to zero as `r` tends to zero. -/
theorem tendsto_remainderModulus (ve : ℝ) : Tendsto (remainderModulus ve) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (remainderModulus ve) := by unfold remainderModulus; fun_prop
  simpa [remainderModulus] using hc.tendsto 0

/-- For any real voltage `ve` and displacement `z` of Euclidean norm at most `r`, the
Euclidean norm of the drift remainder is at most `(r²/3 + |ve| r)` times the norm of `z`. -/
theorem norm_driftRemainder_le (ve : ℝ) {z : ℝ × ℝ} {r : ℝ} (hz : ‖toLp 2 z‖ ≤ r) :
    ‖toLp 2 (driftRemainder ve z)‖ ≤ remainderModulus ve r * ‖toLp 2 z‖ := by
  have hu : |z.1| ≤ ‖toLp 2 z‖ := by
    rw [← Real.norm_eq_abs]
    exact WithLp.norm_fst_le ℝ (toLp 2 z)
  have hur := hu.trans hz
  have hr := (norm_nonneg _).trans hz
  rw [driftRemainder, norm_toLp_fst, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ (|z.1 / 3| + |ve|) * |z.1| ^ 2 := by gcongr; exact abs_add_le _ _
    _ = (|z.1| / 3 + |ve|) * (|z.1| * |z.1|) := by norm_num [abs_div, sq]
    _ ≤ (r / 3 + |ve|) * (r * ‖toLp 2 z‖) := by gcongr
    _ = _ := by unfold remainderModulus; ring

/-- Recovery-channel noise with a real amplitude, either constant or proportional to recovery. -/
inductive ChannelNoise where
  | additive (σ : ℝ)
  | multiplicative (σ : ℝ)

/-- The noise vector at state `(v, w)` is `(0, σ)` for additive noise and `(0, σ w)`
for multiplicative noise. -/
def ChannelNoise.coeff (noise : ChannelNoise) (x : ℝ × ℝ) : ℝ × ℝ :=
  match noise with
  | .additive σ => (0, σ)
  | .multiplicative σ => (0, σ * x.2)

/-- At a displacement `z` from a state `e`, the change in noise coefficient is zero for
additive noise and `(0, σ z₂)` for multiplicative noise. -/
theorem ChannelNoise.coeff_add_sub (noise : ChannelNoise) (z e : ℝ × ℝ) :
    noise.coeff (z + e) - noise.coeff e =
      match noise with
      | .additive _ => 0
      | .multiplicative σ => (0, σ * z.2) := by
  cases noise <;> ext <;> simp [coeff, mul_add]

end MathlibExt.Biology.Biophysics.FitzHughNagumo
