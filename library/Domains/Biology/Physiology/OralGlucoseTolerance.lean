/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Basic.NNReal.Defs

/-!
# Oral glucose tolerance test

The jejunal amount is supplied as a function of nonnegative time. This makes its current
and delayed values come from the same history. The other four inputs are current values;
`rates` specifies neither initial conditions nor a solution of the differential equations.
-/

@[expose] public section

namespace Domains.Biology.Physiology.OralGlucoseTolerance

open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)
open scoped NNReal

/-- **Parameters of the oral glucose tolerance model.** The sixteen transport, uptake,
production, basal and secretion parameters are all strictly positive real numbers.

Source: [S. Contreras, D. Medina-Ortiz, C. Conca and Á. Olivera-Nappa, *A Novel Synthetic
Model of the Glucose-Insulin System for Patient-Wise Inference of Physiological Parameters
From Small-Size OGTT Data* (Results, Figure 2, equations (1)–(5), (8)–(9) and model
summary)][contreras2020ogtt]. -/
structure Parameters where
  /-- Stomach emptying coefficient. -/
  kjs : {x : ℝ // 0 < x}
  /-- Transfer coefficient from the jejunum to the ileum. -/
  kjl : {x : ℝ // 0 < x}
  /-- Transit time to the ileum. -/
  τ : {x : ℝ // 0 < x}
  /-- Jejunal absorption coefficient. -/
  kgj : {x : ℝ // 0 < x}
  /-- Ileal absorption coefficient. -/
  kgl : {x : ℝ // 0 < x}
  /-- Glucose bioavailability. -/
  η : {x : ℝ // 0 < x}
  /-- Insulin-independent glucose uptake coefficient. -/
  kxg : {x : ℝ // 0 < x}
  /-- Insulin-dependent glucose uptake coefficient. -/
  kxgi : {x : ℝ // 0 < x}
  /-- Numerator of the hepatic glucose production law. -/
  kLambda : {x : ℝ // 0 < x}
  /-- Additive constant in the hepatic production denominator. -/
  k₂ : {x : ℝ // 0 < x}
  /-- Basal glucose concentration. -/
  Gb : {x : ℝ // 0 < x}
  /-- Basal insulin concentration. -/
  Ib : {x : ℝ // 0 < x}
  /-- Incretin contribution per unit of glucose absorption. -/
  fgj : {x : ℝ // 0 < x}
  /-- Insulin removal coefficient. -/
  kxi : {x : ℝ // 0 < x}
  /-- Half-saturation ratio of the Hill response. -/
  β : {x : ℝ // 0 < x}
  /-- Hill exponent. -/
  γ : {x : ℝ // 0 < x}

/-- **Glucose and insulin rates in the oral glucose tolerance test.** Given positive real
parameters, nonnegative time `t`, nonnegative stomach and ileum amounts `S` and `L`, a
nonnegative jejunal amount `J` on nonnegative times, positive blood glucose `G` and
nonnegative insulin `I`, return the instantaneous rates in order `(S, J, L, G, I)`.

Put `φ = 0` before `τ` and `φ = J(t - τ)` from `τ` onward, `A = kgj J(t) + kgl L`,
`P = kLambda / (k₂ + G)` and `z = (G + fgj A) / Gb`. The five rates are `-kjs S`,
`kjs S - (kgj + kjl) J(t)`, `kjl φ - kgl L`, `-(kxg + kxgi I) G + P + η A` and
`kxi Ib ((1 + β^γ) hill(γ, β, z) - I / Ib)`. Equation (9) is written here with the Hill input
normalized by basal glucose.

Source: [S. Contreras, D. Medina-Ortiz, C. Conca and Á. Olivera-Nappa, *A Novel Synthetic
Model of the Glucose-Insulin System for Patient-Wise Inference of Physiological Parameters
From Small-Size OGTT Data* (Results, Figure 2, equations (1)–(5), (8)–(9) and model
summary)][contreras2020ogtt]. -/
noncomputable def rates (p : Parameters) (t S : ℝ≥0) (J : ℝ≥0 → ℝ≥0) (L : ℝ≥0)
    (G : {x : ℝ // 0 < x}) (I : ℝ≥0) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let τ := NNReal.mk p.τ.val p.τ.property.le
  let φ : ℝ := if t < τ then 0 else J (t - τ)
  let A := p.kgj.val * (J t : ℝ) + p.kgl.val * (L : ℝ)
  let P := p.kLambda.val / (p.k₂.val + G.val)
  let z := (G.val + p.fgj.val * A) / p.Gb.val
  (-p.kjs.val * S,
   p.kjs.val * S - (p.kgj.val + p.kjl.val) * J t,
   p.kjl.val * φ - p.kgl.val * L,
   -(p.kxg.val + p.kxgi.val * I) * G.val + P + p.η.val * A,
   p.kxi.val * p.Ib.val * ((1 + p.β.val ^ p.γ.val) * hill p.γ.val p.β.val z - I / p.Ib.val))

end Domains.Biology.Physiology.OralGlucoseTolerance
