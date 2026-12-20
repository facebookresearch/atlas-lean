/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Land model of human cardiac active tension

This module defines the Land model of human cardiac active tension, a system of ordinary
differential equations for the active tension of a human cardiomyocyte, driven by the cell stretch
and the intracellular calcium concentration. `landModel` bundles the model's dynamic relation at
a time and its steady-state duty-ratio calibration relation, and its docstring states both.

The other declarations, `Parameters` and `State` (the model's parameters and six state variables)
and the formulas `unblocked`, `calciumSensitivity`, `unbindingW`, `unbindingS`, `hPrime`,
`lengthFactor`, `activeTension` and `rates` (the right-hand sides of the six differential
equations), are undocumented parts of the model that the docstring of `landModel` states.

The declarations keep the namespace `WantedExt.Biology.LandModelWanted`, so their full names,
and the page linked to `landModel`, are unchanged.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.LandModelWanted

structure Parameters where
  nTRPN : ℝ
  nTm : ℝ
  kTRPN : ℝ
  kb : ℝ
  ku : ℝ
  kuw : ℝ
  kwu : ℝ
  kws : ℝ
  ksu : ℝ
  Aw : ℝ
  As : ℝ
  cw : ℝ
  cs : ℝ
  γw : ℝ
  γs : ℝ
  CaT50ref : ℝ
  β0 : ℝ
  β1 : ℝ
  Tref : ℝ
  rs : ℝ

structure State where
  CaTRPN : ℝ
  B : ℝ
  W : ℝ
  S : ℝ
  ζw : ℝ
  ζs : ℝ

def unblocked (x : State) : ℝ := (1 - x.B) - x.S - x.W

def calciumSensitivity (p : Parameters) (stretch : ℝ) : ℝ :=
  p.CaT50ref + p.β1 * (min stretch 1.2 - 1)

def unbindingW (p : Parameters) (ζw : ℝ) : ℝ := p.γw * |ζw|

def unbindingS (p : Parameters) (ζs : ℝ) : ℝ :=
  if ζs + 1 < 0 then p.γs * (-ζs - 1)
  else if 1 < ζs + 1 then p.γs * ζs
  else 0

def hPrime (p : Parameters) (stretch : ℝ) : ℝ :=
  1 + p.β0 * (stretch + min stretch 0.87 - 1.87)

def lengthFactor (p : Parameters) (stretch : ℝ) : ℝ :=
  max 0 (hPrime p (min stretch 1.2))

def activeTension (p : Parameters) (stretch : ℝ) (x : State) : ℝ :=
  lengthFactor p stretch * (p.Tref / p.rs) * ((x.ζs + 1) * x.S + x.ζw * x.W)

def rates (p : Parameters) (stretch stretchDot Ca : ℝ) (x : State) : State where
  CaTRPN := p.kTRPN * ((Ca / calciumSensitivity p stretch) ^ p.nTRPN *
    (1 - x.CaTRPN) - x.CaTRPN)
  B := p.kb * x.CaTRPN ^ (-p.nTm / 2) * unblocked x -
    p.ku * x.CaTRPN ^ (p.nTm / 2) * x.B
  W := p.kuw * unblocked x - p.kwu * x.W - p.kws * x.W - unbindingW p x.ζw * x.W
  S := p.kws * x.W - p.ksu * x.S - unbindingS p x.ζs * x.S
  ζw := p.Aw * stretchDot - p.cw * x.ζw
  ζs := p.As * stretchDot - p.cs * x.ζs

/-- **The Land model of human cardiac active tension.** For real parameters `p`, the model
consists of a dynamic relation at a real time `t` and a steady-state duty-ratio calibration
relation. The dynamic relation requires `nTRPN > 0`, `rs > 0`, differentiable stretch
`λ(t) > 0`, calcium `Ca(t) ≥ 0`, `CaT50(t) > 0` and `0 < q(t) ≤ 1`, where `q = CaTRPN`.
With `U = (1 - B) - S - W`, its six defining derivative equations are
`q' = kTRPN ((Ca / CaT50)^nTRPN (1 - q) - q)`,
`B' = kb q^(-nTm/2) U - ku q^(nTm/2) B`,
`W' = kuw U - kwu W - kws W - γwu W`, `S' = kws W - ksu S - γsu S`,
`ζw' = Aw λ' - cw ζw` and `ζs' = As λ' - cs ζs`.
Here `γwu = γw |ζw|`; `γsu` is `γs (-ζs - 1)` when `ζs + 1 < 0`, `γs ζs` when
`ζs + 1 > 1`, and zero when `ζs + 1 ∈ [0, 1]`. Length dependence is
`CaT50 = CaT50ref + β1 (min(λ, 1.2) - 1)`,
`hPrime(z) = 1 + β0 (z + min(z, 0.87) - 1.87)` and
`h(λ) = max(0, hPrime(min(λ, 1.2)))`; `hPrime` denotes an auxiliary function.
The active tension is `Ta = h(λ) (Tref / rs) ((ζs + 1) S + ζw W)`, where `Tref`
is the maximal active tension at resting length. The calibration relation requires an
admissible state with all six rates zero under fixed stretch and calcium (`λ' = 0`),
`U + W + S > 0` and `rs = S / (U + W + S)` at that steady state.
All derivatives are `HasDerivAt` conditions at the supplied time, all powers have real
exponents, and the remaining parameters are arbitrary reals. The relations define the
model without asserting existence of a trajectory or a calibration steady state.

Source: S. Land, S. J. Park-Holohan, N. P. Smith, C. G. dos Remedios, J. C. Kentish and
S. A. Niederer, "A model of cardiac contraction based on novel measurements of tension
development in human cardiomyocytes", Journal of Molecular and Cellular Cardiology 106
(2017), 68–83, https://doi.org/10.1016/j.yjmcc.2017.03.008. Authors' accepted manuscript,
Section 3.2.1, equations (9)–(10); Section 3.2.2, equations (11)–(17) and (20);
Section 3.2.3, equations (29)–(32). -/
def landModel (p : Parameters) :
    { model :
        ((ℝ → ℝ) → (ℝ → ℝ) → (ℝ → State) → (ℝ → ℝ) → ℝ → Prop) ×
          (ℝ → ℝ → State → Prop) //
      (∀ (stretch Ca : ℝ → ℝ) (x : ℝ → State) (Ta : ℝ → ℝ) (t : ℝ),
        model.1 stretch Ca x Ta t ↔
          let v := rates p (stretch t) (deriv stretch t) (Ca t) (x t)
          0 < p.nTRPN ∧ 0 < p.rs ∧
          0 < stretch t ∧ HasDerivAt stretch (deriv stretch t) t ∧ 0 ≤ Ca t ∧
          0 < calciumSensitivity p (stretch t) ∧ 0 < (x t).CaTRPN ∧ (x t).CaTRPN ≤ 1 ∧
          HasDerivAt (fun s => (x s).CaTRPN) v.CaTRPN t ∧
          HasDerivAt (fun s => (x s).B) v.B t ∧
          HasDerivAt (fun s => (x s).W) v.W t ∧
          HasDerivAt (fun s => (x s).S) v.S t ∧
          HasDerivAt (fun s => (x s).ζw) v.ζw t ∧
          HasDerivAt (fun s => (x s).ζs) v.ζs t ∧
          Ta t = activeTension p (stretch t) (x t)) ∧
      (∀ (stretch Ca : ℝ) (x : State),
        model.2 stretch Ca x ↔
          let v := rates p stretch 0 Ca x
          0 < p.nTRPN ∧ 0 < p.rs ∧ 0 < stretch ∧ 0 ≤ Ca ∧
          0 < calciumSensitivity p stretch ∧ 0 < x.CaTRPN ∧ x.CaTRPN ≤ 1 ∧
          v.CaTRPN = 0 ∧ v.B = 0 ∧ v.W = 0 ∧ v.S = 0 ∧ v.ζw = 0 ∧ v.ζs = 0 ∧
          0 < unblocked x + x.W + x.S ∧
          p.rs = x.S / (unblocked x + x.W + x.S)) } :=
  ⟨(_, _), fun _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.LandModelWanted
