/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Oxygen and lactate selection in a phenotype-structured tumour

A target definition of the coupled cell, oxygen, glucose and lactate equations.
-/

open MeasureTheory Set

namespace Domains.Biology.CancerGenomics

/-- The solution predicate for selection by hypoxia and acidity, not an existence assertion.
For `0 < t ≤ T` and distance `x ∈ [0,L]` from the vessel, `n` is nonnegative on the unit
square of acidity and hypoxia resistance traits, in that order. It is Lebesgue integrable
there with integral `ρ`; where `ρ > 0`, `μ` is the pair of first moments divided by `ρ`,
and otherwise `μ` is unrestricted. Cell flux vanishes on both spatial ends and each trait
face. In the interior, `∂ₜn = βₙ ∂ₓₓn + θ Δᵧn + R n`.

The oxygen weight `w` rises linearly from zero to one between `Omin` and `Omax`, and the
acidity optimum rises likewise between lactate levels `Lmin` and `Lmax`, both constant
outside their thresholds. Oxidative and glycolytic rates are `pO = γO O w / (αO + O)` and
`pG = γG G (1 - w) / (αG + G)` for oxygen `O` and glucose `G`, with nonzero denominators
where evaluated. Fitness `R` is their sum less `κρ` and the squared deviations of the two
traits from the acidity optimum and `1 - w`, weighted by `ηL` and `ηO` respectively.

Oxygen, glucose and lactate diffuse with coefficients `βO, βG, βL` and decay at rates
`decayO, decayG, decayL`. Oxygen and glucose have sinks `ζO pO ρ` and `ζG pG ρ`; lactate has source
`ζL pG ρ`. At every positive time the vessel levels are `Obar > Omax`, `Gbar > 0` and
`0 < Llow < Lmin`; at the far end `0 < Olow < Omin`, `0 < Glow < Gbar` and lactate has
zero flux. Derivatives at the time and space boundaries are one-sided. The interval lengths,
`βₙ, θ, κ, ηO, ηL` and the ordered thresholds are positive. The parameter bounds restrict
the model inputs, not the type of the fields.

Source: [G. Fiandaca, M. E. Delitala, T. Lorenzi, *A Mathematical Study of the Influence of
Hypoxia and Acidity on the Evolutionary Dynamics of Cancer*, Bull. Math. Biol. 83 (2021),
PMCID PMC8205926 (Equations (1), (4)–(17), Assumptions 1–7)][fiandaca2021]
(not read; unverified). -/
public def_wanted hypoxiaAciditySelection
    (T L βₙ θ ηO ηL κ Omin Omax Lmin Lmax : ℝ)
    (γO γG αO αG βO βG βL decayO decayG decayL ζO ζG ζL : ℝ)
    (Obar Gbar Llow Olow Glow : ℝ)
    (_hT : 0 < T) (_hL : 0 < L) (_hβ : 0 < βₙ) (_hθ : 0 < θ)
    (_hηO : 0 < ηO) (_hηL : 0 < ηL) (_hκ : 0 < κ)
    (_hO : 0 < Omin ∧ Omin < Omax) (_hLactate : 0 < Lmin ∧ Lmin < Lmax)
    (_hVessel : Omax < Obar ∧ 0 < Gbar ∧ 0 < Llow ∧ Llow < Lmin)
    (_hFar : 0 < Olow ∧ Olow < Omin ∧ 0 < Glow ∧ Glow < Gbar) :
    { satisfies : (ℝ → ℝ → ℝ × ℝ → ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) →
        (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ × ℝ) → Prop //
      ∀ n oxygen glucose lactate ρ μ,
        let unit := Icc (0 : ℝ) 1
        let square := unit ×ˢ unit
        let w := fun o : ℝ => if Omax ≤ o then 1 else if o ≤ Omin then 0
          else 1 - (Omax - o) / (Omax - Omin)
        let φL := fun l : ℝ => if l ≤ Lmin then 0 else if Lmax ≤ l then 1
          else (l - Lmin) / (Lmax - Lmin)
        let twice := fun (f : ℝ → ℝ) (x : ℝ) =>
          DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x
        let noFlux := fun (f : ℝ → ℝ) (b : ℝ) =>
          HasDerivWithinAt f 0 (Icc 0 b) 0 ∧ HasDerivWithinAt f 0 (Icc 0 b) b
        satisfies n oxygen glucose lactate ρ μ ↔
          (∀ t : ℝ, 0 < t →
            oxygen t 0 = Obar ∧ glucose t 0 = Gbar ∧ lactate t 0 = Llow ∧
            oxygen t L = Olow ∧ glucose t L = Glow ∧ HasDerivWithinAt (lactate t) 0 (Icc 0 L) L) ∧
          ∀ t ∈ Ioc 0 T,
            (∀ y ∈ square, noFlux (fun x => n t x y) L) ∧
            (∀ x ∈ Icc 0 L,
              (∀ y ∈ square, 0 ≤ n t x y) ∧ IntegrableOn (n t x) square ∧
              ρ t x = (∫ y in square, n t x y) ∧
              (0 < ρ t x → μ t x = ((∫ y in square, y.1 * n t x y) / ρ t x,
                (∫ y in square, y.2 * n t x y) / ρ t x)) ∧
              ∀ z ∈ unit, noFlux (fun a => n t x (a, z)) 1 ∧ noFlux (fun b => n t x (z, b)) 1) ∧
            ∀ x ∈ Ioo 0 L,
              let o := oxygen t x
              let g := glucose t x
              let l := lactate t x
              let pO := γO * (o / (αO + o)) * w o
              let pG := γG * (g / (αG + g)) * (1 - w o)
              let R := fun y : ℝ × ℝ => pO + pG - ηO * (y.2 - (1 - w o)) ^ 2 -
                ηL * (y.1 - φL l) ^ 2 - κ * ρ t x
              let evolves := fun (u : ℝ → ℝ → ℝ) (β reaction : ℝ) =>
                twice (u t) x ∧ HasDerivWithinAt (fun s => u s x)
                  (β * deriv (deriv (u t)) x + reaction) (Ioc 0 T) t
              αO + o ≠ 0 ∧ αG + g ≠ 0 ∧
              evolves oxygen βO (-decayO * o - ζO * pO * ρ t x) ∧
              evolves glucose βG (-decayG * g - ζG * pG * ρ t x) ∧
              evolves lactate βL (-decayL * l + ζL * pG * ρ t x) ∧
              ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
                let space := fun z => n t z y
                let acidity := fun a => n t x (a, y.2)
                let hypoxia := fun b => n t x (y.1, b)
                twice space x ∧ twice acidity y.1 ∧ twice hypoxia y.2 ∧
                HasDerivWithinAt (fun s => n s x y)
                  (βₙ * deriv (deriv space) x + θ * (deriv (deriv acidity) y.1 +
                    deriv (deriv hypoxia) y.2) + R y * n t x y) (Ioc 0 T) t }

end Domains.Biology.CancerGenomics
