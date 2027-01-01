/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import MathlibExt.Analysis.ODE.LaSalle
public import MathlibExt.Analysis.ODE.PlanarFlowStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two-stage Aedes life cycle

The state `(m, p)` records adult females and pre-adults, in that order.
-/

@[expose] public noncomputable section

namespace AedesLifeCycle

open Set
open MathlibExt.Analysis.ODE (IsForwardInvariant)
open MathlibExt.Analysis.ODE.PlanarFlowStability (IsPeriodicOrbit IsSaddle)
open MathlibExt.Biology.Dynamics.PlanarStability (linearType)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (LocallyAsymptoticallyStable)

structure Params where
  κ : ℝ  -- female fraction
  ζ : ℝ  -- pupa-to-adult fraction
  χ : ℝ  -- larva-to-pupa fraction
  ω : ℝ  -- maturation rate
  ε : ℝ  -- adult mortality
  π : ℝ  -- pre-adult mortality
  φ : ℝ  -- low-density oviposition rate
  C : ℝ  -- carrying capacity
  ψ : ℝ → ℝ  -- saturation function

def Params.field (q : Params) (x : ℝ × ℝ) : ℝ × ℝ :=
  (q.κ * q.ζ * q.χ * q.ω * x.2 - q.ε * x.1,
   q.φ * x.1 * q.ψ (x.2 / q.C) - (q.π + q.ω) * x.2)

def Params.region (q : Params) : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc 0 q.C

def Params.offspringNumber (q : Params) : ℝ :=
  q.κ * q.ω * q.ζ * q.χ * q.φ / (q.ε * (q.π + q.ω))

-- The low-density factors are lifetime oviposition, maturation and the three fractions.
lemma Params.offspringNumber_eq (q : Params) :
    q.offspringNumber = q.φ / q.ε * (q.ω / (q.π + q.ω)) * (q.κ * q.ζ * q.χ) := by
  unfold offspringNumber
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma Params.field_zero (q : Params) : q.field 0 = 0 := by simp [field]

-- The equilibrium equations away from the axis p = 0.
lemma Params.field_eq_zero_iff (q : Params) (x : ℝ × ℝ) (hp : 0 < x.2) (hε : 0 < q.ε)
    (hω : 0 < q.ω) (hκ : 0 < q.κ) (hζ : 0 < q.ζ) (hχ : 0 < q.χ) (hφ : 0 < q.φ) :
    q.field x = 0 ↔
      x.1 = q.κ * q.ω * q.ζ * q.χ * x.2 / q.ε ∧ q.ψ (x.2 / q.C) = 1 / q.offspringNumber := by
  simp only [field, Prod.mk_eq_zero, sub_eq_zero, offspringNumber]
  have he : q.κ * q.ζ * q.χ * q.ω * x.2 = q.ε * x.1 ↔
      x.1 = q.κ * q.ω * q.ζ * q.χ * x.2 / q.ε := by
    rw [eq_div_iff hε.ne', eq_comm]
    ring_nf
  rw [he]
  refine and_congr_right fun hm => ?_
  rw [hm]
  field_simp

-- Nonlinear stability relative to the biological region and node type of the actual derivative.
def Params.IsStableNode (q : Params) (x : ℝ × ℝ) : Prop :=
  x ∈ q.region ∧ q.field x = 0 ∧ LocallyAsymptoticallyStable q.field q.region x ∧
    ∃ J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt q.field J x ∧
      let u := J (1, 0)
      let v := J (0, 1)
      linearType (u.1 + v.2) (u.1 * v.2 - u.2 * v.1) = .stableNode

/-- **Basic offspring number and absence of intrinsic cycles.** Pliego Pliego, Velázquez-Castro
and Fraguela-Collar study `m' = κ ζ χ ω p - ε m`, `p' = φ m ψ(p/C) - (π + ω) p`. Here
`C, ε, ω, φ > 0`, `π ≥ 0`, and `κ, ζ, χ ∈ (0, 1]`. We use the continuously differentiable
version with `ψ : ℝ → ℝ` mapping `[0, 1]` into itself, `ψ(0) = 1`, `ψ(1) = 0` and `ψ' < 0`
on `(0, 1)`. Write `Ω = [0, ∞) × [0, C]` and `R = κ ω ζ χ φ / (ε (π + ω))`.

The authors' claims in this formulation are:

* Nonnegative initial data other than zero give strictly positive components at each positive
  time of existence. Every initial state in `Ω` admits a forward solution in `Ω`, and all
  solutions starting there stay there with `p < C` at positive times.
* For `0 < R < 1` the origin is the only equilibrium in `Ω` and is a locally asymptotically
  stable node. For `R > 1` the origin is a saddle and `Ω` contains exactly one positive
  equilibrium. It satisfies `ψ(p/C) = 1/R`, `m = κ ω ζ χ p / ε` and is a locally asymptotically
  stable node. Stability and attraction are relative to `Ω`; a node here has two negative real
  eigenvalues, counted with multiplicity.
* For every `R > 0` there is no nonconstant periodic solution in `Ω`.

Source: [E. Pliego Pliego, J. Velázquez-Castro and A. Fraguela-Collar, *Seasonality on the life
cycle of Aedes aegypti mosquito and its effects on dengue outbreaks* (§§2–3, Theorems 1–2, and
the section on existence of periodic solutions) (not read; unverified)][pliego2016aedes]. -/
theorem_wanted offspringNumber_and_noIntrinsicCycles (q : Params)
    (hC : 0 < q.C) (hε : 0 < q.ε) (hω : 0 < q.ω) (hφ : 0 < q.φ) (hπ : 0 ≤ q.π)
    (hκ : q.κ ∈ Ioc 0 1) (hζ : q.ζ ∈ Ioc 0 1) (hχ : q.χ ∈ Ioc 0 1)
    (hψ : ContDiff ℝ 1 q.ψ) (hψ' : ∀ x ∈ Ioo (0 : ℝ) 1, deriv q.ψ x < 0)
    (hmap : MapsTo q.ψ (Icc 0 1) (Icc 0 1)) (hzero : q.ψ 0 = 1) (hone : q.ψ 1 = 0) :
    IsForwardInvariant q.field q.region ∧
    (∀ T > 0, ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ => q.field) (Icc 0 T) →
      (0 ≤ (γ 0).1 → 0 ≤ (γ 0).2 → 0 < (γ 0).1 + (γ 0).2 →
        0 < (γ T).1 ∧ 0 < (γ T).2) ∧
      (γ 0 ∈ q.region → γ T ∈ q.region ∧ (γ T).2 < q.C)) ∧
    (0 < q.offspringNumber → q.offspringNumber < 1 →
      q.IsStableNode 0 ∧ ∀ x ∈ q.region, q.field x = 0 → x = 0) ∧
    (1 < q.offspringNumber → IsSaddle q.field 0 ∧
      ∃ x : ℝ × ℝ, 0 < x.1 ∧ 0 < x.2 ∧ q.IsStableNode x ∧
        (∀ y ∈ q.region, 0 < y.1 → 0 < y.2 → q.field y = 0 → y = x) ∧
        q.ψ (x.2 / q.C) = 1 / q.offspringNumber ∧
        x.1 = q.κ * q.ω * q.ζ * q.χ * x.2 / q.ε) ∧
    (0 < q.offspringNumber → ¬ ∃ γ, IsPeriodicOrbit q.field q.region γ)

end AedesLifeCycle
