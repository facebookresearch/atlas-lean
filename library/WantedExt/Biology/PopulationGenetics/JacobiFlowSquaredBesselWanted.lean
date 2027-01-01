/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.JacobiFlowSquaredBessel
public import MathlibExt.Analysis.Complex.Loewner.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Conditional

/-!
# Disintegration of squared Bessel flows and the primitive Eve

The drivers below are the restrictions to cumulative rectangles needed by the equations.
The time and initial-label indices in independence assertions contain only the observed
coordinates: arbitrary extensions outside the flow's domain carry no probabilistic claim.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.PopulationGenetics.JacobiFlowSquaredBesselWanted

open JacobiFlow

/-- On a probability space, let a cumulative white noise drive a general BESQ flow of real
dimension `d` and a total BESQ line of dimension `d+e` from `b>0`, strong for the same noise
and absorbed at zero. The positive-mass clock covers all nonnegative times. Following each
line until collision and
then following the total gives a Jacobi `(d,e)` flow, strong for the projected driver (4.7).
Both this driver and the observed flow are independent of the total path. At each deterministic
initial time and label, every compatible solution for this driver agrees almost surely at all
later times. One is absorbing; zero is absorbing precisely under the killed convention.
Sources: Aïdékon, Hu and Shi, *The stochastic Jacobi flow*, arXiv:2306.12716v1,
Definition 4.4, Proposition 4.5 and Theorem 4.6 (4.10)–(4.12). -/
theorem_wanted squaredBessel_disintegration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d e b : ℝ) (hb : 0 < b) (killed : Bool)
    (W : ℝ → ℝ → Ω → ℝ) (S : Ω → ℝ → ℝ → ℝ → ℝ) (f : Ω → ℝ → ℝ)
    (hW : IsDriver P false W) (hS : IsFlow P false killed d 0 W S)
    (hf : IsLine P false true (d + e) 0 0 b W (fun t ω ↦ f ω t))
    (hstrong : StrongFrom P false 0 W (fun t ω ↦ f ω t)) :
    let g := fun ω (x : ℝ) ↦ f ω (max x 0)
    let Y := fun ω ↦ MassCoordinates.transform (followTotal (S ω) (g ω)) (g ω) (inverseClock (g ω))
    (∀ᵐ ω ∂P, ∀ t ≥ 0, ∃ x ≥ 0, (∀ r ∈ Icc 0 x, 0 < f ω r) ∧
      MassCoordinates.clock (g ω) 0 x = t) ∧
    ∃ M : ℝ → ℝ → Ω → ℝ, IsProjectedDriver P W M g ∧ IsDriver P true M ∧
      IsFlow P true killed d e M Y ∧
      IndepFun (fun ω (p : ℝ≥0 × Icc (0 : ℝ) 1) ↦ M p.1 p.2 ω) (fun ω (r : ℝ≥0) ↦ f ω r) P ∧
      IndepFun (fun ω (p : {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.2 ∈ Icc 0 1}) ↦
        Y ω p.1.1 p.1.2.1 p.1.2.2) (fun ω (r : ℝ≥0) ↦ f ω r) P ∧
      ∀ s ≥ 0, ∀ v ∈ Icc 0 1, ∀ X : ℝ → Ω → ℝ, Compatible P s M X →
        IsLine P true killed d e s v M X → ∀ᵐ ω ∂P, ∀ t ≥ s, X t ω = Y ω s t v

/-- Fix a two-sided standard Brownian motion on a probability space. For a non-killed
dimension `d>0`, use the forward local-time flow of `|B|-μL` with `μ=2/d`; for a killed
dimension `d<2`, use its backward local-time flow with `μ=2/(2-d)`. In each direction
one white noise, measurable from `B`, drives these specified squared Bessel lines. For every
real `e` and `b>0`, take the strong total mass of dimension `d+e` from `b`, absorbed at zero,
with that same noise. Follow each line until it meets the total, follow the total thereafter,
and normalize by its mass and inverse clock. There is one Jacobi `(d,e)` flow for all real
`s ≤ t`, measurable from `B`, with one projected-noise driver: translating both times by
any real origin uses increments of that same driver. On the nonnegative half-axis the driver
increments are the mass projection (4.7) and the flow agrees almost surely at all unit labels
with the specified ratio. At `e=0` its restriction there agrees with the corresponding half
of the stopped local-time construction of Remark 4.8.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.2), (2.1)–(2.5), Definitions 4.2–4.4,
(4.7), (4.11)–(4.12), Theorem 4.6, Corollary 4.7 and Remark 4.8. -/
theorem_wanted jacobiFlows_from_one_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ)
    (hB : StatMech.SLE.IsStandardBrownianMotion (fun t ω ↦ B ω t) P) :
    ∀ (d : ℝ) (k : Bool), (if k then d < 2 else 0 < d) →
    let μ : ℝ := if k then 2 / (2 - d) else 2 / d
    let dir : ℝ := if k then -1 else 1
    let L := fun ω ↦ occupationLocalTime (perturbedPath μ (B ω) (signedZeroTime (B ω)))
    let S := fun ω r x a ↦ L ω (sInf {u | a < L ω u (dir * r)}) (dir * x)
    ∃ W : ℝ → ℝ → Ω → ℝ, IsDriver P false W ∧ IsFlow P false k d 0 W S ∧
      (∃ G : (ℝ → ℝ) → (ℝ≥0 × ℝ≥0) → ℝ, Measurable G ∧
        ∀ᵐ ω ∂P, ∀ p : ℝ≥0 × ℝ≥0, W p.1 p.2 ω = G (B ω) p) ∧
      ∀ (e b : ℝ), 0 < b →
        ∃ (f : Ω → ℝ → ℝ) (M : ℝ → ℝ → Ω → ℝ) (Y : Ω → ℝ → ℝ → ℝ → ℝ),
          let g := fun ω (x : ℝ) ↦ f ω (max x 0)
          let ratio := fun ω ↦ MassCoordinates.transform (followTotal (S ω) (g ω))
            (g ω) (inverseClock (g ω))
          let inc := fun h t a ω ↦ M (h + t) a ω - M h a ω
          IsLine P false true (d + e) 0 0 b W (fun t ω ↦ f ω t) ∧
            StrongFrom P false 0 W (fun t ω ↦ f ω t) ∧ IsProjectedDriver P W (inc 0) g ∧
            (∀ h : ℝ, IsDriver P true (inc h) ∧
              IsFlow P true k d e (inc h) (fun ω s t ↦ Y ω (h + s) (h + t))) ∧
            (∀ᵐ ω ∂P, ∀ s ≥ 0, ∀ t ≥ s, ∀ v ∈ Icc 0 1, Y ω s t v = ratio ω s t v) ∧
            (e = 0 → ∀ᵐ ω ∂P, ∀ s ≥ 0, ∀ t ≥ s, ∀ v ∈ Icc 0 1,
              Y ω s t v = fromBrownian μ b (B ω) (dir * s) (dir * t) v) ∧
            ∃ F : (ℝ → ℝ) → {p : ℝ × ℝ × ℝ // p.1 ≤ p.2.1 ∧ p.2.2 ∈ Icc 0 1} → ℝ,
              Measurable F ∧ ∀ᵐ ω ∂P, ∀ p, Y ω p.1.1 p.1.2.1 p.1.2.2 = F (B ω) p

/-- For `μ>0` and a two-sided standard Brownian motion on a probability space, read the
local times `L` of the perturbed path at inverse local times. On each translated half-axis these
lines form a non-killed squared Bessel flow of dimension `2/μ` forwards and a killed flow of
dimension `2-2/μ` backwards. The reverse driver is the negative of the reflected noise.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (2.2)–(2.4), Propositions 2.4 and 2.7. -/
theorem_wanted perturbedPath_besselFlows {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ)
    (hB : StatMech.SLE.IsStandardBrownianMotion (fun t ω ↦ B ω t) P)
    (μ : ℝ) (hμ : 0 < μ) :
    let L := fun ω ↦ occupationLocalTime (perturbedPath μ (B ω) (signedZeroTime (B ω)))
    let S := fun ω r x a ↦ L ω (sInf {t | a < L ω t r}) x
    ∃ W : ℝ → ℝ → Ω → ℝ, ∀ h : ℝ,
      let U := fun t a ω ↦ W (h + t) a ω - W h a ω
      let V := fun t a ω ↦ W (h - t) a ω - W h a ω
      IsDriver P false U ∧ IsDriver P false V ∧
        IsFlow P false false (2 / μ) 0 U (fun ω s t ↦ S ω (h + s) (h + t)) ∧
        IsFlow P false true (2 - 2 / μ) 0 V (fun ω s t ↦ S ω (h - s) (h - t))

/-- For positive `μ,b`, on a probability space with two-sided standard Brownian motion, the
normalized local-time flow of `|B|-μL` stopped at local mass `b` has a forward non-killed
Jacobi `(2/μ,0)` flow on the positive half-axis and a backward killed Jacobi `(2-2/μ,0)`
flow read in the opposite direction on the negative half-axis. Each is independent of the
total local-time profile on its own side. They are restrictions of the same flow, not
independent samples of the two laws.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Corollary 4.7 and Remark 4.8. -/
theorem_wanted localJacobiFlow_half_axes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ)
    (hB : StatMech.SLE.IsStandardBrownianMotion (fun t ω ↦ B ω t) P)
    (μ b : ℝ) (hμ : 0 < μ) (hb : 0 < b) :
    let Y := fun ω ↦ fromBrownian μ b (B ω)
    let L := fun ω ↦ occupationLocalTime (perturbedPath μ (B ω) (signedZeroTime (B ω)))
    let f := fun ω ↦ L ω (sInf {t | b < L ω t 0})
    let observe := fun (dir : ℝ) ω (p : {p : ℝ × ℝ × ℝ //
      0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.2 ∈ Icc 0 1}) ↦ Y ω (dir * p.1.1) (dir * p.1.2.1) p.1.2.2
    ∃ M N : ℝ → ℝ → Ω → ℝ, IsDriver P true M ∧ IsDriver P true N ∧
      IsFlow P true false (2 / μ) 0 M Y ∧
      IsFlow P true true (2 - 2 / μ) 0 N (fun ω r x v ↦ Y ω (-r) (-x) v) ∧
      IndepFun (observe 1) (fun ω (x : ℝ≥0) ↦ f ω x) P ∧
      IndepFun (observe (-1)) (fun ω (x : ℝ≥0) ↦ f ω (-x : ℝ)) P

/-- On a probability space carrying a two-sided standard Brownian motion, take
`μ,b>0`, `δ=2/μ`, and the normalized local-time flow from Remark 4.8. The threshold of the
backward lines that reach one admits a measurable version with initial law `Beta(δ/2,1)`.
At every level it is the normalized local time accumulated up to the first nonnegative time
at which the terminal occupation density vanishes at the perturbed path's position.
Given that initial value, its negative-time and positive-time paths are independent (the
conditional probabilities of past and future events factor). Started at the shared value
they solve the Jacobi martingale problems `(δ,2)` and `(δ,0)`, respectively.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Lemma 5.2 and Proposition 5.10. -/
theorem_wanted primitiveEve_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ)
    (hB : StatMech.SLE.IsStandardBrownianMotion (fun t ω ↦ B ω t) P)
    (μ b : ℝ) (hμ : 0 < μ) (hb : 0 < b) :
    let d := 2 / μ
    let X := fun ω ↦ perturbedPath μ (B ω) (signedZeroTime (B ω))
    let L := fun ω ↦ occupationLocalTime (X ω)
    let f := fun ω ↦ L ω (sInf {t | b < L ω t 0})
    let splitTime := fun ω ↦ sInf {t | 0 ≤ t ∧ f ω (X ω t) = 0}
    ∃ E : ℝ → Ω → ℝ, (∀ r, Measurable (E r)) ∧
      (∀ᵐ ω ∂P, ∀ r, E r ω = eve (fromBrownian μ b (B ω)) r ∧
        E r ω = L ω (splitTime ω) (inverseClock (f ω) r) / f ω (inverseClock (f ω) r)) ∧
      HasLaw (E 0) (betaMeasure (d / 2) 1) P ∧
      (∀ A D : Set (ℝ≥0 → ℝ), MeasurableSet A → MeasurableSet D →
        let m := MeasurableSpace.comap (E 0) inferInstance
        let U := (fun ω (t : ℝ≥0) ↦ E (-t : ℝ) ω) ⁻¹' A
        let V := (fun ω (t : ℝ≥0) ↦ E t ω) ⁻¹' D
        (P⟦U ∩ V | m⟧) =ᵐ[P] fun ω ↦ (P⟦U | m⟧) ω * (P⟦V | m⟧) ω) ∧
      IsJacobiProcess P d 2 (fun t ↦ E (-t : ℝ)) ∧ IsJacobiProcess P d 0 (fun t ↦ E t)

end WantedExt.Biology.PopulationGenetics.JacobiFlowSquaredBesselWanted
