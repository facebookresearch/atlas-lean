/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConvexIncidenceSEIQR
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.LocalProperty
public import MathlibExt.Probability.ItoIntegral

/-!
# The stochastic SEIQR model with general incidence

The target combines global well-posedness, stochastic permanence and conditional extinction.
The coordinates are susceptible, exposed, infectious, quarantined and recovered, in that order.
Permanence concerns the norm of the whole state, not persistence of infection. No assertion of
geometric ergodicity on the open orthant is included.
-/

public section

namespace WantedExt.Biology.Epidemiology.StochasticSEIQR

open Domains.Biology.Epidemiology.ConvexIncidenceSEIQR
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- **Drift of the SEIQR model with general incidence.** Write the state as $(S,E,I,Q,R)$
for susceptible, exposed, infectious, quarantined and recovered populations. The real parameters
are recruitment $b$, transmission $β$, natural and disease mortality $μ,ν$, vaccination $η$,
progression $λ$, recovery $γ$, release $τ$ and quarantine rates $d_1,d_2,d_3$ for $I,E,S$.
For a real function $h$, put $f=β S h(\max(I,0))$. The five components are
$b-f-(η+μ+d_3)S$, $f-(λ+μ+d_2)E$, $λE-(μ+ν+γ+d_1)I$,
$d_3 S+d_2 E+d_1 I-(μ+τ)Q$ and $ηS+τQ+γI-μR$.
Here $λ$ is `progression` and $ν$ is `ε` in the shared rate record. The convex incidence
term is switched off, so the record's $δ$ plays no role. The extension to negative $I$
uses only the value of $h$ at zero.

Source: [B. Boukanjime and M. Maama, *Stochastic dynamics and probability analysis for a
generalized epidemic model with environmental noise* (arXiv:2412.00405, 2024,
Section 2)][boukanjime2024stochastic] (not read; unverified). -/
noncomputable def seiqrDrift (p : Rates) (h : ℝ → ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let f := p.β * x 0 * h (max (x 2) 0)
  Rates.field { p with β := 0 } x + ![-f, f, 0, 0, 0]

/-- **Global Itô solution of the stochastic SEIQR system.** Fix rates $p$, an incidence function
$h$, real noise coefficients $σ_i$, a filtration $F$, a measure $P$ and real drivers $B_i$.
Indices $0$ through $4$ correspond to the susceptible, exposed, infectious, quarantined and
recovered populations. The Brownian laws are imposed separately. A solution $X$ from state $x$
is progressive, has almost surely continuous paths and starts at $x$ almost surely.
For a common sequence of finite stopping times increasing almost surely to infinity, each
coordinate satisfies the stopped equation for
$dX_i = a_i(X)\,dt + σ_i X_i\,dB_i$, where $a$ is the general-incidence SEIQR drift.
For each stop and each time $t$, the drift is pathwise integrable up to the earlier time
almost surely. The noise integrand, set to zero after the stop, is Itô-approximable on
$[0,t]$ and the equation holds almost surely at that time with the $L^2$ Itô integral.
Positivity is not part of the solution definition.

Source: [B. Boukanjime and M. Maama, *Stochastic dynamics and probability analysis for a
generalized epidemic model with environmental noise* (arXiv:2412.00405, 2024,
Section 2)][boukanjime2024stochastic] (not read; unverified). -/
def IsSEIQRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : Fin 5 → ℝ≥0 → Ω → ℝ) (p : Rates) (h : ℝ → ℝ)
    (σ x : Fin 5 → ℝ) (X : ℝ≥0 → Ω → Fin 5 → ℝ) : Prop :=
  IsProgressive F X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ X 0 ω = x) ∧
    ∃ θ : ℕ → Ω → ℝ≥0, IsLocalizingSequence F (fun n ω ↦ (θ n ω : WithTop ℝ≥0)) P ∧
      ∀ (n : ℕ) (i : Fin 5) (t : ℝ≥0),
        let H := fun (s : ℝ≥0) (ω : Ω) ↦ if s ≤ θ n ω then σ i * X s ω i else 0
        IsItoApproximable P F H t ∧
          ∀ᵐ ω ∂P,
            let T := min t (θ n ω)
            let a := fun u : ℝ ↦ seiqrDrift p h (X u.toNNReal ω) i
            IntervalIntegrable a volume 0 T ∧
              X T ω i = x i + (∫ u in (0 : ℝ)..T, a u) + itoIntegral P F (B i) H t ω

/-- **Well-posedness, permanence and extinction for stochastic SEIQR.** Let the five drivers be
independent standard Brownian motions on a filtered probability space, adapted with each vector
increment independent of the past. Take strictly positive recruitment, transmission, mortality,
vaccination, progression, recovery, quarantine and release rates and noise coefficients.
The nonnegative incidence function $h$ is twice continuously differentiable on $[0,∞)$, vanishes
at zero, has positive right derivative there and has nonincreasing $h(u)/u$ for $u>0$.

* From every strictly positive state there is a global solution, unique up to
  indistinguishability for the same drivers. Almost surely it stays strictly positive for all time.
* For each $0<ε<1$ there are $0<κ<χ$ independent of the initial state such that for every such
  solution the limiting upper probability of Euclidean norm greater than $χ$ is less than $ε$,
  and the limiting lower probability of norm at least $κ$ is at least $1-ε$.
* Write $S_* = b/(η+μ+d_3)$, $Q_*=d_3 S_* /(μ+τ)$ and $R_*=(η S_* + τ Q_*)/μ$.
  Put $r=βh'(0)S_*-μ$ and $v=\min(σ_E^2,σ_I^2)$, using the exposed and infectious noises.
  If $2μ$ exceeds every noise variance and $v>4r$, then $r-v/4<0$ and almost surely
  the limsup of $\log(E(t)+I(t))/t$ is at most $r-v/4$. The bound uses eventual inequalities
  with arbitrary positive error, allowing a limsup of negative infinity. Almost surely the
  averages over $[0,t]$ of $S,Q,R$ converge to $S_*,Q_*,R_*$, respectively.

Source: [B. Boukanjime and M. Maama, *Stochastic dynamics and probability analysis for a
generalized epidemic model with environmental noise* (arXiv:2412.00405, 2024, Section 2,
Theorem 3.1, Definitions 1–3, Theorem 4.1, Lemma 1, Definition 4, Theorem 5.1 and
Corollary 1)][boukanjime2024stochastic] (not read; unverified). -/
theorem_wanted wellPosed_permanent_extinction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hF : ∀ i, Adapted F (B i)) (hind : iIndepFun (fun i ω t ↦ B i t ω) P)
    (hinc : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance) (F s) P)
    (p : Rates) (hb : 0 < p.b) (hβ : 0 < p.β) (hμ : 0 < p.μ) (hη : 0 < p.η)
    (hprog : 0 < p.progression) (hν : 0 < p.ε) (hγ : 0 < p.γ) (hτ : 0 < p.τ)
    (hd₁ : 0 < p.d₁) (hd₂ : 0 < p.d₂) (hd₃ : 0 < p.d₃)
    (σ : Fin 5 → ℝ) (hσ : ∀ i, 0 < σ i) (h : ℝ → ℝ)
    (hpos : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ h u) (hreg : ContDiffOn ℝ 2 h (Set.Ici 0))
    (hz : h 0 = 0) (hslope : 0 < derivWithin h (Set.Ici 0) 0)
    (hratio : AntitoneOn (fun u ↦ h u / u) (Set.Ioi 0)) :
    let Sol := IsSEIQRSolution P F B p h σ
    let size := fun x : Fin 5 → ℝ ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 5))‖
    let r := p.β * derivWithin h (Set.Ici 0) 0 * p.diseaseFree 0 - p.μ
    let v := min (σ 1 ^ 2) (σ 2 ^ 2)
    (∀ x : Fin 5 → ℝ, (∀ i, 0 < x i) → ∃ X, Sol x X ∧
      (∀ᵐ ω ∂P, ∀ t i, 0 < X t ω i) ∧
      ∀ Y, Sol x Y → ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ∧
    (∀ ε : ℝ, ε ∈ Set.Ioo 0 1 → ∃ κ χ : ℝ, 0 < κ ∧ κ < χ ∧
      ∀ x : Fin 5 → ℝ, (∀ i, 0 < x i) → ∀ X, Sol x X →
        limsup (fun t ↦ P.real {ω | χ < size (X t ω)}) atTop < ε ∧
        1 - ε ≤ liminf (fun t ↦ P.real {ω | κ ≤ size (X t ω)}) atTop) ∧
    ((∀ i, σ i ^ 2 < 2 * p.μ) → 4 * r < v → r - v / 4 < 0 ∧
      ∀ x : Fin 5 → ℝ, (∀ i, 0 < x i) → ∀ X, Sol x X → ∀ᵐ ω ∂P,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
          Real.log (X t ω 1 + X t ω 2) / (t : ℝ) ≤ r - v / 4 + ε) ∧
        ∀ i ∈ ({0, 3, 4} : Set (Fin 5)),
          Tendsto (fun t : ℝ≥0 ↦ (∫ u in (0 : ℝ)..t, X u.toNNReal ω i) / (t : ℝ))
            atTop (𝓝 (p.diseaseFree i)))

end WantedExt.Biology.Epidemiology.StochasticSEIQR
