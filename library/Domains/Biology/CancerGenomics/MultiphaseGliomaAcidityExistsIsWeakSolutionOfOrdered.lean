/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Global weak solutions of the multiphase glioma–acidity model for ordered drag

`WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted.exists_isWeakSolution_of_ordered`
proves that the no-flux problem of `Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity` has a
global weak solution with values in the closed state set, with time derivatives in
`L²_loc([0, ∞); H¹(Ω)′)` and with the initial data taken in `L²(Ω)`, for ordered drag coefficients
`K_cm ≤ K_cn ≤ K_mn` under the positivity conditions `Params.PositivityConditions`.

## Proof outline

* **Entropy.** With `κ = 1 + ε_c`, `μ = 1 + ε_m` and `u_n = 1 - u_c - u_m`, the convex entropy
  `u_m log u_m + κ u_n log u_n - S₁ log S₁ / μ + κ u_c log u_c
  - κ ε_m (1 + θ u_c) log (1 + θ u_c) / (μ θ)` satisfies a diffusive flux lower bound up to a
  `-C |∇h|²` term for every acidity pressure `g(h) ≥ 0` (using the ordering of the drag
  coefficients and the first positivity condition at `y = 1`), while the reaction terms are
  bounded separately. The gradient of this function maps the open simplex onto the
  plane, and its inverse expresses the volume fractions through entropy variables; `h` is
  written as `log (1 + exp w)`.
* **Approximation.** In the entropy variables, finite linear combinations of a dense sequence of
  `H¹(Ω)`, with coefficients that are absolutely continuous in time, solve a regularized problem
  with exponential weight in time. It is solved by Brouwer's fixed-point theorem on
  finite-dimensional subspaces and weak compactness.
* **Limit.** The entropy estimate bounds the gradients. An interpolation inequality on compact
  subsets of `Ω` and compactness in time of the moments against the dense sequence give
  convergence almost everywhere, which identifies the limits of the fluxes and reaction terms.
* **Initial data.** The equation in integrated form gives the `L²` initial trace.

The connectedness of `Ω` and the regularity of its boundary are not used.

## Main results

* `WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted.exists_isWeakSolution_of_ordered`

## References

* P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
  acidosis*, arXiv:2106.15241 (2021), Theorem 4.3.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn IsTestFunctionOn)
open Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

/-! ### Definitions -/

/-- `φ ∈ H¹(Ω)` with weak gradient `Dφ`. -/
private def IsH1 {N : ℕ} (Ω : Set (E N)) (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Dφ i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i φ (Dφ i)

/-- The squared `H¹(Ω)` norm. -/
private noncomputable def h1sq {N : ℕ} (Ω : Set (E N)) (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ) : ℝ :=
  (∫ x in Ω, φ x ^ 2) + ∑ i, ∫ x in Ω, Dφ i x ^ 2

/-- The measure on `(0, T) × Ω`. -/
private noncomputable abbrev QT {N : ℕ} (Ω : Set (E N)) (T : ℝ) : Measure (ℝ × E N) :=
  (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)

/-- The measure on `(0, ∞) × Ω`. -/
private noncomputable abbrev Qinf {N : ℕ} (Ω : Set (E N)) : Measure (ℝ × E N) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict Ω)

/-- The `k`-th flux at given values. -/
private noncomputable def Flux (p : Params) (k : Fin 3) (a b h da db dh j : ℝ) : ℝ :=
  ![p.fluxC a b h da db dh j, p.fluxM a b h da db dh j, p.Dh * dh] k

/-- The `k`-th reaction term. -/
private def Reac (fc fm fh : ℝ × ℝ × ℝ → ℝ) (k : Fin 3) (v : ℝ × ℝ × ℝ) : ℝ := ![fc v, fm v, fh v] k

/-- The `i`-th component of the `k`-th flux along `u, Du`. -/
private noncomputable def FluxAt {N : ℕ} (p : Params) (J : ℝ → Fin N → E N → ℝ)
    (u : Fin 3 → ℝ → E N → ℝ) (Du : Fin 3 → ℝ → Fin N → E N → ℝ) (k : Fin 3) (t : ℝ) (i : Fin N)
    (x : E N) : ℝ :=
  Flux p k (u 0 t x) (u 1 t x) (u 2 t x) (Du 0 t i x) (Du 1 t i x) (Du 2 t i x) (J t i x)

/-- The `k`-th reaction term along `u`. -/
private def ReacAt {N : ℕ} (fc fm fh : ℝ × ℝ × ℝ → ℝ) (u : Fin 3 → ℝ → E N → ℝ) (k : Fin 3) (t : ℝ)
    (x : E N) : ℝ :=
  Reac fc fm fh k (u 0 t x, u 1 t x, u 2 t x)

/-- The right-hand side of the `k`-th equation at time `t`, tested with `(φ, Dφ)`. -/
private noncomputable def gpair {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (u : Fin 3 → ℝ → E N → ℝ) (Du : Fin 3 → ℝ → Fin N → E N → ℝ)
    (k : Fin 3) (t : ℝ) (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ) : ℝ :=
  -(∫ x in Ω, ∑ i, FluxAt p J u Du k t i x * Dφ i x) + ∫ x in Ω, ReacAt fc fm fh u k t x * φ x

/-- For locally integrable `b`, the locally absolutely continuous function with value `x0` at `0`
and derivative equal to `b` almost everywhere. -/
private noncomputable def prim (x0 : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := x0 + ∫ s in (0 : ℝ)..t, b s

/-- Approximate solutions of the system. -/
private structure ApproxSeq {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ) (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ)
    (lam : ℝ) (u : ℕ → Fin 3 → ℝ → E N → ℝ) (Du : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ) : Prop where
  state : ∀ n t x, (u n 0 t x, u n 1 t x, u n 2 t x) ∈ closedState
  meas : ∀ n k, AEStronglyMeasurable (fun q : ℝ × E N => u n k q.1 q.2) (Qinf Ω)
  dmeas : ∀ n k i, AEStronglyMeasurable (fun q : ℝ × E N => Du n k q.1 i q.2) (Qinf Ω)
  h1 : ∀ n k t, 0 < t → IsH1 Ω (u n k t) (Du n k t)
  bound : ∀ T > 0, ∃ C : ℝ, ∀ n k,
    (MemLp (fun q : ℝ × E N => u n k q.1 q.2) 2 (QT Ω T) ∧
      ∫ q, (u n k q.1 q.2) ^ 2 ∂(QT Ω T) ≤ C) ∧
    ∀ i, MemLp (fun q : ℝ × E N => Du n k q.1 i q.2) 2 (QT Ω T) ∧
      ∫ q, (Du n k q.1 i q.2) ^ 2 ∂(QT Ω T) ≤ C
  eqn : ∀ T > 0, ∀ i k, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∀ (x0 : ℝ) (b : ℝ → ℝ), MemLp b 2 (volume.restrict (Ioo 0 T)) → prim x0 b T = 0 →
      |∫ t in Ioo (0 : ℝ) T, Real.exp (-lam * t) *
          ((lam * prim x0 b t - b t) * (∫ x in Ω, (u n k t x - u0 k x) * e i x) -
            prim x0 b t * gpair p Ω fc fm fh J (u n) (Du n) k t (e i) (De i))| ≤
        r n * (|x0| + Real.sqrt (∫ t in Ioo (0 : ℝ) T, b t ^ 2))

/-- Weak convergence on every `(0, T) × Ω`, with the limit in `H¹(Ω)` at almost every time. -/
private structure WeakConv {N : ℕ} (Ω : Set (E N)) (un : ℕ → Fin 3 → ℝ → E N → ℝ)
    (Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ) (u : Fin 3 → ℝ → E N → ℝ)
    (Du : Fin 3 → ℝ → Fin N → E N → ℝ) : Prop where
  mem : ∀ T > 0, ∀ k, MemLp (fun q : ℝ × E N => u k q.1 q.2) 2 (QT Ω T) ∧
    ∀ i, MemLp (fun q : ℝ × E N => Du k q.1 i q.2) 2 (QT Ω T)
  h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k, IsH1 Ω (u k t) (Du k t)
  weak : ∀ T > 0, ∀ k, ∀ g : ℝ × E N → ℝ, MemLp g 2 (QT Ω T) →
    Tendsto (fun n => ∫ q, un n k q.1 q.2 * g q ∂(QT Ω T)) atTop
        (𝓝 (∫ q, u k q.1 q.2 * g q ∂(QT Ω T))) ∧
      ∀ i, Tendsto (fun n => ∫ q, Dun n k q.1 i q.2 * g q ∂(QT Ω T)) atTop
        (𝓝 (∫ q, Du k q.1 i q.2 * g q ∂(QT Ω T)))

/-- The limit solves the system tested against the family `e`. -/
private structure LimitSol {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ) (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ)
    (u : Fin 3 → ℝ → E N → ℝ) (Du : Fin 3 → ℝ → Fin N → E N → ℝ) : Prop where
  state : ∀ᵐ q ∂(Qinf Ω), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState
  mem : ∀ T > 0, ∀ k, MemLp (fun q : ℝ × E N => u k q.1 q.2) 2 (QT Ω T) ∧
    ∀ i, MemLp (fun q : ℝ × E N => Du k q.1 i q.2) 2 (QT Ω T)
  h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k, IsH1 Ω (u k t) (Du k t)
  weak : ∀ i k, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∀ T > 0, (∀ t ≥ T, ψ t = 0) →
    -(∫ t in Ioi (0 : ℝ), deriv ψ t * ∫ x in Ω, (u k t x - u0 k x) * e i x) =
      ∫ t in Ioi (0 : ℝ), ψ t * gpair p Ω fc fm fh J u Du k t (e i) (De i)

/-- The family `e` is dense in `H¹(Ω)`. -/
private def DenseFam {N : ℕ} (Ω : Set (E N)) (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) : Prop :=
  (∀ k, IsH1 Ω (e k) (De k)) ∧ ∀ φ Dφ, IsH1 Ω φ Dφ → ∀ ε > 0, ∃ k,
    h1sq Ω (fun x => φ x - e k x) (fun i x => Dφ i x - De k i x) < ε

/-- Entropy variables for the two volume fractions. -/
private structure Entropy (p : Params) where
  U1 : ℝ × ℝ → ℝ
  U2 : ℝ × ℝ → ℝ
  Hs : ℝ × ℝ → ℝ
  κ : ℝ
  C : ℝ
  B : ℝ
  δ : ℝ
  κ_nonneg : 0 ≤ κ
  δ_pos : 0 < δ
  U1_pos : ∀ w, 0 < U1 w
  U2_pos : ∀ w, 0 < U2 w
  sum_lt : ∀ w, U1 w + U2 w < 1
  U1_smooth : ContDiff ℝ 1 U1
  U2_smooth : ContDiff ℝ 1 U2
  U1_deriv : ∀ w, ‖fderiv ℝ U1 w‖ ≤ B
  U2_deriv : ∀ w, ‖fderiv ℝ U2 w‖ ≤ B
  Hs_smooth : ContDiff ℝ 1 Hs
  Hs_deriv : ∀ w d, fderiv ℝ Hs w d = U1 w * d.1 + U2 w * d.2
  fenchel : ∀ w a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ Hs w - a * w.1 - b * w.2 + C
  legendre : ∀ w, -C ≤ U1 w * w.1 + U2 w * w.2 - Hs w
  log1 : ∀ w, |w.1 - κ * (Real.log (U1 w) - Real.log (1 - U1 w - U2 w))| ≤ C
  log2 : ∀ w, |w.2 - (Real.log (U2 w) - κ * Real.log (1 - U1 w - U2 w))| ≤ C
  dissipation : ∀ w d : ℝ × ℝ, ∀ h dh : ℝ, 0 ≤ h →
    δ * (fderiv ℝ U1 w d ^ 2 + fderiv ℝ U2 w d ^ 2) - C * dh ^ 2 ≤
      p.fluxC (U1 w) (U2 w) h (fderiv ℝ U1 w d) (fderiv ℝ U2 w d) dh 0 * d.1 +
        p.fluxM (U1 w) (U2 w) h (fderiv ℝ U1 w d) (fderiv ℝ U2 w d) dh 0 * d.2

/-- First derivative of the entropy in `u_c`. -/
private noncomputable def Hx (p : Params) (x y : ℝ) : ℝ :=
  (1 + p.epsC) * (Real.log x - Real.log (1 - x - y) +
    p.epsM / (1 + p.epsM) * (Real.log (p.S1 x y) - Real.log (1 + p.θ * x)))

/-- First derivative of the entropy in `u_m`. -/
private noncomputable def Hy (p : Params) (x y : ℝ) : ℝ :=
  Real.log y - (1 + p.epsC) * Real.log (1 - x - y) + p.epsC * Real.log (p.S1 x y)

/-- Second derivative of the entropy in `u_c`. -/
private noncomputable def Hxx (p : Params) (x y : ℝ) : ℝ :=
  (1 + p.epsC) * (1 / x + 1 / (1 - x - y) - p.epsM / (1 + p.epsM) *
    ((1 + p.epsC) * p.epsM / p.S1 x y + p.θ / (1 + p.θ * x)))

/-- Mixed second derivative of the entropy. -/
private noncomputable def Hxy (p : Params) (x y : ℝ) : ℝ :=
  (1 + p.epsC) * (1 / (1 - x - y) - p.epsM * p.epsC / p.S1 x y)

/-- Second derivative of the entropy in `u_m`. -/
private noncomputable def Hyy (p : Params) (x y : ℝ) : ℝ :=
  1 / y + (1 + p.epsC) / (1 - x - y) - (1 + p.epsM) * p.epsC ^ 2 / p.S1 x y

/-- The entropy density. -/
private noncomputable def Hent (p : Params) (x y : ℝ) : ℝ :=
  y * Real.log y + (1 + p.epsC) * ((1 - x - y) * Real.log (1 - x - y)) -
    1 / (1 + p.epsM) * (p.S1 x y * Real.log (p.S1 x y)) + (1 + p.epsC) * (x * Real.log x) -
    (1 + p.epsC) * p.epsM / ((1 + p.epsM) * p.θ) * ((1 + p.θ * x) * Real.log (1 + p.θ * x))

/-- The entropy variable map for the proton concentration. -/
private noncomputable def sp (w : ℝ) : ℝ := Real.log (1 + Real.exp w)

/-- A primitive of `sp`. -/
private noncomputable def spI (w : ℝ) : ℝ := ∫ s in (0 : ℝ)..w, sp s

/-- The three state variables as functions of the entropy variables. -/
private noncomputable def Entropy.Uv {p : Params} (S : Entropy p) (k : Fin 3) (w : Fin 3 → ℝ) : ℝ :=
  ![S.U1 (w 0, w 1), S.U2 (w 0, w 1), sp (w 2)] k

/-- The derivative of `Uv` at `w` in direction `d`. -/
private noncomputable def Entropy.dUv {p : Params} (S : Entropy p) (k : Fin 3) (w d : Fin 3 → ℝ)
    : ℝ :=
  ![fderiv ℝ S.U1 (w 0, w 1) (d 0, d 1), fderiv ℝ S.U2 (w 0, w 1) (d 0, d 1),
    Real.exp (w 2) / (1 + Real.exp (w 2)) * d 2] k

/-- Coefficient paths in the first `n` elements of the family. -/
private noncomputable def cpath {n : ℕ} (c0 : Fin n → Fin 3 → ℝ) (b : ℝ → Fin n → Fin 3 → ℝ) (t : ℝ)
    (i : Fin n) (k : Fin 3) : ℝ := prim (c0 i k) (fun s => b s i k) t

/-- Linear combination of the first `n` functions of a family. -/
private noncomputable def comb {N n : ℕ} (e : ℕ → E N → ℝ) (c : Fin n → Fin 3 → ℝ) (k : Fin 3)
    (x : E N) : ℝ := ∑ i, c i k * e i x

/-- Weights of the three equations. -/
private def wt (Lam : ℝ) (k : Fin 3) : ℝ := ![1, 1, Lam] k

/-- State built from a coefficient path. -/
private noncomputable def Entropy.st {p : Params} (S : Entropy p) {N n : ℕ} (e : ℕ → E N → ℝ)
    (c : ℝ → Fin n → Fin 3 → ℝ) (k : Fin 3) (t : ℝ) (x : E N) : ℝ :=
  S.Uv k (fun l => comb e (c t) l x)

/-- Gradient of the state built from a coefficient path. -/
private noncomputable def Entropy.dst {p : Params} (S : Entropy p) {N n : ℕ} (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) (c : ℝ → Fin n → Fin 3 → ℝ) (k : Fin 3) (t : ℝ) (i : Fin N)
    (x : E N) : ℝ :=
  S.dUv k (fun l => comb e (c t) l x) (fun l => comb (fun m => De m i) (c t) l x)

/-- The approximate problem's form at time `t`: state from `c`, test path value `a`, derivative
`b`. -/
private noncomputable def aform {p : Params} (S : Entropy p) {N n : ℕ} (Ω : Set (E N))
    (fc fm fh : ℝ × ℝ × ℝ → ℝ) (J : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ)
    (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) (lam Lam : ℝ) (c : ℝ → Fin n → Fin 3 → ℝ)
    (a b : Fin n → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ k, wt Lam k * ((∫ x in Ω, (S.st e c k t x - u0 k x) * (lam * comb e a k x - comb e b k x)) -
    gpair p Ω fc fm fh J (S.st e c) (S.dst e De c) k t (comb e a k)
      (fun i => comb (fun m => De m i) a k))

/-! ### Dissipation of the entropy -/

section

private theorem a1_lagrange (ξ η A : ℝ) : (ξ ^ 2 + η ^ 2) / 3 ≤ A ^ 2 + (ξ + A) ^ 2 +
    (A - η) ^ 2 := by
  nlinarith [sq_nonneg (3 * A + (ξ - η)), sq_nonneg (ξ + η)]

private theorem a1_hess_id {x y z s a b θ ξ η : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs0 : 0 < s)
    (hb : 0 < 1 + b) (hθ : 0 < 1 + θ * x) (hz1 : z = 1 - x - y)
    (hs : s = (1 + a) * x + (1 + b) * y + (1 + a) * (1 + b) * z) :
    (1 + a) * (1 / x + 1 / z - b / (1 + b) * ((1 + a) * b / s + θ / (1 + θ * x))) * ξ ^ 2 +
        2 * ((1 + a) * (1 / z - b * a / s)) * ξ * η +
        (1 / y + (1 + a) / z - (1 + b) * a ^ 2 / s) * η ^ 2 =
      (1 + a) / s * ((x * η - y * ξ) ^ 2 / (x * y) +
        (1 + a) * (ξ + (x * η - y * ξ)) ^ 2 / (x * z) +
        (1 + b) * ((x * η - y * ξ) - η) ^ 2 / (y * z)) +
      (1 + a) * b / ((1 + b) * (x * (1 + θ * x))) * ξ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + θ * x := ⟨_, rfl⟩
  rw [← ht] at hθ ⊢
  field_simp
  rw [hs, hz1, ht]
  ring

private theorem a1_wcc {x y z s a b θ : ℝ} (hx : 0 < x) (hz : 0 < z) (hs0 : 0 < s)
    (hb : 0 < 1 + b) (hθ : 0 < 1 + θ * x) (hz1 : z = 1 - x - y)
    (hs : s = (1 + a) * x + (1 + b) * y + (1 + a) * (1 + b) * z) :
    (1 + a) * (1 / x + 1 / z - b / (1 + b) * ((1 + a) * b / s + θ / (1 + θ * x))) *
        ((1 + a * (1 - y) + b * (1 - x)) * (1 - x) - z * a) -
      (1 + a) * (1 / z - b * a / s) * (y * (1 + a * (1 - y) + b * (1 - x))) =
      (1 + a) / x * (1 + b * ((1 + a * (1 - y) + b * (1 - x)) * (1 - x) - z * a) /
        ((1 + b) * (1 + θ * x))) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + θ * x := ⟨_, rfl⟩
  rw [← ht] at hθ ⊢
  field_simp
  rw [hs, hz1, ht]
  ring

private theorem a1_wcm {x y z s a b : ℝ} (hy : 0 < y) (hz : 0 < z) (hs0 : 0 < s)
    (hz1 : z = 1 - x - y)
    (hs : s = (1 + a) * x + (1 + b) * y + (1 + a) * (1 + b) * z) :
    (1 + a) * (1 / z - b * a / s) * ((1 + a * (1 - y) + b * (1 - x)) * (1 - x) - z * a) -
      (1 / y + (1 + a) / z - (1 + b) * a ^ 2 / s) * (y * (1 + a * (1 - y) + b * (1 - x))) = 0 := by
  field_simp
  rw [hs, hz1]
  ring

private theorem a1_wmc {x y z s a b θ : ℝ} (hx : 0 < x) (hz : 0 < z) (hs0 : 0 < s)
    (hb : 0 < 1 + b) (hθ : 0 < 1 + θ * x) (hz1 : z = 1 - x - y)
    (hs : s = (1 + a) * x + (1 + b) * y + (1 + a) * (1 + b) * z) :
    (1 + a) * (1 / z - b * a / s) * ((1 + a * (1 - y) + b * (1 - x)) * (1 - y) - z * b) -
      (1 + a) * (1 / x + 1 / z - b / (1 + b) * ((1 + a) * b / s + θ / (1 + θ * x))) *
        (x * (1 + a * (1 - y) + b * (1 - x))) =
      -((1 + a) * b * (1 + a * (1 - y) + b * (1 - x)) / ((1 + b) * (1 + θ * x))) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + θ * x := ⟨_, rfl⟩
  rw [← ht] at hθ ⊢
  field_simp
  rw [hs, hz1, ht]
  ring

private theorem a1_wmm {x y z s a b : ℝ} (hy : 0 < y) (hz : 0 < z) (hs0 : 0 < s)
    (hz1 : z = 1 - x - y)
    (hs : s = (1 + a) * x + (1 + b) * y + (1 + a) * (1 + b) * z) :
    (1 / y + (1 + a) / z - (1 + b) * a ^ 2 / s) *
        ((1 + a * (1 - y) + b * (1 - x)) * (1 - y) - z * b) -
      (1 + a) * (1 / z - b * a / s) * (x * (1 + a * (1 - y) + b * (1 - x))) = (1 + a) / y := by
  field_simp
  rw [hs, hz1]
  ring

private theorem a1_quad {A B D d M ξ η : ℝ} (hd : 0 < d) (hdisc : d ≤ 4 * A * D - B ^ 2)
    (hD : 0 < D)
    (hM : A + D ≤ M) :
    d / (4 * M) * (ξ ^ 2 + η ^ 2) ≤ A * ξ ^ 2 + B * ξ * η + D * η ^ 2 := by
  have hA : 0 < A := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hD.le, sq_nonneg B]
  have hMp : 0 < M := by linarith
  have hS : 0 < A + D := by linarith
  have key : d / 4 * (ξ ^ 2 + η ^ 2) ≤ (A + D) * (A * ξ ^ 2 + B * ξ * η + D * η ^ 2) := by
    have h1 : 0 ≤ ξ ^ 2 + η ^ 2 := by positivity
    nlinarith [sq_nonneg (A * ξ + B * η / 2), sq_nonneg (B * ξ / 2 + D * η),
      mul_le_mul_of_nonneg_right hdisc h1]
  have hq : 0 ≤ A * ξ ^ 2 + B * ξ * η + D * η ^ 2 := by
    have h2 : 0 ≤ (A + D) * (A * ξ ^ 2 + B * ξ * η + D * η ^ 2) := le_trans (by positivity) key
    exact nonneg_of_mul_nonneg_right h2 hS
  have h3 : d / 4 * (ξ ^ 2 + η ^ 2) ≤ M * (A * ξ ^ 2 + B * ξ * η + D * η ^ 2) :=
    key.trans (mul_le_mul_of_nonneg_right hM hq)
  have h4 : d / (4 * M) * (ξ ^ 2 + η ^ 2) = d / 4 * (ξ ^ 2 + η ^ 2) / M := by field_simp
  rw [h4, div_le_iff₀ hMp]
  linarith

private theorem a1_disc {x y a b θ : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (hθ : 0 < θ) {S D : ℝ} (hS : S = 1 + a * (1 - y) + b * (1 - x))
    (hD : D = S * (1 - x) - (1 - x - y) * a) :
    (1 + b) * y ^ 2 * (θ + 2 * b * S / (1 + b)) ^ 2 ≤
      (θ + 2 * b) ^ 2 * (1 + θ * x + b * D / (1 + b)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hμ : 0 < 1 + b := by linarith
  have hz : 0 < 1 - x - y := by linarith
  have hSy : (1 + b) * y ≤ S := by
    rw [hS]; nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - y), mul_nonneg hb hz.le]
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hSy
  have hSa : 0 ≤ S - a := by
    rw [hS]; nlinarith [mul_nonneg (sub_nonneg.2 hab) hy.le, mul_nonneg hb hz.le]
  have hDP : y * S ≤ D := by
    rw [hD]; nlinarith [mul_nonneg hz.le hSa]
  have hP0 : 0 < y * S := by positivity
  have hPμ : y * S ≤ 1 + b := by
    rw [hS]
    have h1 : a * (y * (1 - y)) ≤ b * (y * (1 - y)) :=
      mul_le_mul_of_nonneg_right hab (by nlinarith)
    have h2 : b * (y * (1 - x)) ≤ b * y := by
      have : y * (1 - x) ≤ y := by nlinarith
      exact mul_le_mul_of_nonneg_left this hb
    nlinarith [mul_nonneg hb (sq_nonneg (1 - y))]
  set G := 1 + θ * x + b * D / (1 + b) with hG
  have hbD : b * (y * S) / (1 + b) ≤ b * D / (1 + b) := by gcongr
  have hθx : 0 < θ * x := by positivity
  have h1 : (1 + b) * y ^ 2 ≤ G := by
    have h2 : b * y ^ 2 ≤ b * (y * S) / (1 + b) := by
      rw [le_div_iff₀ hμ]
      nlinarith [mul_le_mul_of_nonneg_left hSy (mul_nonneg hb hy.le)]
    nlinarith [mul_pos hy hy]
  have h2 : (1 + b) * (y * S / (1 + b)) ^ 2 ≤ G := by
    have h3 : (1 + b) * (y * S / (1 + b)) ^ 2 = (y * S) ^ 2 / (1 + b) := by field_simp
    have h4 : (y * S) ^ 2 / (1 + b) ≤ 1 + b * (y * S) / (1 + b) := by
      rw [div_le_iff₀ hμ, add_mul, div_mul_cancel₀ _ hμ.ne']
      nlinarith [mul_nonneg (sub_nonneg.2 hPμ) (by linarith : (0 : ℝ) ≤ y * S + 1)]
    rw [h3]
    linarith
  have h5 : (1 + b) * y ^ 2 * (θ + 2 * b * S / (1 + b)) ^ 2 =
      (1 + b) * (θ * y + 2 * b * (y * S / (1 + b))) ^ 2 := by
    field_simp
  rw [h5]
  set q := y * S / (1 + b)
  have h6 : (θ * y + 2 * b * q) ^ 2 ≤ (θ + 2 * b) * (θ * y ^ 2 + 2 * b * q ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hθ.le hb) (sq_nonneg (y - q))]
  calc (1 + b) * (θ * y + 2 * b * q) ^ 2
      ≤ (1 + b) * ((θ + 2 * b) * (θ * y ^ 2 + 2 * b * q ^ 2)) := by gcongr
    _ = (θ + 2 * b) * (θ * ((1 + b) * y ^ 2) + 2 * b * ((1 + b) * q ^ 2)) := by ring
    _ ≤ (θ + 2 * b) * (θ * G + 2 * b * G) := by gcongr
    _ = _ := by ring

private theorem a1_flux_alg {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (Pc Pm D D' S x y hxx hxy hyy ξ η : ℝ) :
    (K * D / (K ^ 2 * s) * Pc + -(K * S * x) / (K ^ 2 * s) * Pm - 0 * x) * (hxx * ξ + hxy * η) +
        (-(K * S * y) / (K ^ 2 * s) * Pc + K * D' / (K ^ 2 * s) * Pm - 0 * y) *
          (hxy * ξ + hyy * η) =
      1 / (K * s) * (Pc * ((hxx * D - hxy * (y * S)) * ξ + (hxy * D - hyy * (y * S)) * η) +
        Pm * ((hxy * D' - hxx * (x * S)) * ξ + (hyy * D' - hxy * (x * S)) * η)) := by
  field_simp
  ring

private theorem a1_form_alg {K s x y κ μ t : ℝ} (hK : 0 < K) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hμ : 0 < μ) (ht : 0 < t) (αc αm θ g g' b S D ξ η dh : ℝ) :
    1 / (K * s) * (((2 * αc * x + g) * ξ + x * g' * dh) *
        (κ / x * (1 + b * D / (μ * t)) * ξ + 0 * η) +
        (θ * αm * y ^ 2 * ξ + 2 * αm * t * y * η) * (-(κ * b * S / (μ * t)) * ξ + κ / y * η)) =
      κ / (K * s) * (((2 * αc + g / x) * (1 + b * D / (μ * t)) -
            θ * αm * y ^ 2 * S * b / (μ * t)) * ξ ^ 2 +
          y * αm * (θ - 2 * b * S / μ) * ξ * η + 2 * αm * t * η ^ 2 +
          g' * (1 + b * D / (μ * t)) * ξ * dh) := by
  field_simp
  ring

private theorem a1_core_id1 {αc αm θ μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) (b y S D : ℝ) :
    4 * (2 * αc * (1 + b * D / (μ * t)) - θ * αm * y ^ 2 * S * b / (μ * t)) * (2 * αm * t) -
        (y * αm * (θ - 2 * b * S / μ)) ^ 2 =
      16 * αc * αm * (t + b * D / μ) -
        αm ^ 2 / μ * (μ * y ^ 2 * (θ + 2 * b * S / μ) ^ 2) := by
  field_simp
  ring

private theorem a1_core {αc αm θ a b x y S D : ℝ} (hαc : 0 < αc) (hαm : 0 < αm) (hθ : 0 < θ)
    (ha : 0 ≤ a)
    (hab : a ≤ b) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1)
    (hS : S = 1 + a * (1 - y) + b * (1 - x)) (hD : D = S * (1 - x) - (1 - x - y) * a)
    (hq : 0 < 16 * αc * (1 + b) - αm * (θ + 2 * b) ^ 2) (ξ η : ℝ) :
    1 ≤ 1 + b * D / ((1 + b) * (1 + θ * x)) ∧
      1 + b * D / ((1 + b) * (1 + θ * x)) ≤ 1 + b * (1 + a + b) ∧
      αm * (16 * αc * (1 + b) - αm * (θ + 2 * b) ^ 2) / (1 + b) /
          (4 * (2 * αc * (1 + b * (1 + a + b)) + 2 * αm * (1 + θ))) * (ξ ^ 2 + η ^ 2) ≤
        (2 * αc * (1 + b * D / ((1 + b) * (1 + θ * x))) -
            θ * αm * y ^ 2 * S * b / ((1 + b) * (1 + θ * x))) * ξ ^ 2 +
          y * αm * (θ - 2 * b * S / (1 + b)) * ξ * η + 2 * αm * (1 + θ * x) * η ^ 2 := by
  have hb : 0 ≤ b := ha.trans hab
  have hμ : 0 < 1 + b := by linarith
  have hz : 0 < 1 - x - y := by linarith
  have hθx : 0 < θ * x := by positivity
  have hθx1 : θ * x ≤ θ := by nlinarith
  have hdisc := a1_disc hx hy hxy ha hab hθ hS hD
  have hSa : 0 ≤ S - a := by
    rw [hS]; nlinarith [mul_nonneg (sub_nonneg.2 hab) hy.le, mul_nonneg hb hz.le]
  have hSp : 0 < S := by
    rw [hS]
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - y),
      mul_nonneg hb (by linarith : (0 : ℝ) ≤ 1 - x)]
  have hSu : S ≤ 1 + a + b := by
    rw [hS]; nlinarith [mul_nonneg ha hy.le, mul_nonneg hb hx.le]
  have hD0 : 0 ≤ D := by
    rw [hD]; nlinarith [mul_nonneg hz.le hSa, mul_pos hy hSp]
  have hDu : D ≤ 1 + a + b := by
    rw [hD]; nlinarith [mul_pos hx hSp, mul_nonneg hz.le ha]
  clear hS hD
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + θ * x := ⟨_, rfl⟩
  rw [← ht] at hdisc ⊢
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have htu : t ≤ 1 + θ := by linarith
  have hr0 : 0 ≤ b * D / ((1 + b) * t) := by positivity
  have hru : b * D / ((1 + b) * t) ≤ b * (1 + a + b) := by
    refine (div_le_self (by positivity) ?_).trans (by gcongr)
    nlinarith [mul_nonneg hb ht0.le]
  refine ⟨by linarith, by linarith, ?_⟩
  refine a1_quad (by positivity) ?_ (by positivity) ?_
  · rw [a1_core_id1 hμ ht0]
    have e3 : 0 ≤ b * D / (1 + b) := by positivity
    have e2 : αm ^ 2 / (1 + b) * ((1 + b) * y ^ 2 * (θ + 2 * b * S / (1 + b)) ^ 2) ≤
        αm ^ 2 / (1 + b) * ((θ + 2 * b) ^ 2 * (t + b * D / (1 + b))) := by gcongr
    have e4 : 16 * αc * αm * (t + b * D / (1 + b)) -
        αm ^ 2 / (1 + b) * ((θ + 2 * b) ^ 2 * (t + b * D / (1 + b))) =
        αm * (16 * αc * (1 + b) - αm * (θ + 2 * b) ^ 2) / (1 + b) * (t + b * D / (1 + b)) := by
      generalize b * D / (1 + b) = r
      field_simp
    have e5 : αm * (16 * αc * (1 + b) - αm * (θ + 2 * b) ^ 2) / (1 + b) * 1 ≤
        αm * (16 * αc * (1 + b) - αm * (θ + 2 * b) ^ 2) / (1 + b) * (t + b * D / (1 + b)) := by
      gcongr
      linarith
    linarith
  · have h1 : 0 ≤ θ * αm * y ^ 2 * S * b / ((1 + b) * t) := by positivity
    have h2 : 2 * αc * (1 + b * D / ((1 + b) * t)) ≤ 2 * αc * (1 + b * (1 + a + b)) := by gcongr
    have h3 : 2 * αm * t ≤ 2 * αm * (1 + θ) := by gcongr
    linarith

private theorem a1_final {f f0 f1 δ0 R R0 c g A0 B C P ξ η dh : ℝ} (hδ : 0 < δ0) (hf0 : f0 ≤ f)
    (hf0p : 0 < f0) (hf1 : f ≤ f1) (hR1 : 1 ≤ R) (hRu : R ≤ R0) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hgc : g ≤ c) (hP : 0 ≤ P)
    (hq : δ0 * (ξ ^ 2 + η ^ 2) ≤ A0 * ξ ^ 2 + B * ξ * η + C * η ^ 2) :
    f0 * δ0 / 2 * (ξ ^ 2 + η ^ 2) - (c * R0) ^ 2 / (2 * δ0) * f1 * dh ^ 2 ≤
      f * ((A0 + P * R) * ξ ^ 2 + B * ξ * η + C * η ^ 2 + g * R * ξ * dh) := by
  have hR0 : 0 ≤ R := by linarith
  have h1 : g * R ≤ c * R0 := mul_le_mul hgc hRu hR0 hc
  have h0 : 0 ≤ g * R := mul_nonneg hg hR0
  have hgx : 0 ≤ P * R * ξ ^ 2 := by positivity
  generalize g * R = m at h1 h0 ⊢
  have hcross : -(δ0 / 2 * ξ ^ 2) - (c * R0) ^ 2 / (2 * δ0) * dh ^ 2 ≤ m * ξ * dh := by
    have h2 : m ^ 2 ≤ (c * R0) ^ 2 := by gcongr
    have h3 : 0 ≤ (δ0 * ξ + m * dh) ^ 2 / (2 * δ0) := by positivity
    have h4 : (δ0 * ξ + m * dh) ^ 2 / (2 * δ0) =
        δ0 / 2 * ξ ^ 2 + m * ξ * dh + m ^ 2 / (2 * δ0) * dh ^ 2 := by
      field_simp
      ring
    have h5 : m ^ 2 / (2 * δ0) * dh ^ 2 ≤ (c * R0) ^ 2 / (2 * δ0) * dh ^ 2 := by gcongr
    linarith
  have hin : δ0 / 2 * (ξ ^ 2 + η ^ 2) - (c * R0) ^ 2 / (2 * δ0) * dh ^ 2 ≤
      (A0 + P * R) * ξ ^ 2 + B * ξ * η + C * η ^ 2 + m * ξ * dh := by
    have e : (A0 + P * R) * ξ ^ 2 = A0 * ξ ^ 2 + P * R * ξ ^ 2 := by ring
    have : 0 ≤ δ0 / 2 * η ^ 2 := by positivity
    rw [e]
    linarith
  have hfp : 0 < f := lt_of_lt_of_le hf0p hf0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hin hfp.le)
  have t1 : f0 * (δ0 / 2 * (ξ ^ 2 + η ^ 2)) ≤ f * (δ0 / 2 * (ξ ^ 2 + η ^ 2)) := by gcongr
  have t2 : f * ((c * R0) ^ 2 / (2 * δ0) * dh ^ 2) ≤ f1 * ((c * R0) ^ 2 / (2 * δ0) * dh ^ 2) := by
    gcongr
  rw [mul_sub]
  linarith

private theorem hess_lower (p : Params) (hK : p.Ordered) : ∃ c > 0, ∀ x y : ℝ, 0 < x → 0 < y →
    x + y < 1 →
    ∀ ξ η : ℝ, c * (ξ ^ 2 + η ^ 2) ≤
      Hxx p x y * ξ ^ 2 + 2 * Hxy p x y * ξ * η + Hyy p x y * η ^ 2 := by
  obtain ⟨ha, hab⟩ := p.eps_bounds hK
  have hb : 0 ≤ p.epsM := ha.trans hab
  have hμ : 0 < 1 + p.epsM := by linarith
  have hκ : 0 < 1 + p.epsC := by linarith
  refine ⟨1 / (3 * (1 + p.epsM)), by positivity, fun x y hx hy hxy ξ η => ?_⟩
  have hz : 0 < 1 - x - y := by linarith
  have hs0 := p.S1_pos hx.le hy.le hxy.le
  have hsu := (p.S1_bounds hK hx.le hy.le hxy.le).2
  have hθ : 0 < 1 + p.θ * x := by have := p.θ_pos; positivity
  unfold Hxx Hxy Hyy
  rw [a1_hess_id hx hy hz hs0 hμ hθ rfl (p.S1_eq x y)]
  set s := p.S1 x y
  set A := x * η - y * ξ
  have h0 : 0 ≤ (1 + p.epsC) * p.epsM / ((1 + p.epsM) * (x * (1 + p.θ * x))) * ξ ^ 2 := by
    positivity
  have e1 : A ^ 2 ≤ A ^ 2 / (x * y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) (by nlinarith : (0 : ℝ) ≤ 1 - x * y)]
  have e2 : (ξ + A) ^ 2 ≤ (1 + p.epsC) * (ξ + A) ^ 2 / (x * (1 - x - y)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha (sq_nonneg (ξ + A)),
      mul_nonneg (sq_nonneg (ξ + A)) (by nlinarith : (0 : ℝ) ≤ 1 - x * (1 - x - y))]
  have e3 : (A - η) ^ 2 ≤ (1 + p.epsM) * (A - η) ^ 2 / (y * (1 - x - y)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hb (sq_nonneg (A - η)),
      mul_nonneg (sq_nonneg (A - η)) (by nlinarith : (0 : ℝ) ≤ 1 - y * (1 - x - y))]
  have e4 := a1_lagrange ξ η A
  have e5 : 1 / (1 + p.epsM) ≤ (1 + p.epsC) / s := by
    rw [div_le_div_iff₀ hμ hs0]
    linarith
  have e6 : 0 ≤ (ξ ^ 2 + η ^ 2) / 3 := by positivity
  calc 1 / (3 * (1 + p.epsM)) * (ξ ^ 2 + η ^ 2) = 1 / (1 + p.epsM) * ((ξ ^ 2 + η ^ 2) / 3) := by
        field_simp
    _ ≤ (1 + p.epsC) / s * ((ξ ^ 2 + η ^ 2) / 3) := by gcongr
    _ ≤ (1 + p.epsC) / s * (A ^ 2 / (x * y) + (1 + p.epsC) * (ξ + A) ^ 2 / (x * (1 - x - y)) +
          (1 + p.epsM) * (A - η) ^ 2 / (y * (1 - x - y))) := by
        gcongr
        linarith
    _ ≤ _ := by linarith

/-- The dissipation in the entropy variables as an explicit quadratic form. -/
private theorem a1_form (p : Params) (hK : p.Ordered) {x y h : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) (ξ η dh : ℝ) :
    p.fluxC x y h ξ η dh 0 * (Hxx p x y * ξ + Hxy p x y * η) +
        p.fluxM x y h ξ η dh 0 * (Hxy p x y * ξ + Hyy p x y * η) =
      (1 + p.epsC) / (p.Kcm * p.S1 x y) *
        (((2 * p.αc + p.g h / x) * (1 + p.epsM * (p.S2 x y * (1 - x) - (1 - x - y) * p.epsC) /
              ((1 + p.epsM) * (1 + p.θ * x))) -
            p.θ * p.αm * y ^ 2 * p.S2 x y * p.epsM / ((1 + p.epsM) * (1 + p.θ * x))) * ξ ^ 2 +
          y * p.αm * (p.θ - 2 * p.epsM * p.S2 x y / (1 + p.epsM)) * ξ * η +
          2 * p.αm * (1 + p.θ * x) * η ^ 2 +
          p.gDeriv h * (1 + p.epsM * (p.S2 x y * (1 - x) - (1 - x - y) * p.epsC) /
              ((1 + p.epsM) * (1 + p.θ * x))) * ξ * dh) := by
  obtain ⟨ha, hab⟩ := p.eps_bounds hK
  have hb : 0 ≤ p.epsM := ha.trans hab
  have hμ : 0 < 1 + p.epsM := by linarith
  have hz : 0 < 1 - x - y := by linarith
  have hs0 := p.S1_pos hx.le hy.le hxy.le
  have hθ : 0 < 1 + p.θ * x := by have := p.θ_pos; positivity
  have hK0 := p.Kcm_pos
  have i1 := a1_wcc (a := p.epsC) (b := p.epsM) (θ := p.θ) hx hz hs0 hμ hθ rfl (p.S1_eq x y)
  have i2 := a1_wcm (x := x) (a := p.epsC) (b := p.epsM) hy hz hs0 rfl (p.S1_eq x y)
  have i3 := a1_wmc (a := p.epsC) (b := p.epsM) (θ := p.θ) hx hz hs0 hμ hθ rfl (p.S1_eq x y)
  have i4 := a1_wmm (x := x) (a := p.epsC) (b := p.epsM) hy hz hs0 rfl (p.S1_eq x y)
  have e2 : 1 + p.epsC * (1 - y) + p.epsM * (1 - x) = p.S2 x y := rfl
  rw [e2] at i1 i2 i3 i4
  obtain ⟨d1, d2, d3, d4⟩ := p.D_factorization x y
  have j1 : Hxx p x y * (p.S2 x y * (1 - x) - (1 - x - y) * p.epsC) -
    Hxy p x y * (y * p.S2 x y) = _ := i1
  have j2 : Hxy p x y * (p.S2 x y * (1 - x) - (1 - x - y) * p.epsC) -
    Hyy p x y * (y * p.S2 x y) = _ := i2
  have j3 : Hxy p x y * (p.S2 x y * (1 - y) - (1 - x - y) * p.epsM) -
    Hxx p x y * (x * p.S2 x y) = _ := i3
  have j4 : Hyy p x y * (p.S2 x y * (1 - y) - (1 - x - y) * p.epsM) -
    Hxy p x y * (x * p.S2 x y) = _ := i4
  clear i1 i2 i3 i4
  unfold Params.fluxC Params.fluxM Params.aCC Params.aCM Params.aMC Params.aMM
  rw [d1, d2, d3, d4, a1_flux_alg hK0 hs0, j1, j2, j3, j4]
  unfold Params.gradPressureC Params.gradPressureM
  exact a1_form_alg hK0 hs0 hx hy hμ hθ _ _ _ _ _ _ _ _ _ _ _

private theorem dissipation_form (p : Params) (hK : p.Ordered) (hpos : p.PositivityConditions) :
    ∃ δ > 0, ∃ C : ℝ, ∀ x y h : ℝ, 0 < x → 0 < y → x + y < 1 → 0 ≤ h → ∀ ξ η dh : ℝ,
      δ * (ξ ^ 2 + η ^ 2) - C * dh ^ 2 ≤
        p.fluxC x y h ξ η dh 0 * (Hxx p x y * ξ + Hxy p x y * η) +
          p.fluxM x y h ξ η dh 0 * (Hxy p x y * ξ + Hyy p x y * η) := by
  obtain ⟨ha, hab⟩ := p.eps_bounds hK
  have hb : 0 ≤ p.epsM := ha.trans hab
  have hμ : 0 < 1 + p.epsM := by linarith
  have hκ : 0 < 1 + p.epsC := by linarith
  have hK0 := p.Kcm_pos
  have hθ0 := p.θ_pos
  have hαc := p.αc_pos
  have hαm := p.αm_pos
  have hχ := p.χ_pos
  have hq0 : 0 < 16 * p.αc * (1 + p.epsM) - p.αm * (p.θ + 2 * p.epsM) ^ 2 := by
    have h1 := hpos.1 1 ⟨zero_le_one, le_rfl⟩
    have h2 : p.posPoly1 1 =
        p.αm * (16 * p.αc * (1 + p.epsM) - p.αm * (p.θ + 2 * p.epsM) ^ 2) := by
      unfold Params.posPoly1
      ring
    rw [h2] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 hαm
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = 1 + p.epsM * (1 + p.epsC + p.epsM) := ⟨_, rfl⟩
  have hR0p : 0 < R0 := by rw [hR0]; positivity
  obtain ⟨δ0, hδ0⟩ : ∃ δ0, δ0 = p.αm * (16 * p.αc * (1 + p.epsM) - p.αm * (p.θ + 2 * p.epsM) ^ 2) /
      (1 + p.epsM) / (4 * (2 * p.αc * R0 + 2 * p.αm * (1 + p.θ))) := ⟨_, rfl⟩
  have hδ0p : 0 < δ0 := by rw [hδ0]; positivity
  refine ⟨1 / (p.Kcm * (1 + p.epsM)) * δ0 / 2, by positivity,
    (p.χ * R0) ^ 2 / (2 * δ0) * (1 / p.Kcm), fun x y h hx hy hxy hh ξ η dh => ?_⟩
  rw [a1_form p hK hx hy hxy]
  have hs0 := p.S1_pos hx.le hy.le hxy.le
  obtain ⟨hsl, hsu⟩ := p.S1_bounds hK hx.le hy.le hxy.le
  obtain ⟨hR1, hRu, hquad⟩ := a1_core hαc hαm hθ0 ha hab hx hy hxy
    (S := p.S2 x y) (D := p.S2 x y * (1 - x) - (1 - x - y) * p.epsC) rfl rfl hq0 ξ η
  rw [← hR0] at hRu hquad
  rw [← hδ0] at hquad
  have hg : 0 ≤ p.g h := by
    have := p.hmax_pos
    unfold Params.g
    positivity
  have hm := p.hmax_pos
  have h1 : 1 ≤ 1 + h / p.hmax := by
    have : 0 ≤ h / p.hmax := by positivity
    linarith
  have hg1 : 0 ≤ p.gDeriv h := by
    unfold Params.gDeriv
    positivity
  have hg2 : p.gDeriv h ≤ p.χ := by
    unfold Params.gDeriv
    exact div_le_self hχ.le (one_le_pow₀ h1)
  have hf1 : 1 / (p.Kcm * (1 + p.epsM)) ≤ (1 + p.epsC) / (p.Kcm * p.S1 x y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsu hK0.le]
  have hf2 : (1 + p.epsC) / (p.Kcm * p.S1 x y) ≤ 1 / p.Kcm := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsl hK0.le]
  have hgx : 0 ≤ p.g h / x := by positivity
  refine (a1_final (dh := dh) hδ0p hf1 (by positivity) hf2 hR1 hRu hχ.le hg1 hg2 hgx hquad).trans
    (le_of_eq ?_)
  ring

end

/-! ### Entropy variables: inverting the gradient of the entropy -/

section

private theorem a2_S1_lin (p : Params) (x y : ℝ) : p.S1 x y = (1 + p.epsC) * x + (1 + p.epsM) * y +
      (1 + p.epsC) * (1 + p.epsM) * (1 - x - y) := p.S1_eq x y

private theorem a2_S1_deriv (p : Params) (q : ℝ × ℝ) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => p.S1 q.1 q.2)
      ((-((1 + p.epsC) * p.epsM)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((1 + p.epsM) * p.epsC)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_snd
  have h := (((h1.const_mul (-((1 + p.epsC) * p.epsM))).add
    (h2.const_mul (-((1 + p.epsM) * p.epsC)))).add_const ((1 + p.epsC) * (1 + p.epsM)))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [a2_S1_lin, Pi.add_apply]
  ring

private theorem a2_facts (p : Params) (hK : p.Ordered) : 0 ≤ p.epsC ∧ 0 ≤ p.epsM ∧ 0 < p.θ :=
  ⟨(p.eps_bounds hK).1, (p.eps_bounds hK).1.trans (p.eps_bounds hK).2, p.θ_pos⟩

private theorem a2_Hx_deriv (p : Params) (hK : p.Ordered) {q : ℝ × ℝ} (hx : 0 < q.1) (hy : 0 < q.2)
    (hz : q.1 + q.2 < 1) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => Hx p q.1 q.2)
      ((Hxx p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Hxy p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  obtain ⟨hc, hm, ht⟩ := a2_facts p hK
  have hS := p.S1_pos hx.le hy.le hz.le
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_snd
  have hz' : (1 - q.1 - q.2) ≠ 0 := by linarith
  have hT : (1 + p.θ * q.1) ≠ 0 := by positivity
  have hM : (1 + p.epsM) ≠ 0 := by positivity
  have a1 := h1.log hx.ne'
  have a3 := ((h1.const_sub 1).sub h2).log hz'
  have a4 := (a2_S1_deriv p q).log hS.ne'
  have a5 := ((h1.const_mul p.θ).const_add 1).log hT
  have h := ((a1.sub a3).add ((a4.sub a5).const_mul (p.epsM / (1 + p.epsM)))).const_mul (1 + p.epsC)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext (f := (_ : ℝ × ℝ →L[ℝ] ℝ)) fun d => ?_
  have hS' := hS.ne'
  have hx' := hx.ne'
  simp [Hxx, Hxy]
  field_simp
  ring

private theorem a2_Hy_deriv (p : Params) {q : ℝ × ℝ} (hx : 0 < q.1) (hy : 0 < q.2)
    (hz : q.1 + q.2 < 1) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => Hy p q.1 q.2)
      ((Hxy p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Hyy p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hS := p.S1_pos hx.le hy.le hz.le
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_snd
  have hz' : (1 - q.1 - q.2) ≠ 0 := by linarith
  have a2 := h2.log hy.ne'
  have a3 := ((h1.const_sub 1).sub h2).log hz'
  have a4 := (a2_S1_deriv p q).log hS.ne'
  have h := (a2.sub (a3.const_mul (1 + p.epsC))).add (a4.const_mul p.epsC)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext (f := (_ : ℝ × ℝ →L[ℝ] ℝ)) fun d => ?_
  have hS' := hS.ne'
  have hy' := hy.ne'
  simp [Hyy, Hxy]
  field_simp
  ring

private theorem a2_Hent_deriv (p : Params) (hK : p.Ordered) {q : ℝ × ℝ} (hx : 0 < q.1)
    (hy : 0 < q.2)
    (hz : q.1 + q.2 < 1) :
    HasFDerivAt (fun q : ℝ × ℝ => Hent p q.1 q.2)
      ((Hx p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Hy p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  obtain ⟨hc, hm, ht⟩ := a2_facts p hK
  have hS := p.S1_pos hx.le hy.le hz.le
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasStrictFDerivAt_snd
  have hz' : (1 - q.1 - q.2) ≠ 0 := by linarith
  have hT : (1 + p.θ * q.1) ≠ 0 := by positivity
  have hM : (1 + p.epsM) ≠ 0 := by positivity
  have b1 := h1.mul (h1.log hx.ne')
  have b2 := h2.mul (h2.log hy.ne')
  have b3' := (h1.const_sub 1).sub h2
  have b3 := b3'.mul (b3'.log hz')
  have b4 := (a2_S1_deriv p q).mul ((a2_S1_deriv p q).log hS.ne')
  have b5' := (h1.const_mul p.θ).const_add 1
  have b5 := b5'.mul (b5'.log hT)
  have h := (((b2.add (b3.const_mul (1 + p.epsC))).sub (b4.const_mul (1 / (1 + p.epsM)))).add
    (b1.const_mul (1 + p.epsC))).sub
      (b5.const_mul ((1 + p.epsC) * p.epsM / ((1 + p.epsM) * p.θ)))
  have h' := h.hasFDerivAt
  refine h'.congr_fderiv ?_
  refine ContinuousLinearMap.ext (f := (_ : ℝ × ℝ →L[ℝ] ℝ)) fun d => ?_
  have hS' := hS.ne'
  have hy' := hy.ne'
  have hx' := hx.ne'
  have ht' := ht.ne'
  simp [Hx, Hy]
  field_simp
  ring

private theorem a2_mono (p : Params) (hK : p.Ordered) {c : ℝ}
    (hc : ∀ x y : ℝ, 0 < x → 0 < y → x + y < 1 → ∀ ξ η : ℝ, c * (ξ ^ 2 + η ^ 2) ≤
      Hxx p x y * ξ ^ 2 + 2 * Hxy p x y * ξ * η + Hyy p x y * η ^ 2)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : x + y < 1) (hx' : 0 < x') (hy' : 0 < y')
    (hz' : x' + y' < 1) :
    c * ((x' - x) ^ 2 + (y' - y) ^ 2) ≤
      (Hx p x' y' - Hx p x y) * (x' - x) + (Hy p x' y' - Hy p x y) * (y' - y) := by
  set γ : ℝ → ℝ × ℝ := fun s => (x + s * (x' - x), y + s * (y' - y)) with hγ
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ 0 < (γ s).2 ∧ (γ s).1 + (γ s).2 < 1 := by
    rintro s ⟨h0, h1⟩
    simp only [hγ]
    refine ⟨?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hx', mul_nonneg (sub_nonneg.2 h1) hx.le]
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hy', mul_nonneg (sub_nonneg.2 h1) hy.le]
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h (sub_pos.2 hz'), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hz).le]
  have hγd : ∀ s, HasDerivAt γ (x' - x, y' - y) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s * (x' - x)) (x' - x) s := by
      simpa using ((hasDerivAt_id s).mul_const (x' - x)).const_add x
    have h2 : HasDerivAt (fun s : ℝ => y + s * (y' - y)) (y' - y) s := by
      simpa using ((hasDerivAt_id s).mul_const (y' - y)).const_add y
    exact h1.prodMk h2
  set g : ℝ → ℝ := fun s => Hx p (γ s).1 (γ s).2 * (x' - x) + Hy p (γ s).1 (γ s).2 * (y' - y)
    with hg
  set g' : ℝ → ℝ := fun s => Hxx p (γ s).1 (γ s).2 * (x' - x) ^ 2 +
    2 * Hxy p (γ s).1 (γ s).2 * (x' - x) * (y' - y) + Hyy p (γ s).1 (γ s).2 * (y' - y) ^ 2 with hg'
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    obtain ⟨m1, m2, m3⟩ := hmem s hs
    have d1 := (a2_Hx_deriv p hK m1 m2 m3).hasFDerivAt.comp_hasDerivAt s (hγd s)
    have d2 := (a2_Hy_deriv p m1 m2 m3).hasFDerivAt.comp_hasDerivAt s (hγd s)
    have h := (d1.mul_const (x' - x)).add (d2.mul_const (y' - y))
    refine h.congr_deriv ?_
    simp [hg']
    ring
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hgd s (Ioo_subset_Icc_self hs))
  obtain ⟨m1, m2, m3⟩ := hmem s (Ioo_subset_Icc_self hs)
  have h := hc _ _ m1 m2 m3 (x' - x) (y' - y)
  have e : g 1 - g 0 = (Hx p x' y' - Hx p x y) * (x' - x) + (Hy p x' y' - Hy p x y) * (y' - y) := by
    simp only [hg, hγ]
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    ring
  rw [← e]
  have : g' s = g 1 - g 0 := by rw [hsl]; simp
  rw [← this]
  exact h

/-- The closed triangle. -/
private def a2_K : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

private theorem a2_K_compact : IsCompact a2_K := by
  refine (isCompact_Icc : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

private theorem a2_S1_cont (p : Params) : Continuous fun q : ℝ × ℝ => p.S1 q.1 q.2 := by
  simp only [a2_S1_lin]
  fun_prop

private theorem a2_Hent_cont (p : Params) : Continuous fun q : ℝ × ℝ => Hent p q.1 q.2 := by
  have h := Real.continuous_mul_log
  have h1 : Continuous fun q : ℝ × ℝ => q.2 * Real.log q.2 := h.comp continuous_snd
  have h2 : Continuous fun q : ℝ × ℝ => q.1 * Real.log q.1 := h.comp continuous_fst
  have h3 : Continuous fun q : ℝ × ℝ => (1 - q.1 - q.2) * Real.log (1 - q.1 - q.2) :=
    h.comp (by fun_prop : Continuous fun q : ℝ × ℝ => 1 - q.1 - q.2)
  have h4 : Continuous fun q : ℝ × ℝ => p.S1 q.1 q.2 * Real.log (p.S1 q.1 q.2) :=
    h.comp (a2_S1_cont p)
  have h5 : Continuous fun q : ℝ × ℝ => (1 + p.θ * q.1) * Real.log (1 + p.θ * q.1) :=
    h.comp (by fun_prop : Continuous fun q : ℝ × ℝ => 1 + p.θ * q.1)
  unfold Hent
  exact (((h1.add (continuous_const.mul h3)).sub (continuous_const.mul h4)).add
    (continuous_const.mul h2)).sub (continuous_const.mul h5)

/-- Convexity bound for `t log t` towards `1/3`. -/
private theorem a2_conv {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) * a + s * (1 / 3)) * Real.log ((1 - s) * a + s * (1 / 3)) - a * Real.log a ≤ s := by
  have h := Real.convexOn_mul_log.2 (show a ∈ Ici (0 : ℝ) from ha)
    (show (1 / 3 : ℝ) ∈ Ici (0 : ℝ) by norm_num [mem_Ici]) (sub_nonneg.2 hs1) hs (by ring)
  simp only [smul_eq_mul] at h
  have h2 : (1 / 3 : ℝ) * Real.log (1 / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by norm_num) (by norm_num))
  have h3 : -1 ≤ a * Real.log a := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; norm_num
    · have := Real.one_sub_inv_le_log_of_pos h0
      have h4 : a * (1 - a⁻¹) ≤ a * Real.log a := mul_le_mul_of_nonneg_left this ha
      have h5 : a * (1 - a⁻¹) = a - 1 := by field_simp
      linarith
  nlinarith

/-- Tangent bound for `-t log t`. -/
private theorem a2_tang {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log a - b * Real.log b ≤ (Real.log a + 1) * (a - b) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  have h2 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
  have h3 : b * (1 - a / b) = b - a := by field_simp
  nlinarith

private theorem a2_key {κ X Y Z g s : ℝ} (hκ : 1 ≤ κ) (hg : g ≤ 0) (hs : 0 ≤ s) (hX : X ≤ s)
    (hY : Y ≤ s)
    (hZ : Z ≤ s) (h : X = g ∨ Y = g ∨ Z = g) : Y + κ * Z + κ * X ≤ g + s * (1 + 2 * κ) := by
  have h0 : 0 ≤ κ := by linarith
  have h1 : κ * g ≤ g := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hX h0
  have h3 := mul_le_mul_of_nonneg_left hZ h0
  have h4 : 0 ≤ κ * s := mul_nonneg h0 hs
  rcases h with h | h | h
  · subst h; linarith
  · subst h; linarith
  · subst h; linarith

private theorem a2_interior (p : Params) (hK : p.Ordered) (w q : ℝ × ℝ) (hq : q ∈ a2_K)
    (hmin : ∀ r ∈ a2_K, Hent p q.1 q.2 - (w.1 * q.1 + w.2 * q.2) ≤
      Hent p r.1 r.2 - (w.1 * r.1 + w.2 * r.2)) :
    0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := by
  obtain ⟨hc, hm, ht⟩ := a2_facts p hK
  obtain ⟨x, y⟩ := q
  obtain ⟨hx, hy, hz⟩ := hq
  simp only at hx hy hz hmin ⊢
  by_contra hcon
  have hcase : x = 0 ∨ y = 0 ∨ 1 - x - y = 0 := by
    by_contra h
    push Not at h
    exact hcon ⟨lt_of_le_of_ne hx (Ne.symm h.1), lt_of_le_of_ne hy (Ne.symm h.2.1),
      lt_of_le_of_ne hz fun h' => h.2.2 (by linarith)⟩
  have hSq : 0 < p.S1 x y := p.S1_pos hx hy hz
  set β : ℝ := 1 / (1 + p.epsM) with hβ
  set γ : ℝ := (1 + p.epsC) * p.epsM / ((1 + p.epsM) * p.θ) with hγ
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  set R : ℝ := (1 + 2 * (1 + p.epsC)) +
    β * ((Real.log (p.S1 x y) + 1) * (p.S1 x y - p.S1 (1/3) (1/3)))
    + γ * ((Real.log (1 + p.θ * x) + 1) * (p.θ * (x - 1/3))) -
      (w.1 * (1 / 3 - x) + w.2 * (1 / 3 - y)) with hR
  set s : ℝ := Real.exp (-(3 * |R|) - 1) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := by
    rw [hs]; exact Real.exp_le_one_iff.2 (by have := abs_nonneg R; linarith)
  have hlogs : Real.log s = -(3 * |R|) - 1 := by rw [hs, Real.log_exp]
  have hsmall : (s * (1 / 3)) * Real.log (s * (1 / 3)) + s * R < 0 := by
    have h1 : Real.log (s * (1 / 3)) ≤ Real.log s :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : R ≤ |R| := le_abs_self R
    have h3 : Real.log (s * (1 / 3)) + 3 * R < 0 := by rw [hlogs] at h1; linarith
    nlinarith
  set x' := (1 - s) * x + s * (1 / 3) with hx'
  set y' := (1 - s) * y + s * (1 / 3) with hy'
  have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have hx'0 : 0 < x' := by have := mul_nonneg h1s hx; rw [hx']; linarith
  have hy'0 : 0 < y' := by have := mul_nonneg h1s hy; rw [hy']; linarith
  have hz' : 1 - x' - y' = (1 - s) * (1 - x - y) + s * (1 / 3) := by rw [hx', hy']; ring
  have hz'0 : x' + y' ≤ 1 := by
    have : 0 ≤ (1 - s) * (1 - x - y) := mul_nonneg h1s (by linarith)
    linarith
  have hS' : 0 < p.S1 x' y' := p.S1_pos hx'0.le hy'0.le hz'0
  have hSd : p.S1 x y - p.S1 x' y' = s * (p.S1 x y - p.S1 (1/3) (1/3)) := by
    simp only [a2_S1_lin, hx', hy']; ring
  have m := hmin (x', y') ⟨hx'0.le, hy'0.le, hz'0⟩
  simp only at m
  have cx := a2_conv hx hs0.le hs1
  have cy := a2_conv hy hs0.le hs1
  have cz := a2_conv (a := 1 - x - y) (by linarith) hs0.le hs1
  rw [← hz'] at cz
  rw [← hx'] at cx
  rw [← hy'] at cy
  have tS := a2_tang hSq hS'
  rw [hSd] at tS
  have hTx : 0 < 1 + p.θ * x := by positivity
  have hTx' : 0 < 1 + p.θ * x' := by positivity
  have tT := a2_tang hTx hTx'
  have hTd : (1 + p.θ * x) - (1 + p.θ * x') = s * (p.θ * (x - 1/3)) := by rw [hx']; ring
  rw [hTd] at tT
  have tS' := mul_le_mul_of_nonneg_left tS hβ0
  have tT' := mul_le_mul_of_nonneg_left tT hγ0
  have hwl : w.1 * x' + w.2 * y' - (w.1 * x + w.2 * y) =
      s * (w.1 * (1 / 3 - x) + w.2 * (1 / 3 - y)) := by rw [hx', hy']; ring
  have hκ : 1 ≤ 1 + p.epsC := by linarith
  have hneg : (s * (1 / 3)) * Real.log (s * (1 / 3)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (by positivity) (by linarith))
  -- entropy decomposition
  have key : (y' * Real.log y' - y * Real.log y) +
      (1 + p.epsC) * ((1 - x' - y') * Real.log (1 - x' - y') -
        (1 - x - y) * Real.log (1 - x - y)) +
      (1 + p.epsC) * (x' * Real.log x' - x * Real.log x) ≤
        (s * (1 / 3)) * Real.log (s * (1 / 3)) + s * (1 + 2 * (1 + p.epsC)) := by
    refine a2_key hκ hneg hs0.le cx cy cz ?_
    rcases hcase with h0 | h0 | h0
    · left; rw [hx', h0]; simp
    · right; left; rw [hy', h0]; simp
    · right; right; rw [hz', h0]; simp
  have hfin : Hent p x' y' - (w.1 * x' + w.2 * y') - (Hent p x y - (w.1 * x + w.2 * y)) ≤
      (s * (1 / 3)) * Real.log (s * (1 / 3)) + s * R := by
    simp only [Hent, hR]
    rw [← hβ, ← hγ]
    linear_combination key + tS' + tT' - hwl
  linarith

private theorem a2_exists_min (p : Params) (hK : p.Ordered) (w : ℝ × ℝ) : ∃ q : ℝ × ℝ,
    (0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1) ∧ Hx p q.1 q.2 = w.1 ∧ Hy p q.1 q.2 = w.2 ∧
      ∀ r ∈ a2_K, Hent p q.1 q.2 - (w.1 * q.1 + w.2 * q.2) ≤
        Hent p r.1 r.2 - (w.1 * r.1 + w.2 * r.2) := by
  have hcont : Continuous fun q : ℝ × ℝ => Hent p q.1 q.2 - (w.1 * q.1 + w.2 * q.2) :=
    (a2_Hent_cont p).sub (by fun_prop)
  obtain ⟨q, hq, hmin⟩ := a2_K_compact.exists_isMinOn ⟨(0, 0), by simp [a2_K]⟩ hcont.continuousOn
  have hmin' : ∀ r ∈ a2_K, Hent p q.1 q.2 - (w.1 * q.1 + w.2 * q.2) ≤
      Hent p r.1 r.2 - (w.1 * r.1 + w.2 * r.2) := fun r hr => isMinOn_iff.1 hmin r hr
  obtain ⟨h1, h2, h3⟩ := a2_interior p hK w q hq hmin'
  have hnh : a2_K ∈ 𝓝 q := by
    have ho : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    exact mem_of_superset (ho.mem_nhds ⟨h1, h2, h3⟩) fun r hr => ⟨hr.1.le, hr.2.1.le, hr.2.2.le⟩
  have hloc := hmin.isLocalMin hnh
  have hl : HasFDerivAt (fun q : ℝ × ℝ => w.1 * q.1 + w.2 * q.2)
      (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul w.1).add (hasFDerivAt_snd.const_mul w.2)
  have hd := (a2_Hent_deriv p hK h1 h2 h3).sub hl
  have h0 := hloc.hasFDerivAt_eq_zero hd
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h0
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h0
  simp at e1 e2
  exact ⟨q, ⟨h1, h2, h3⟩, by linarith, by linarith, hmin'⟩

/-- The determinant of the Hessian. -/
private noncomputable def a2_det (p : Params) (x y : ℝ) : ℝ := Hxx p x y * Hyy p x y - Hxy p x y ^ 2

private theorem a2_det_pos (p : Params) {c x y : ℝ} (hc0 : 0 < c)
    (hc : ∀ ξ η : ℝ, c * (ξ ^ 2 + η ^ 2) ≤
      Hxx p x y * ξ ^ 2 + 2 * Hxy p x y * ξ * η + Hyy p x y * η ^ 2) : 0 < a2_det p x y := by
  have h1 := hc 1 0
  have h2 := hc (-Hxy p x y) (Hxx p x y)
  have h3 : 0 < Hxx p x y := by nlinarith
  have h4 : 0 < Hxx p x y * a2_det p x y := by
    have e : Hxx p x y * (-Hxy p x y) ^ 2 + 2 * Hxy p x y * (-Hxy p x y) * Hxx p x y +
        Hyy p x y * Hxx p x y ^ 2 = Hxx p x y * a2_det p x y := by unfold a2_det; ring
    rw [e] at h2
    have : 0 < c * ((-Hxy p x y) ^ 2 + Hxx p x y ^ 2) := by positivity
    linarith
  exact (pos_iff_pos_of_mul_pos h4).1 h3

/-- First row of the inverse Hessian. -/
private noncomputable def a2_L1 (p : Params) (x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Hyy p x y / a2_det p x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(Hxy p x y / a2_det p x y)) • ContinuousLinearMap.snd ℝ ℝ ℝ
/-- Second row of the inverse Hessian. -/
private noncomputable def a2_L2 (p : Params) (x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-(Hxy p x y / a2_det p x y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Hxx p x y / a2_det p x y) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem a2_L1_apply (p : Params) (x y : ℝ) (d : ℝ × ℝ) : a2_L1 p x y d =
    Hyy p x y / a2_det p x y * d.1 - Hxy p x y / a2_det p x y * d.2 := by
  simp [a2_L1, sub_eq_add_neg]
private theorem a2_L2_apply (p : Params) (x y : ℝ) (d : ℝ × ℝ) : a2_L2 p x y d =
    -(Hxy p x y / a2_det p x y) * d.1 + Hxx p x y / a2_det p x y * d.2 := by
  simp [a2_L2]

private theorem a2_inv1 (p : Params) {x y : ℝ} (h : 0 < a2_det p x y) (d : ℝ × ℝ) :
    Hxx p x y * a2_L1 p x y d + Hxy p x y * a2_L2 p x y d = d.1 := by
  rw [a2_L1_apply, a2_L2_apply]
  have h' := h.ne'
  field_simp
  unfold a2_det
  ring
private theorem a2_inv2 (p : Params) {x y : ℝ} (h : 0 < a2_det p x y) (d : ℝ × ℝ) :
    Hxy p x y * a2_L1 p x y d + Hyy p x y * a2_L2 p x y d = d.2 := by
  rw [a2_L1_apply, a2_L2_apply]
  have h' := h.ne'
  field_simp
  unfold a2_det
  ring

/-- The Hessian as an equivalence. -/
private noncomputable def a2_equiv (p : Params) {x y : ℝ} (h : 0 < a2_det p x y) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (((Hxx p x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Hxy p x y) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((Hxy p x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Hyy p x y) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((a2_L1 p x y).prod (a2_L2 p x y))
    (by
      intro d
      have h' := h.ne'
      ext
      · simp [a2_L1_apply]
        field_simp
        unfold a2_det
        ring
      · simp [a2_L2_apply]
        field_simp
        unfold a2_det
        ring)
    (by
      intro d
      ext
      · simpa using a2_inv1 p h d
      · simpa using a2_inv2 p h d)

private theorem a2_absbound {c a b D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (h : c * (a ^ 2 + b ^ 2) ≤ D * (|a| + |b|)) :
    |a| + |b| ≤ 2 / c * D := by
  have h1 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ |a| + |b|) with h0 | h0
  · rw [← h0]; positivity
  · have h2 : c * (|a| + |b|) ≤ 2 * D := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon h0]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

private theorem a2_entries_cont (p : Params) (hK : p.Ordered) {U : ℝ × ℝ → ℝ × ℝ}
    (hU : Continuous U)
    (hO : ∀ w, 0 < (U w).1 ∧ 0 < (U w).2 ∧ (U w).1 + (U w).2 < 1) :
    (Continuous fun w => Hxx p (U w).1 (U w).2) ∧ (Continuous fun w => Hxy p (U w).1 (U w).2) ∧
      Continuous fun w => Hyy p (U w).1 (U w).2 := by
  obtain ⟨hc, hm, ht⟩ := a2_facts p hK
  have c1 : Continuous fun w => (U w).1 := continuous_fst.comp hU
  have c2 : Continuous fun w => (U w).2 := continuous_snd.comp hU
  have cS : Continuous fun w => p.S1 (U w).1 (U w).2 := (a2_S1_cont p).comp hU
  have n1 : ∀ w, (U w).1 ≠ 0 := fun w => (hO w).1.ne'
  have n2 : ∀ w, (U w).2 ≠ 0 := fun w => (hO w).2.1.ne'
  have n3 : ∀ w, 1 - (U w).1 - (U w).2 ≠ 0 := fun w => by have := (hO w).2.2; linarith
  have n4 : ∀ w, p.S1 (U w).1 (U w).2 ≠ 0 := fun w =>
    (p.S1_pos (hO w).1.le (hO w).2.1.le (hO w).2.2.le).ne'
  have n5 : ∀ w, 1 + p.θ * (U w).1 ≠ 0 := fun w => by have := (hO w).1; positivity
  have c3 : Continuous fun w => 1 - (U w).1 - (U w).2 := (continuous_const.sub c1).sub c2
  have c5 : Continuous fun w => 1 + p.θ * (U w).1 := continuous_const.add (continuous_const.mul c1)
  unfold Hxx Hxy Hyy
  refine ⟨continuous_const.mul (((continuous_const.div c1 n1).add (continuous_const.div c3 n3)).sub
    (continuous_const.mul ((continuous_const.div cS n4).add (continuous_const.div c5 n5)))),
    continuous_const.mul ((continuous_const.div c3 n3).sub (continuous_const.div cS n4)),
    ((continuous_const.div c2 n2).add (continuous_const.div c3 n3)).sub
      (continuous_const.div cS n4)⟩

private theorem a2_logs (p : Params) (hK : p.Ordered) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : x + y < 1) :
    |Real.log (p.S1 x y)| ≤ Real.log ((1 + p.epsC) * (1 + p.epsM)) ∧
      |Real.log (1 + p.θ * x)| ≤ Real.log (1 + p.θ) := by
  obtain ⟨hc, hm, ht⟩ := a2_facts p hK
  obtain ⟨b1, b2⟩ := p.S1_bounds hK hx.le hy.le hz.le
  have hS1 : 1 ≤ p.S1 x y := by linarith
  have hT1 : 1 ≤ 1 + p.θ * x := by have := mul_pos ht hx; linarith
  have hT2 : 1 + p.θ * x ≤ 1 + p.θ := by nlinarith
  rw [abs_of_nonneg (Real.log_nonneg hS1), abs_of_nonneg (Real.log_nonneg hT1)]
  exact ⟨Real.log_le_log (by linarith) b2, Real.log_le_log (by linarith) hT2⟩

private theorem exists_entropy (p : Params) (hK : p.Ordered) (hpos : p.PositivityConditions) :
    Nonempty (Entropy p) := by
  classical
  obtain ⟨c, hc0, hc⟩ := hess_lower p hK
  obtain ⟨δ, hδ, C1, hdis⟩ := dissipation_form p hK hpos
  obtain ⟨hec, hem, hth⟩ := a2_facts p hK
  choose U hO hUx hUy hmin using a2_exists_min p hK
  have hdet : ∀ w, 0 < a2_det p (U w).1 (U w).2 := fun w =>
    a2_det_pos p hc0 (hc _ _ (hO w).1 (hO w).2.1 (hO w).2.2)
  have hlip : ∀ w w', |(U w').1 - (U w).1| + |(U w').2 - (U w).2| ≤ 2 / c * ‖w' - w‖ := by
    intro w w'
    refine a2_absbound hc0 (norm_nonneg _) ?_
    have h := a2_mono p hK hc (hO w).1 (hO w).2.1 (hO w).2.2 (hO w').1 (hO w').2.1 (hO w').2.2
    rw [hUx, hUy, hUx, hUy] at h
    refine h.trans ?_
    have n1 : |w'.1 - w.1| ≤ ‖w' - w‖ := norm_fst_le (w' - w)
    have n2 : |w'.2 - w.2| ≤ ‖w' - w‖ := norm_snd_le (w' - w)
    have m1 : (w'.1 - w.1) * ((U w').1 - (U w).1) ≤ ‖w' - w‖ * |(U w').1 - (U w).1| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have m2 : (w'.2 - w.2) * ((U w').2 - (U w).2) ≤ ‖w' - w‖ * |(U w').2 - (U w).2| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  have hUc : Continuous U := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun w' => 2 / c * ‖w' - w‖) (fun _ => norm_nonneg _) (fun w' => ?_) ?_
    · refine le_trans ?_ (hlip w w')
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    · have : Continuous fun w' : ℝ × ℝ => 2 / c * ‖w' - w‖ := by fun_prop
      simpa using this.tendsto w
  have hUd : ∀ w, HasFDerivAt U ((a2_L1 p (U w).1 (U w).2).prod (a2_L2 p (U w).1 (U w).2)) w := by
    intro w
    have hf : HasFDerivAt (fun q : ℝ × ℝ => (Hx p q.1 q.2, Hy p q.1 q.2))
        ((a2_equiv p (hdet w) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (U w) :=
      (a2_Hx_deriv p hK (hO w).1 (hO w).2.1 (hO w).2.2).hasFDerivAt.prodMk
        (a2_Hy_deriv p (hO w).1 (hO w).2.1 (hO w).2.2).hasFDerivAt
    exact HasFDerivAt.of_local_left_inverse hUc.continuousAt hf
      (Eventually.of_forall fun y => Prod.ext (hUx y) (hUy y))
  have hU1 : ∀ w, HasFDerivAt (fun w => (U w).1) (a2_L1 p (U w).1 (U w).2) w := fun w =>
    (hUd w).fst
  have hU2 : ∀ w, HasFDerivAt (fun w => (U w).2) (a2_L2 p (U w).1 (U w).2) w := fun w =>
    (hUd w).snd
  obtain ⟨cxx, cxy, cyy⟩ := a2_entries_cont p hK hUc hO
  have cdet : Continuous fun w => a2_det p (U w).1 (U w).2 := (cxx.mul cyy).sub (cxy.pow 2)
  have ndet : ∀ w, a2_det p (U w).1 (U w).2 ≠ 0 := fun w => (hdet w).ne'
  have cL1 : Continuous fun w => a2_L1 p (U w).1 (U w).2 :=
    ((cyy.div cdet ndet).smul continuous_const).add
      ((cxy.div cdet ndet).neg.smul continuous_const)
  have cL2 : Continuous fun w => a2_L2 p (U w).1 (U w).2 :=
    ((cxy.div cdet ndet).neg.smul continuous_const).add
      ((cxx.div cdet ndet).smul continuous_const)
  have fU1 : fderiv ℝ (fun w => (U w).1) = fun w => a2_L1 p (U w).1 (U w).2 :=
    funext fun w => (hU1 w).fderiv
  have fU2 : fderiv ℝ (fun w => (U w).2) = fun w => a2_L2 p (U w).1 (U w).2 :=
    funext fun w => (hU2 w).fderiv
  have hLb : ∀ w d, |a2_L1 p (U w).1 (U w).2 d| + |a2_L2 p (U w).1 (U w).2 d| ≤ 2 / c * ‖d‖ := by
    intro w d
    refine a2_absbound hc0 (norm_nonneg _) ?_
    set ξ := a2_L1 p (U w).1 (U w).2 d
    set η := a2_L2 p (U w).1 (U w).2 d
    have h := hc _ _ (hO w).1 (hO w).2.1 (hO w).2.2 ξ η
    have i1 : Hxx p (U w).1 (U w).2 * ξ + Hxy p (U w).1 (U w).2 * η = d.1 := a2_inv1 p (hdet w) d
    have i2 : Hxy p (U w).1 (U w).2 * ξ + Hyy p (U w).1 (U w).2 * η = d.2 := a2_inv2 p (hdet w) d
    have e : Hxx p (U w).1 (U w).2 * ξ ^ 2 + 2 * Hxy p (U w).1 (U w).2 * ξ * η +
        Hyy p (U w).1 (U w).2 * η ^ 2 = d.1 * ξ + d.2 * η := by rw [← i1, ← i2]; ring
    rw [e] at h
    refine h.trans ?_
    have n1 : |d.1| ≤ ‖d‖ := norm_fst_le d
    have n2 : |d.2| ≤ ‖d‖ := norm_snd_le d
    have m1 : d.1 * ξ ≤ ‖d‖ * |ξ| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have m2 : d.2 * η ≤ ‖d‖ * |η| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  have hHsd : ∀ w, HasFDerivAt (fun w : ℝ × ℝ => (U w).1 * w.1 + (U w).2 * w.2 -
      Hent p (U w).1 (U w).2)
      ((U w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (U w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    intro w
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      hasFDerivAt_snd
    have hH := (a2_Hent_deriv p hK (hO w).1 (hO w).2.1 (hO w).2.2).comp w (hUd w)
    have h := (((hU1 w).mul h1).add ((hU2 w).mul h2)).sub hH
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext (f := (_ : ℝ × ℝ →L[ℝ] ℝ)) fun d => ?_
    simp [hUx, hUy]
    ring
  have fHs : fderiv ℝ (fun w : ℝ × ℝ => (U w).1 * w.1 + (U w).2 * w.2 - Hent p (U w).1 (U w).2) =
      fun w => (U w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (U w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun w => (hHsd w).fderiv
  obtain ⟨CH, hCH⟩ := a2_K_compact.exists_bound_of_continuousOn (a2_Hent_cont p).continuousOn
  have hCH' : ∀ r ∈ a2_K, |Hent p r.1 r.2| ≤ CH := fun r hr => hCH r hr
  have hUK : ∀ w, U w ∈ a2_K := fun w => ⟨(hO w).1.le, (hO w).2.1.le, (hO w).2.2.le⟩
  set LS := Real.log ((1 + p.epsC) * (1 + p.epsM)) with hLS
  set LT := Real.log (1 + p.θ) with hLT
  have hLS0 : 0 ≤ LS := (abs_nonneg _).trans (a2_logs p hK (hO 0).1 (hO 0).2.1 (hO 0).2.2).1
  have hLT0 : 0 ≤ LT := (abs_nonneg _).trans (a2_logs p hK (hO 0).1 (hO 0).2.1 (hO 0).2.2).2
  have hCH0 : 0 ≤ CH := (abs_nonneg _).trans (hCH' _ (hUK 0))
  set r : ℝ := p.epsM / (1 + p.epsM) with hr
  have hr0 : 0 ≤ r := by positivity
  set CC : ℝ := CH + (1 + p.epsC) * (r * (LS + LT)) + p.epsC * LS + |C1| with hCC
  have q1 : 0 ≤ (1 + p.epsC) * (r * (LS + LT)) := by positivity
  have q2 : 0 ≤ p.epsC * LS := by positivity
  have q3 := abs_nonneg C1
  refine ⟨{
    U1 := fun w => (U w).1
    U2 := fun w => (U w).2
    Hs := fun w => (U w).1 * w.1 + (U w).2 * w.2 - Hent p (U w).1 (U w).2
    κ := 1 + p.epsC
    C := CC
    B := 2 / c
    δ := δ
    κ_nonneg := by positivity
    δ_pos := hδ
    U1_pos := fun w => (hO w).1
    U2_pos := fun w => (hO w).2.1
    sum_lt := fun w => (hO w).2.2
    U1_smooth := contDiff_one_iff_fderiv.2
      ⟨fun w => (hU1 w).differentiableAt, by rw [fU1]; exact cL1⟩
    U2_smooth := contDiff_one_iff_fderiv.2
      ⟨fun w => (hU2 w).differentiableAt, by rw [fU2]; exact cL2⟩
    U1_deriv := ?_
    U2_deriv := ?_
    Hs_smooth := contDiff_one_iff_fderiv.2 ⟨fun w => (hHsd w).differentiableAt, ?_⟩
    Hs_deriv := ?_
    fenchel := ?_
    legendre := ?_
    log1 := ?_
    log2 := ?_
    dissipation := ?_ }⟩
  · intro w
    rw [fU1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hLb w d)
  · intro w
    rw [fU2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hLb w d)
  · rw [fHs]
    exact ((continuous_fst.comp hUc).smul continuous_const).add
      ((continuous_snd.comp hUc).smul continuous_const)
  · intro w d
    rw [fHs]
    simp
  · intro w a b ha hb hab
    have h := hmin w (a, b) ⟨ha, hb, hab⟩
    have h2 := (abs_le.1 (hCH' (a, b) ⟨ha, hb, hab⟩)).2
    simp only at h h2 ⊢
    linarith
  · intro w
    have h2 := (abs_le.1 (hCH' _ (hUK w))).1
    linarith
  · intro w
    obtain ⟨l1, l2⟩ := a2_logs p hK (hO w).1 (hO w).2.1 (hO w).2.2
    have e : w.1 - (1 + p.epsC) * (Real.log (U w).1 - Real.log (1 - (U w).1 - (U w).2)) =
        (1 + p.epsC) * (r * (Real.log (p.S1 (U w).1 (U w).2) - Real.log (1 + p.θ * (U w).1))) := by
      rw [← hUx w, Hx]; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + p.epsC), abs_of_nonneg hr0]
    have t := (abs_sub (Real.log (p.S1 (U w).1 (U w).2)) (Real.log (1 + p.θ * (U w).1))).trans
      (add_le_add l1 l2)
    have t2 : (1 + p.epsC) *
        (r * |Real.log (p.S1 (U w).1 (U w).2) - Real.log (1 + p.θ * (U w).1)|) ≤
        (1 + p.epsC) * (r * (LS + LT)) := by gcongr
    linarith
  · intro w
    obtain ⟨l1, l2⟩ := a2_logs p hK (hO w).1 (hO w).2.1 (hO w).2.2
    have e : w.2 - (Real.log (U w).2 - (1 + p.epsC) * Real.log (1 - (U w).1 - (U w).2)) =
        p.epsC * Real.log (p.S1 (U w).1 (U w).2) := by
      rw [← hUy w, Hy]; ring
    rw [e, abs_mul, abs_of_nonneg hec]
    have t2 : p.epsC * |Real.log (p.S1 (U w).1 (U w).2)| ≤ p.epsC * LS := by gcongr
    linarith
  · intro w d h dh hh
    rw [fU1, fU2]
    simp only
    have hd := hdis _ _ h (hO w).1 (hO w).2.1 (hO w).2.2 hh (a2_L1 p (U w).1 (U w).2 d)
      (a2_L2 p (U w).1 (U w).2 d) dh
    rw [a2_inv1 p (hdet w) d, a2_inv2 p (hdet w) d] at hd
    refine le_trans ?_ hd
    have : C1 * dh ^ 2 ≤ CC * dh ^ 2 := by
      have := le_abs_self C1
      gcongr
      linarith
    linarith

end

/-! ### The proton variable and the reaction terms -/

section

private theorem sp_pos (w : ℝ) : 0 < sp w :=
  Real.log_pos (by have := Real.exp_pos w; linarith)

private theorem hasDerivAt_sp (w : ℝ) : HasDerivAt sp (Real.exp w / (1 + Real.exp w)) w :=
  ((Real.hasDerivAt_exp w).const_add 1).log (by positivity)

private theorem contDiff_sp : ContDiff ℝ ∞ sp :=
  (contDiff_const.add Real.contDiff_exp).log fun w => by positivity

private theorem hasDerivAt_spI (w : ℝ) : HasDerivAt spI (sp w) w :=
  (contDiff_sp.continuous.integral_hasStrictDerivAt 0 w).hasDerivAt

private theorem b_le_sp (w : ℝ) : w ≤ sp w := by
  have h := Real.log_le_log (Real.exp_pos w) (by linarith : Real.exp w ≤ 1 + Real.exp w)
  rwa [Real.log_exp] at h

private theorem b_sp_le_exp (w : ℝ) : sp w ≤ Real.exp w := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp w)
  unfold sp
  linarith

private theorem b_sp_le (w : ℝ) (hw : 0 ≤ w) : sp w ≤ w + 1 := by
  have h1 : (1 : ℝ) ≤ Real.exp w := Real.one_le_exp hw
  have h2 : 1 + Real.exp w ≤ Real.exp (w + 1) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have h := Real.log_le_log (by positivity) h2
  rwa [Real.log_exp] at h

private theorem b_sp_int (a b : ℝ) : IntervalIntegrable sp volume a b :=
  contDiff_sp.continuous.intervalIntegrable a b

private theorem b_spI_lower (w : ℝ) (hw : 0 ≤ w) : w ^ 2 / 2 ≤ spI w := by
  have h := intervalIntegral.integral_mono_on hw
    (continuous_id.intervalIntegrable 0 w) (b_sp_int 0 w) fun s _ => b_le_sp s
  simpa [spI] using h

private theorem b_spI_upper (w : ℝ) (hw : 0 ≤ w) : spI w ≤ w ^ 2 / 2 + w := by
  have h := intervalIntegral.integral_mono_on hw (b_sp_int 0 w)
    ((by fun_prop : Continuous fun s : ℝ => s + 1).intervalIntegrable 0 w)
    fun s hs => (b_sp_le s hs.1 : sp s ≤ s + 1)
  rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable 0 w)
    (continuous_const.intervalIntegrable 0 w)] at h
  simpa [spI] using h

private theorem b_spI_neg (w : ℝ) (hw : w ≤ 0) : -1 ≤ spI w ∧ spI w ≤ 0 := by
  have h := intervalIntegral.integral_mono_on hw (b_sp_int w 0)
    (Real.continuous_exp.intervalIntegrable w 0) fun s _ => b_sp_le_exp s
  have h0 : 0 ≤ ∫ s in w..0, sp s := intervalIntegral.integral_nonneg hw fun s _ => (sp_pos s).le
  rw [integral_exp, Real.exp_zero] at h
  have hs : spI w = -∫ s in w..0, sp s := intervalIntegral.integral_symm _ _
  have := Real.exp_pos w
  constructor <;> linarith

private theorem b_neg_mul_exp (w : ℝ) : -w * Real.exp w ≤ 1 := by
  have h := Real.add_one_le_exp (-w)
  have h2 := Real.exp_pos w
  have h3 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  nlinarith

private theorem spI_fenchel (w a : ℝ) (ha : 0 ≤ a) : 0 ≤ spI w - a * w + a ^ 2 / 2 + 1 := by
  rcases le_total 0 w with hw | hw
  · have := b_spI_lower w hw
    nlinarith [sq_nonneg (w - a)]
  · have := (b_spI_neg w hw).1
    nlinarith [mul_nonneg ha (neg_nonneg.2 hw), sq_nonneg a]

private theorem spI_legendre : ∃ C : ℝ, ∀ w, sp w ^ 2 / 4 - C ≤ sp w * w - spI w := by
  refine ⟨3, fun w => ?_⟩
  have hp := sp_pos w
  rcases le_total 0 w with hw | hw
  · have h1 := b_spI_upper w hw
    have h2 := b_le_sp w
    have h3 := b_sp_le w hw
    nlinarith [sq_nonneg (w - 3), mul_nonneg hw (sub_nonneg.2 h2),
      mul_nonneg hp.le (sub_nonneg.2 h3)]
  · have h1 := (b_spI_neg w hw).2
    have h2 := b_sp_le_exp w
    have h3 := b_neg_mul_exp w
    have h4 : Real.exp w ≤ 1 := Real.exp_le_one_iff.2 hw
    have h5 : -w * sp w ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hw)]
    nlinarith

private theorem b_lip {f : ℝ × ℝ × ℝ → ℝ} (hf : ∃ L, LipschitzOnWith L f closedState) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ closedState, ∀ v' ∈ closedState, ∀ d : ℝ, |v.1 - v'.1| ≤ d →
      |v.2.1 - v'.2.1| ≤ d → |v.2.2 - v'.2.2| ≤ d → |f v - f v'| ≤ L * d := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L, L.2, fun v hv v' hv' d h1 h2 h3 => ?_⟩
  have h := hL.dist_le_mul v hv v' hv'
  rw [Real.dist_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le h1 (max_le h2 h3)

private theorem b_growth {f : ℝ × ℝ × ℝ → ℝ} {L : ℝ}
    (hL : ∀ v ∈ closedState, ∀ v' ∈ closedState, ∀ d : ℝ, |v.1 - v'.1| ≤ d →
      |v.2.1 - v'.2.1| ≤ d → |v.2.2 - v'.2.2| ≤ d → |f v - f v'| ≤ L * d) {x y h : ℝ}
    (hv : (x, y, h) ∈ closedState) : |f (x, y, h)| ≤ |f (0, 0, 0)| + L * (1 + h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  simp only at h1 h2 h3 h4
  have h0 : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ closedState := by simp [closedState]
  have h5 := hL (x, y, h) ⟨h1, h2, h3, h4⟩ _ h0 (1 + h)
    (by simp only [sub_zero, abs_of_nonneg h1]; linarith)
    (by simp only [sub_zero, abs_of_nonneg h2]; linarith)
    (by simp only [sub_zero, abs_of_nonneg h4]; linarith)
  have h6 := abs_sub_abs_le_abs_sub (f (x, y, h)) (f (0, 0, 0))
  linarith

private theorem b_xlog {x : ℝ} (hx : 0 < x) : -(x * Real.log x) ≤ 1 := by
  have h := Real.one_sub_inv_le_log_of_pos hx
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
  rw [h2] at h1
  linarith

private theorem reaction_bound {p : Params} (S : Entropy p) {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    (hf : ReactionHypotheses fc fm fh) : ∃ C : ℝ, ∀ (w : ℝ × ℝ) (h : ℝ), 0 ≤ h →
      fc (S.U1 w, S.U2 w, h) * w.1 + fm (S.U1 w, S.U2 w, h) * w.2 ≤ C * (1 + h) := by
  obtain ⟨L, hL0, hL⟩ := b_lip hf.lipschitz_c
  obtain ⟨M, hM0, hM⟩ := b_lip hf.lipschitz_m
  set A : ℝ := |fc (0, 0, 0)|
  set B : ℝ := |fm (0, 0, 0)|
  refine ⟨S.κ * L + M + S.κ * (L + M) + |S.C| * (A + L + B + M), fun w h hh => ?_⟩
  have hx := S.U1_pos w
  have hy := S.U2_pos w
  have hs := S.sum_lt w
  have l1 := S.log1 w
  have l2 := S.log2 w
  have hκ := S.κ_nonneg
  generalize S.U1 w = x at *
  generalize S.U2 w = y at *
  have hz : 0 < 1 - x - y := by linarith
  have hv : (x, y, h) ∈ closedState := ⟨hx.le, hy.le, by simpa using hs.le, hh⟩
  have hvx : ((0 : ℝ), y, h) ∈ closedState := ⟨le_rfl, hy.le, by simp; linarith, hh⟩
  have hvy : (x, (0 : ℝ), h) ∈ closedState := ⟨hx.le, le_rfl, by simp; linarith, hh⟩
  have hvz : (x, 1 - x, h) ∈ closedState := ⟨hx.le, by simp; linarith, by simp, hh⟩
  have gc := b_growth hL hv
  have gm := b_growth hM hv
  have c1 : -(L * x) ≤ fc (x, y, h) := by
    have h1 := hL _ hv _ hvx x (by simp [abs_of_pos hx]) (by simpa using hx.le)
      (by simpa using hx.le)
    have h2 := hf.fc_nonneg _ hvx rfl
    have := (abs_le.1 h1).1
    linarith
  have c2 : -(M * y) ≤ fm (x, y, h) := by
    have h1 := hM _ hv _ hvy y (by simpa using hy.le) (by simp [abs_of_pos hy])
      (by simpa using hy.le)
    have h2 := hf.fm_nonneg _ hvy rfl
    have := (abs_le.1 h1).1
    linarith
  have c3 : fc (x, y, h) + fm (x, y, h) ≤ (L + M) * (1 - x - y) := by
    have e : |y - (1 - x)| ≤ 1 - x - y := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h1 := hL _ hv _ hvz (1 - x - y) (by simpa using hz.le) e (by simpa using hz.le)
    have h2 := hM _ hv _ hvz (1 - x - y) (by simpa using hz.le) e (by simpa using hz.le)
    have h3 := hf.add_nonpos _ hvz (by simp)
    have h4 := (abs_le.1 h1).2
    have h5 := (abs_le.1 h2).2
    linarith
  generalize fc (x, y, h) = F at *
  generalize fm (x, y, h) = G at *
  have lx : Real.log x ≤ 0 := Real.log_nonpos hx.le (by linarith)
  have ly : Real.log y ≤ 0 := Real.log_nonpos hy.le (by linarith)
  have lz : Real.log (1 - x - y) ≤ 0 := Real.log_nonpos hz.le (by linarith)
  have xx := b_xlog hx
  have xy := b_xlog hy
  have xz := b_xlog hz
  have t1 : F * Real.log x ≤ L := by
    nlinarith [mul_le_mul_of_nonneg_right c1 (neg_nonneg.2 lx), mul_le_mul_of_nonneg_left xx hL0]
  have t2 : G * Real.log y ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_right c2 (neg_nonneg.2 ly), mul_le_mul_of_nonneg_left xy hM0]
  have t3 : -((F + G) * Real.log (1 - x - y)) ≤ L + M := by
    nlinarith [mul_le_mul_of_nonneg_right c3 (neg_nonneg.2 lz),
      mul_le_mul_of_nonneg_left xz (add_nonneg hL0 hM0)]
  have r1 : F * (w.1 - S.κ * (Real.log x - Real.log (1 - x - y))) ≤
      (A + L * (1 + h)) * |S.C| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul gc (l1.trans (le_abs_self _)) (abs_nonneg _)
      ((abs_nonneg F).trans gc)
  have r2 : G * (w.2 - (Real.log y - S.κ * Real.log (1 - x - y))) ≤
      (B + M * (1 + h)) * |S.C| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul gm (l2.trans (le_abs_self _)) (abs_nonneg _)
      ((abs_nonneg G).trans gm)
  have k1 := mul_le_mul_of_nonneg_left t1 hκ
  have k3 := mul_le_mul_of_nonneg_left t3 hκ
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hCa : 0 ≤ |S.C| := abs_nonneg _
  have e : F * w.1 + G * w.2 ≤ S.κ * L + M + S.κ * (L + M) +
      ((A + L * (1 + h)) * |S.C| + (B + M * (1 + h)) * |S.C|) := by
    linarith
  refine e.trans ?_
  have q1 : 0 ≤ (S.κ * L + M + S.κ * (L + M)) * h := by positivity
  have q2 : 0 ≤ |S.C| * (A + B) * h := by positivity
  linarith

private theorem reaction_h {p : Params} (S : Entropy p) {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    (hf : ReactionHypotheses fc fm fh) : ∃ C : ℝ, ∀ (w : ℝ × ℝ) (z : ℝ),
      fh (S.U1 w, S.U2 w, sp z) * z ≤ C * (1 + sp z ^ 2) := by
  obtain ⟨L, hL0, hL⟩ := b_lip hf.lipschitz_h
  set A : ℝ := |fh (0, 0, 0)|
  refine ⟨A + 2 * L, fun w z => ?_⟩
  have hx := S.U1_pos w
  have hy := S.U2_pos w
  have hs := S.sum_lt w
  generalize S.U1 w = x at *
  generalize S.U2 w = y at *
  have hp := sp_pos z
  have hA : 0 ≤ A := abs_nonneg _
  have hv : (x, y, sp z) ∈ closedState := ⟨hx.le, hy.le, by simpa using hs.le, hp.le⟩
  have hv0 : (x, y, (0 : ℝ)) ∈ closedState := ⟨hx.le, hy.le, by simpa using hs.le, le_rfl⟩
  have g := b_growth hL hv
  have c1 : -(L * sp z) ≤ fh (x, y, sp z) := by
    have h1 := hL _ hv _ hv0 (sp z) (by simpa using hp.le) (by simpa using hp.le)
      (by simp [abs_of_pos hp])
    have h2 := hf.fh_nonneg _ hv0 rfl
    have := (abs_le.1 h1).1
    linarith
  generalize fh (x, y, sp z) = F at *
  have e1 := b_le_sp z
  have e2 := b_sp_le_exp z
  have e3 := b_neg_mul_exp z
  generalize sp z = q at *
  rcases le_total 0 z with hz | hz
  · have h1 : F * z ≤ (A + L * (1 + q)) * q :=
      (mul_le_mul_of_nonneg_right ((le_abs_self F).trans g) hz).trans
        (mul_le_mul_of_nonneg_left e1 (by positivity))
    have h2 : q ≤ 1 + q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
    have h3 := mul_le_mul_of_nonneg_left h2 hA
    have h4 := mul_le_mul_of_nonneg_left h2 hL0
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right c1 (neg_nonneg.2 hz)
    have h2 : -z * q ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left e2 (neg_nonneg.2 hz)]
    have h3 := mul_le_mul_of_nonneg_left h2 hL0
    have h4 : 0 ≤ (A + 2 * L) * q ^ 2 := by positivity
    nlinarith

end

/-! ### Zeros of coercive weakly continuous forms -/

section

/-- Zeros of a coercive weakly continuous form on a finite-dimensional subspace. -/
private theorem d1_galerkin {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (a : X → X →L[ℝ] ℝ)
    (hcont : ∀ (x : ℕ → X) (x0 : X),
      (∀ y, Tendsto (fun n => inner ℝ (x n) y) atTop (𝓝 (inner ℝ x0 y))) →
        ∀ v, Tendsto (fun n => a (x n) v) atTop (𝓝 (a x0 v)))
    (V : Submodule ℝ X) [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R)
    (hco : ∀ x ∈ V, ‖x‖ = R → 0 < a x x) :
    ∃ x ∈ V, ‖x‖ ≤ R ∧ ∀ v ∈ V, a x v = 0 := by
  classical
  let B := stdOrthonormalBasis ℝ V
  let F : V → V := fun x => ∑ i, a (x : X) (B i : X) • B i
  have hF (x v : V) : inner ℝ (F x) v = a (x : X) (v : X) := by
    have hv : (v : X) = ∑ i, inner ℝ (B i) v • (B i : X) := by
      have := congrArg (fun z : V => (z : X)) (B.sum_repr' v)
      simpa using this.symm
    rw [hv, map_sum]
    simp only [F, sum_inner, real_inner_smul_left, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.fun_smul ?_ continuous_const
    refine continuous_iff_seqContinuous.2 fun x x0 hx => ?_
    refine hcont (fun n => (x n : X)) x0 (fun y => ?_) _
    exact ((continuous_subtype_val.tendsto x0).comp hx).inner tendsto_const_nhds
  by_cases hz : ∃ x : V, ‖x‖ ≤ R ∧ F x = 0
  · obtain ⟨x, hx, h0⟩ := hz
    refine ⟨x, x.2, hx, fun v hv => ?_⟩
    rw [← hF x ⟨v, hv⟩, h0, inner_zero_left]
  · push Not at hz
    exfalso
    have hne : ∀ x ∈ Metric.closedBall (0 : V) R, F x ≠ 0 := fun x hx =>
      hz x (by simpa using hx)
    obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
      (isCompact_closedBall (0 : V) R) (convex_closedBall (0 : V) R)
      ⟨0, by simpa using hR.le⟩ (f := fun x => -((R / ‖F x‖) • F x))
      (by
        refine ContinuousOn.neg (ContinuousOn.smul (ContinuousOn.div continuousOn_const
          hFc.norm.continuousOn fun x hx => norm_ne_zero_iff.2 (hne x hx)) hFc.continuousOn))
      (by
        intro x hx
        have h1 : 0 < ‖F x‖ := norm_pos_iff.2 (hne x hx)
        have : ‖(R / ‖F x‖) • F x‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        rw [mem_closedBall_zero_iff, norm_neg, this])
    have h1 : 0 < ‖F x‖ := norm_pos_iff.2 (hne x hx)
    have hn : ‖x‖ = R := by
      rw [← hfix, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h2 := hco x x.2 (by simpa using hn)
    rw [← hF x x] at h2
    have h3 : inner ℝ (F x) x = -(R * ‖F x‖) := by
      conv_lhs => rw [← hfix]
      rw [inner_neg_right, real_inner_smul_right, hfix, real_inner_self_eq_norm_sq]
      field_simp
    have := mul_pos hR h1
    linarith

private theorem exists_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (a : X → X →L[ℝ] ℝ) (D : Submodule ℝ X)
    (hD : Dense (D : Set X))
    (hcont : ∀ (x : ℕ → X) (x0 : X),
      (∀ y, Tendsto (fun n => inner ℝ (x n) y) atTop (𝓝 (inner ℝ x0 y))) →
        ∀ v, Tendsto (fun n => a (x n) v) atTop (𝓝 (a x0 v)))
    {ε C : ℝ} (hε : 0 < ε) (hco : ∀ x ∈ D, ε * ‖x‖ ^ 2 - C ≤ a x x) :
    ∃ x, ∀ v, a x v = 0 := by
  classical
  set R : ℝ := Real.sqrt (|C| / ε + 1) with hRdef
  have hR0 : 0 < |C| / ε + 1 := by positivity
  have hR : 0 < R := Real.sqrt_pos.2 hR0
  have hR2 : ε * R ^ 2 = |C| + ε := by
    rw [hRdef, Real.sq_sqrt hR0.le]
    field_simp
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq D
  let V : ℕ → Submodule ℝ X := fun n => Submodule.span ℝ ((fun k => (d k : X)) '' Set.Iio n)
  have hVD (n : ℕ) : V n ≤ D := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, -, rfl⟩
    exact (d k).2
  have hfd (n : ℕ) : FiniteDimensional ℝ (V n) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)
  have hex (n : ℕ) : ∃ x ∈ V n, ‖x‖ ≤ R ∧ ∀ v ∈ V n, a x v = 0 := by
    have := hfd n
    refine d1_galerkin a hcont (V n) hR fun x hx hxR => ?_
    have h := hco x (hVD n hx)
    rw [hxR, hR2] at h
    have := le_abs_self C
    linarith
  choose x hxV hxR hx0 using hex
  have hb (n : ℕ) : ‖R⁻¹ • x n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
    exact (div_le_one hR).2 (hxR n)
  obtain ⟨φ, hφ, z, -, hlim⟩ :=
    WeakSequentialCompactness.exists_subseq_tendsto_inner
      (𝕜 := ℝ) (fun n => R⁻¹ • x n) hb
  have hw (y : X) : Tendsto (fun j => inner ℝ (x (φ j)) y) atTop (𝓝 (inner ℝ (R • z) y)) := by
    simpa [real_inner_smul_left, ← mul_assoc, hR.ne'] using (hlim y).const_mul R
  have hda (k : ℕ) : a (R • z) (d k) = 0 := by
    refine tendsto_nhds_unique (hcont _ _ hw (d k)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with j hj
    exact (hx0 (φ j) _ (Submodule.subset_span ⟨k, hj.trans_le (hφ.id_le j), rfl⟩)).symm
  have hD0 (v : D) : a (R • z) v = 0 := by
    have : (fun v : D => a (R • z) v) = fun _ => 0 :=
      hd.equalizer ((a (R • z)).continuous.comp continuous_subtype_val) continuous_const
        (funext hda)
    exact congrFun this v
  refine ⟨R • z, fun v => ?_⟩
  have := Continuous.ext_on hD (a (R • z)).continuous (g := fun _ => (0 : ℝ)) continuous_const
    fun v hv => hD0 ⟨v, hv⟩
  exact congrFun this v

end

/-! ### Chain rule in `H¹(Ω)` -/

section

open Metric ContinuousLinearMap
open scoped Convolution

/-- Continuous functions are square integrable on bounded sets. -/
private theorem c1_cont_memLp {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω) {f : E N → ℝ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E N) R).bddAbove_image hf.norm.continuousOn
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E N) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine MemLp.mono_measure (Measure.restrict_mono hR le_rfl) ?_
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
  exact hM ⟨x, hx, rfl⟩

/-- Pairings with functions tending to zero in `L²` tend to zero. -/
private theorem c1_pair {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℕ → α → ℝ} {g : α → ℝ}
    (hq : ∀ m, MemLp (q m) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun m => eLpNorm (q m) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, |q m x| * |g x| ∂μ) atTop (𝓝 0) := by
  have hle : ∀ m, ∫ x, |q m x| * |g x| ∂μ ≤ (eLpNorm (q m) 2 μ).toReal * ‖hg.abs.toLp _‖ := by
    intro m
    have e : ∫ x, |q m x| * |g x| ∂μ = inner ℝ ((hq m).abs.toLp _) (hg.abs.toLp _) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hq m).abs.coeFn_toLp, hg.abs.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp [mul_comm]
    rw [e]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [Lp.norm_toLp (|q m|)]
    congr 2
    exact eLpNorm_norm (q m) (hq m).aestronglyMeasurable
  refine squeeze_zero (fun m => integral_nonneg fun x => by positivity) hle ?_
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa using h0.mul_const ‖hg.abs.toLp _‖

/-- Integration by parts for a smooth composition. -/
private theorem c1_ibp {N : ℕ} {Ω : Set (E N)} {a b φ : E N → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hφ : IsTestFunctionOn Ω φ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (i : Fin N) :
    ∫ x in Ω, F (a x, b x) * partialDeriv i φ x =
      -∫ x in Ω, fderiv ℝ F (a x, b x) (partialDeriv i a x, partialDeriv i b x) * φ x := by
  have had : Differentiable ℝ a := ha.differentiable (by simp)
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  let v : E N := EuclideanSpace.single i 1
  let f : E N → ℝ := fun x => F (a x, b x)
  have hf : ∀ x, HasFDerivAt f ((fderiv ℝ F (a x, b x)).comp
      ((fderiv ℝ a x).prod (fderiv ℝ b x))) x := fun x =>
    (hFd (a x, b x)).hasFDerivAt.comp x ((had x).hasFDerivAt.prodMk (hbd x).hasFDerivAt)
  have hfv : ∀ x, fderiv ℝ f x v =
      fderiv ℝ F (a x, b x) (partialDeriv i a x, partialDeriv i b x) := fun x => by
    rw [(hf x).fderiv]
    rfl
  have cf : Continuous f := hF.continuous.comp (ha.continuous.prodMk hb.continuous)
  have cp : ∀ {g : E N → ℝ}, ContDiff ℝ ∞ g → Continuous (partialDeriv i g) := fun hg =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have cfv : Continuous (fun x => fderiv ℝ f x v) := by
    simp only [hfv]
    exact ((hF.continuous_fderiv (by simp)).comp (ha.continuous.prodMk hb.continuous)).clm_apply
      ((cp ha).prodMk (cp hb))
  have hz : ∀ f : E N → ℝ, (∀ x, x ∉ tsupport φ → f x = 0) → ∫ x in Ω, f x = ∫ x, f x :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hf x fun hx' => hx (hφ.2.2 hx')
  rw [hz _ (fun x hx => by simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hx]),
    hz _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])]
  simp only [← hfv]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cfv.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((cf.mul (cp hφ.1)).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ _).mul_left)
    ((cf.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => (hf x).differentiableAt) (fun x _ => hφd x)

/-- The derivative of a mollification is the mollification of the weak derivative wherever the
translated kernel is supported in the domain. -/
private theorem c1_moll_partial {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) {w D K : E N → ℝ}
    (hw : MemLp w 2 (volume.restrict Ω)) {i : Fin N} (hD : IsWeakPartialDerivOn Ω i w D)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (x : E N)
    (hx : tsupport (fun y => K (x - y)) ⊆ Ω) :
    partialDeriv i (Ω.indicator w ⋆[lsmul ℝ ℝ] K) x = (Ω.indicator D ⋆[lsmul ℝ ℝ] K) x := by
  let v : E N := EuclideanSpace.single i (1 : ℝ)
  have hS := hΩo.measurableSet
  have hφ : IsTestFunctionOn Ω (fun y => K (x - y)) :=
    ⟨hK.comp (contDiff_const.sub contDiff_id), hKc.comp_homeomorph (Homeomorph.subLeft x), hx⟩
  have hd (y : E N) : partialDeriv i (fun y => K (x - y)) y = -fderiv ℝ K (x - y) v := by
    have hs : HasFDerivAt (fun z : E N => x - z) (-(ContinuousLinearMap.id ℝ (E N))) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    change fderiv ℝ (K ∘ (x - ·)) y v = _
    rw [((hK.differentiable (by simp) _).hasFDerivAt.comp y hs).fderiv]
    simp
  have h := hD _ hφ
  simp only [hd, mul_neg, integral_neg, neg_inj] at h
  have hW : LocallyIntegrable (Ω.indicator w) volume :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hw).locallyIntegrable (by norm_num)
  have hconv (f B : E N → ℝ) : ∫ y, Ω.indicator f y * B y = ∫ y in Ω, f y * B y := by
    rw [← integral_indicator hS]
    congr 1
    funext y
    by_cases hy : y ∈ Ω <;> simp [hy]
  rw [partialDeriv, (hKc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hW
    (hK.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hW (hKc.fderiv ℝ)
    (hK.continuous_fderiv (by simp)), convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul]
  rw [hconv _ (fun y => fderiv ℝ K (x - y) v), hconv _ (fun y => K (x - y))]
  exact h

private theorem c1_lip {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ w, ‖fderiv ℝ F w‖ ≤ B)
    (a b c d : ℝ) : |F (a, b) - F (c, d)| ≤ B * (|a - c| + |b - d|) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun x _ => hF.differentiable (by simp) x) (fun x _ => hB x) convex_univ
    (mem_univ (c, d)) (mem_univ (a, b))
  refine (by simpa using h : |F (a, b) - F (c, d)| ≤ B * _).trans ?_
  gcongr
  simp

private theorem c1_dbound {F : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ w, ‖fderiv ℝ F w‖ ≤ B) (w : ℝ × ℝ)
    (a b : ℝ) :
    |fderiv ℝ F w (a, b)| ≤ B * (|a| + |b|) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h := (fderiv ℝ F w).le_opNorm (a, b)
  rw [Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul (hB w) ?_ (norm_nonneg _) hB0)
  simp [Prod.norm_def]

/-- Mollified approximations on a neighbourhood of a compact set. -/
private theorem c1_approx {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) {S : Set (E N)}
    (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) : ∃ K : ℕ → E N → ℝ, (∀ m, ContDiff ℝ ∞ (K m)) ∧
      (∀ m, HasCompactSupport (K m)) ∧ (∀ m, ∀ x ∈ S, tsupport (fun y => K m (x - y)) ⊆ Ω) ∧
      ∀ w : E N → ℝ, MemLp w 2 (volume.restrict Ω) →
        Tendsto (fun m => eLpNorm (fun x => (Ω.indicator w ⋆[lsmul ℝ ℝ] K m) x - w x) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
    MathlibExt.Analysis.PDE.WeakMollification.unit_mass_in_ball (0 : E N) one_pos
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hΩo hSΩ
  let t : ℕ → ℝ := fun m => min δ (((m : ℝ) + 2)⁻¹)
  have ht0 : ∀ m, 0 < t m := fun m => lt_min hδ (by positivity)
  have htl : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall ht0⟩
    refine squeeze_zero (fun m => (ht0 m).le) (fun m => min_le_right _ _) ?_
    exact (MathlibExt.Analysis.PDE.WeakMollification.scale_sequence.2).mono_right
      nhdsWithin_le_nhds
  refine ⟨fun m => MathlibExt.Analysis.PDE.WeakMollification.inward_kernel ψ (t m),
    fun m => (MathlibExt.Analysis.PDE.WeakMollification.inward_kernel_properties h1 h2 h3 h4
      (ht0 m)).1,
    fun m => (MathlibExt.Analysis.PDE.WeakMollification.inward_kernel_properties h1 h2 h3 h4
      (ht0 m)).2.1, ?_, ?_⟩
  · intro m x hx
    refine MathlibExt.Analysis.PDE.WeakMollification.inward_kernel_supported (ht0 m)
      (fun w hw => hsub ?_) h5
    refine mem_cthickening_of_dist_le _ x _ _ hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 m)]
    have hw' : ‖w‖ < 1 := by simpa using hw
    have := min_le_left δ (((m : ℝ) + 2)⁻¹)
    calc t m * ‖w‖ ≤ t m * 1 := mul_le_mul_of_nonneg_left hw'.le (ht0 m).le
      _ ≤ δ := (mul_one _).trans_le this
  · intro w hw
    have hV := (memLp_indicator_iff_restrict hΩo.measurableSet.nullMeasurableSet).2 hw
    have h := (MathlibExt.Analysis.PDE.WeakMollification.smooth_tendsto (by norm_num)
      (by norm_num) hV h1 h2 h3 h4 h5).comp htl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun m => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure (μ := volume)
      (ν := volume.restrict Ω) _ Measure.restrict_le_self)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    simp [hx]

private theorem chain_rule {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {v1 v2 : E N → ℝ} {D1 D2 : Fin N → E N → ℝ} (h1 : IsH1 Ω v1 D1) (h2 : IsH1 Ω v2 D2)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ w, ‖fderiv ℝ F w‖ ≤ B) :
    IsH1 Ω (fun x => F (v1 x, v2 x)) (fun i x => fderiv ℝ F (v1 x, v2 x) (D1 i x, D2 i x)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hcd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hFm : ∀ {a b : E N → ℝ}, MemLp a 2 (volume.restrict Ω) → MemLp b 2 (volume.restrict Ω) →
      MemLp (fun x => F (a x, b x)) 2 (volume.restrict Ω) := by
    intro a b ha hb
    refine ((memLp_const |F (0, 0)|).add ((ha.abs.add hb.abs).const_mul B)).mono'
      (hF.continuous.comp_aestronglyMeasurable
        (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable))
      (.of_forall fun x => ?_)
    have h := c1_lip hF hB (a x) (b x) 0 0
    have h' := abs_sub_abs_le_abs_sub (F (a x, b x)) (F (0, 0))
    simp only [sub_zero] at h
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply]
    linarith
  have hDm : ∀ {a b c d : E N → ℝ}, MemLp a 2 (volume.restrict Ω) → MemLp b 2 (volume.restrict Ω) →
      AEStronglyMeasurable c (volume.restrict Ω) → AEStronglyMeasurable d (volume.restrict Ω) →
      MemLp (fun x => fderiv ℝ F (c x, d x) (a x, b x)) 2 (volume.restrict Ω) := by
    intro a b c d ha hb hc hd
    refine ((ha.abs.add hb.abs).const_mul B).mono' ?_ (.of_forall fun x => c1_dbound hB _ _ _)
    have hq : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ F q.1 q.2) :=
      (hcd.comp continuous_fst).clm_apply continuous_snd
    exact hq.comp_aestronglyMeasurable ((hc.prodMk hd).prodMk
      (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable))
  refine ⟨hFm h1.1 h2.1, fun i => ⟨hDm (h1.2 i).1 (h2.2 i).1 h1.1.aestronglyMeasurable
    h2.1.aestronglyMeasurable, fun φ hφ => ?_⟩⟩
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := c1_approx hΩo hφ.2.1.isCompact hφ.2.2
  have hsm : ∀ {w : E N → ℝ}, MemLp w 2 (volume.restrict Ω) → ∀ m,
      ContDiff ℝ ∞ (Ω.indicator w ⋆[lsmul ℝ ℝ] K m) := fun {w} hw m =>
    (hK2 m).contDiff_convolution_right _ (((memLp_indicator_iff_restrict
      hΩo.measurableSet.nullMeasurableSet).2 hw).locallyIntegrable (by norm_num)) (hK1 m)
  have hml : ∀ {w : E N → ℝ}, MemLp w 2 (volume.restrict Ω) → ∀ m,
      MemLp (Ω.indicator w ⋆[lsmul ℝ ℝ] K m) 2 (volume.restrict Ω) := fun hw m =>
    c1_cont_memLp hΩb (hsm hw m).continuous
  -- pass to a subsequence converging almost everywhere
  have hsub : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun m => (Ω.indicator v1 ⋆[lsmul ℝ ℝ] K (s m)) x) atTop (𝓝 (v1 x)) ∧
      Tendsto (fun m => (Ω.indicator v2 ⋆[lsmul ℝ ℝ] K (s m)) x) atTop (𝓝 (v2 x)) := by
    have t1 := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (hK4 v1 h1.1)
    obtain ⟨s1, hs1, ha1⟩ := t1.exists_seq_tendsto_ae
    have t2 := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      ((hK4 v2 h2.1).comp hs1.tendsto_atTop)
    obtain ⟨s2, hs2, ha2⟩ := t2.exists_seq_tendsto_ae
    refine ⟨s1 ∘ s2, hs1.comp hs2, ?_⟩
    filter_upwards [ha1, ha2] with x hx1 hx2
    exact ⟨hx1.comp hs2.tendsto_atTop, hx2⟩
  obtain ⟨s, hs, hae⟩ := hsub
  let a : ℕ → E N → ℝ := fun m => Ω.indicator v1 ⋆[lsmul ℝ ℝ] K (s m)
  let b : ℕ → E N → ℝ := fun m => Ω.indicator v2 ⋆[lsmul ℝ ℝ] K (s m)
  let c : ℕ → E N → ℝ := fun m => Ω.indicator (D1 i) ⋆[lsmul ℝ ℝ] K (s m)
  let d : ℕ → E N → ℝ := fun m => Ω.indicator (D2 i) ⋆[lsmul ℝ ℝ] K (s m)
  have ha : ∀ m, MemLp (a m) 2 (volume.restrict Ω) := fun m => hml h1.1 _
  have hb : ∀ m, MemLp (b m) 2 (volume.restrict Ω) := fun m => hml h2.1 _
  have hc : ∀ m, MemLp (c m) 2 (volume.restrict Ω) := fun m => hml (h1.2 i).1 _
  have hd : ∀ m, MemLp (d m) 2 (volume.restrict Ω) := fun m => hml (h2.2 i).1 _
  have hφm : MemLp φ 2 (volume.restrict Ω) := c1_cont_memLp hΩb hφ.1.continuous
  have hpm : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) := c1_cont_memLp hΩb
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hlim : ∀ {w g : E N → ℝ} (_ : MemLp w 2 (volume.restrict Ω))
      (_ : MemLp g 2 (volume.restrict Ω)), Tendsto (fun m => ∫ x in Ω,
        |(Ω.indicator w ⋆[lsmul ℝ ℝ] K (s m)) x - w x| * |g x|) atTop (𝓝 0) := fun hw hg =>
    c1_pair (fun m => (hml hw _).sub hw) hg ((hK4 _ hw).comp hs.tendsto_atTop)
  have hint : ∀ {w g : E N → ℝ} (_ : MemLp w 2 (volume.restrict Ω))
      (_ : MemLp g 2 (volume.restrict Ω)) (m : ℕ), Integrable (fun x =>
        |(Ω.indicator w ⋆[lsmul ℝ ℝ] K (s m)) x - w x| * |g x|) (volume.restrict Ω) :=
    fun hw hg m => ((hml hw _).sub hw).abs.integrable_mul hg.abs
  -- the smooth identity
  have hid : ∀ m, ∫ x in Ω, F (a m x, b m x) * partialDeriv i φ x =
      -∫ x in Ω, fderiv ℝ F (a m x, b m x) (c m x, d m x) * φ x := by
    intro m
    rw [c1_ibp (hsm h1.1 _) (hsm h2.1 _) hφ hF i]
    congr 1
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · simp only [a, b, c, d]
      rw [c1_moll_partial hΩo h1.1 (h1.2 i).2 (hK1 _) (hK2 _) x (hK3 _ x hx),
        c1_moll_partial hΩo h2.1 (h2.2 i).2 (hK1 _) (hK2 _) x (hK3 _ x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- limit of the left-hand side
  have hL : Tendsto (fun m => ∫ x in Ω, F (a m x, b m x) * partialDeriv i φ x) atTop
      (𝓝 (∫ x in Ω, F (v1 x, v2 x) * partialDeriv i φ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m => B * (∫ x in Ω, |a m x - v1 x| * |partialDeriv i φ x|) +
      B * ∫ x in Ω, |b m x - v2 x| * |partialDeriv i φ x|) (fun _ => norm_nonneg _) (fun m => ?_)
      (by simpa using ((hlim h1.1 hpm).const_mul B).add ((hlim h2.1 hpm).const_mul B))
    have i1 : Integrable (fun x => F (a m x, b m x) * partialDeriv i φ x) (volume.restrict Ω) :=
      (hFm (ha m) (hb m)).integrable_mul hpm
    have i2 : Integrable (fun x => F (v1 x, v2 x) * partialDeriv i φ x) (volume.restrict Ω) :=
      (hFm h1.1 h2.1).integrable_mul hpm
    rw [← integral_sub i1 i2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint h1.1 hpm m).const_mul B) ((hint h2.1 hpm m).const_mul B)]
    refine norm_integral_le_of_norm_le (((hint h1.1 hpm m).const_mul B).add
      ((hint h2.1 hpm m).const_mul B)) (.of_forall fun x => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    calc _ ≤ (B * (|a m x - v1 x| + |b m x - v2 x|)) * |partialDeriv i φ x| := by
          gcongr
          exact c1_lip hF hB _ _ _ _
      _ = _ := by simp only [a, b]; ring
  -- limit of the right-hand side
  have hR1 : Tendsto (fun m => ∫ x in Ω, fderiv ℝ F (a m x, b m x) (c m x - D1 i x, d m x - D2 i x)
      * φ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => B * (∫ x in Ω, |c m x - D1 i x| * |φ x|) +
      B * ∫ x in Ω, |d m x - D2 i x| * |φ x|) (fun m => ?_)
      (by simpa using ((hlim (h1.2 i).1 hφm).const_mul B).add ((hlim (h2.2 i).1 hφm).const_mul B))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint (h1.2 i).1 hφm m).const_mul B) ((hint (h2.2 i).1 hφm m).const_mul B)]
    refine norm_integral_le_of_norm_le (((hint (h1.2 i).1 hφm m).const_mul B).add
      ((hint (h2.2 i).1 hφm m).const_mul B)) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (B * (|c m x - D1 i x| + |d m x - D2 i x|)) * |φ x| := by
          gcongr
          exact c1_dbound hB _ _ _
      _ = _ := by simp only [c, d]; ring
  have hR2 : Tendsto (fun m => ∫ x in Ω, fderiv ℝ F (a m x, b m x) (D1 i x, D2 i x) * φ x) atTop
      (𝓝 (∫ x in Ω, fderiv ℝ F (v1 x, v2 x) (D1 i x, D2 i x) * φ x)) := by
    have hbd : Integrable (fun x => B * (|D1 i x| + |D2 i x|) * |φ x|) (volume.restrict Ω) :=
      (((h1.2 i).1.abs.add (h2.2 i).1.abs).const_mul B).integrable_mul hφm.abs
    refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hbd (fun m => ?_) ?_
    · exact ((hDm (h1.2 i).1 (h2.2 i).1 (ha m).aestronglyMeasurable
        (hb m).aestronglyMeasurable).integrable_mul hφm).1
    · refine .of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      exact c1_dbound hB _ _ _
    · filter_upwards [hae] with x hx
      have ht : Tendsto (fun m => fderiv ℝ F (a m x, b m x)) atTop
          (𝓝 (fderiv ℝ F (v1 x, v2 x))) :=
        (hcd.tendsto (v1 x, v2 x)).comp (hx.1.prodMk_nhds hx.2)
      exact ((((ContinuousLinearMap.apply ℝ ℝ (D1 i x, D2 i x)).continuous.tendsto _).comp
        ht).mul_const _)
  have hR : Tendsto (fun m => ∫ x in Ω, fderiv ℝ F (a m x, b m x) (c m x, d m x) * φ x) atTop
      (𝓝 (∫ x in Ω, fderiv ℝ F (v1 x, v2 x) (D1 i x, D2 i x) * φ x)) := by
    have h := hR1.add hR2
    rw [zero_add] at h
    refine h.congr fun m => ?_
    have i1 : Integrable (fun x => fderiv ℝ F (a m x, b m x) (c m x - D1 i x, d m x - D2 i x) *
        φ x) (volume.restrict Ω) :=
      (hDm ((hc m).sub (h1.2 i).1) ((hd m).sub (h2.2 i).1) (ha m).aestronglyMeasurable
        (hb m).aestronglyMeasurable).integrable_mul hφm
    have i2 : Integrable (fun x => fderiv ℝ F (a m x, b m x) (D1 i x, D2 i x) * φ x)
        (volume.restrict Ω) :=
      (hDm (h1.2 i).1 (h2.2 i).1 (ha m).aestronglyMeasurable
        (hb m).aestronglyMeasurable).integrable_mul hφm
    rw [← integral_add i1 i2]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have e : ((c m x, d m x) : ℝ × ℝ) = (c m x - D1 i x, d m x - D2 i x) + (D1 i x, D2 i x) := by
      simp
    simp only
    rw [e, map_add, add_mul]
  exact tendsto_nhds_unique hL (hR.neg.congr fun m => (hid m).symm)

end

/-! ### Linear structure, separability and density -/

section

/-- Test functions are square integrable. -/
private theorem c3_test_memLp {N : ℕ} {Ω : Set (E N)} {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ) :
    MemLp φ 2 (volume.restrict Ω) :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).restrict Ω

private theorem c3_partial_cont {N : ℕ} {Ω : Set (E N)} {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ)
    (i : Fin N) : Continuous (partialDeriv i φ) :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem c3_partial_memLp {N : ℕ} {Ω : Set (E N)} {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ)
    (i : Fin N) : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
  ((c3_partial_cont h i).memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)).restrict Ω

private theorem c3_weak_congr {N : ℕ} {Ω : Set (E N)} {i : Fin N} {u v g k : E N → ℝ}
    (h : IsWeakPartialDerivOn Ω i u g) (h1 : u =ᵐ[volume.restrict Ω] v)
    (h2 : g =ᵐ[volume.restrict Ω] k) : IsWeakPartialDerivOn Ω i v k := by
  intro φ hφ
  have e1 : ∫ x in Ω, v x * partialDeriv i φ x = ∫ x in Ω, u x * partialDeriv i φ x := by
    apply integral_congr_ae
    filter_upwards [h1] with x hx
    rw [hx]
  have e2 : ∫ x in Ω, k x * φ x = ∫ x in Ω, g x * φ x := by
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    rw [hx]
  rw [e1, e2]
  exact h φ hφ

private theorem c3_smul {N : ℕ} {Ω : Set (E N)} {v : E N → ℝ} {D : Fin N → E N → ℝ} (h : IsH1 Ω v D)
    (r : ℝ) : IsH1 Ω (fun x => r * v x) (fun i x => r * D i x) := by
  refine ⟨h.1.const_mul r, fun i => ⟨(h.2 i).1.const_mul r, fun φ hφ => ?_⟩⟩
  simp only [mul_assoc, integral_const_mul]
  rw [(h.2 i).2 φ hφ, mul_neg]

private theorem c3_add {N : ℕ} {Ω : Set (E N)} {v1 v2 : E N → ℝ}
    {D1 D2 : Fin N → E N → ℝ} (h1 : IsH1 Ω v1 D1) (h2 : IsH1 Ω v2 D2) :
    IsH1 Ω (fun x => v1 x + v2 x) (fun i x => D1 i x + D2 i x) := by
  refine ⟨h1.1.add h2.1, fun i => ⟨(h1.2 i).1.add (h2.2 i).1, fun φ hφ => ?_⟩⟩
  have hp := c3_partial_memLp hφ i
  have ht := c3_test_memLp hφ
  have i1 : Integrable (fun x => v1 x * partialDeriv i φ x) (volume.restrict Ω) :=
    h1.1.integrable_mul hp
  have i2 : Integrable (fun x => v2 x * partialDeriv i φ x) (volume.restrict Ω) :=
    h2.1.integrable_mul hp
  have i3 : Integrable (fun x => D1 i x * φ x) (volume.restrict Ω) :=
    (h1.2 i).1.integrable_mul ht
  have i4 : Integrable (fun x => D2 i x * φ x) (volume.restrict Ω) :=
    (h2.2 i).1.integrable_mul ht
  simp only [add_mul]
  rw [integral_add i1 i2, integral_add i3 i4,
    (h1.2 i).2 φ hφ, (h2.2 i).2 φ hφ]
  ring

private theorem c3_zero {N : ℕ} (Ω : Set (E N)) : IsH1 Ω (fun _ => 0) (fun _ _ => 0) :=
  ⟨MemLp.zero', fun _ => ⟨MemLp.zero', fun φ _ => by simp⟩⟩

private theorem c3_int_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

private theorem c3_toLp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) (g : Lp ℝ 2 μ) (hg : MemLp (fun x => f x - g x) 2 μ) :
    hg.toLp _ = hf.toLp f - g := by
  apply Lp.ext
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) g] with x h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2]

private theorem c3_test_isH1 {N : ℕ} {Ω : Set (E N)} {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ) :
    IsH1 Ω φ (fun i => partialDeriv i φ) := by
  refine ⟨c3_test_memLp h, fun i => ⟨c3_partial_memLp h i, fun ψ hψ => ?_⟩⟩
  have hφd : Differentiable ℝ φ := h.1.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hz : ∀ f : E N → ℝ, (∀ x, x ∉ tsupport ψ → f x = 0) → ∫ x in Ω, f x = ∫ x, f x :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hf x fun hx' => hx (hψ.2.2 hx')
  rw [hz _ (fun x hx => by simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hx]),
    hz _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])]
  have hp := (c3_partial_cont h i)
  have hq := (c3_partial_cont hψ i)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hp.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((h.1.continuous.mul hq).integrable_of_hasCompactSupport h.2.1.mul_right)
    ((h.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_right)
    (fun x _ => hφd x) (fun x _ => hψd x)

private theorem isH1_comb {N n : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) {e : ℕ → E N → ℝ}
    {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k)) (c : Fin n → Fin 3 → ℝ) (k : Fin 3) :
    IsH1 Ω (comb e c k) (fun i => comb (fun m => De m i) c k) := by
  classical
  have _ := hΩo
  have key : ∀ s : Finset (Fin n), IsH1 Ω (fun x => ∑ i ∈ s, c i k * e i x)
      (fun j x => ∑ i ∈ s, c i k * De i j x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using c3_zero Ω
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact c3_add (c3_smul (he a) (c a k)) ih
  exact key Finset.univ

private theorem isH1_sub {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) {v1 v2 : E N → ℝ}
    {D1 D2 : Fin N → E N → ℝ} (h1 : IsH1 Ω v1 D1) (h2 : IsH1 Ω v2 D2) :
    IsH1 Ω (fun x => v1 x - v2 x) (fun i x => D1 i x - D2 i x) := by
  have _ := hΩo
  have h := c3_add h1 (c3_smul h2 (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

private theorem exists_denseFam {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ), DenseFam Ω e De ∧ (∀ k, Measurable (e k)) ∧
      ∀ k i, Measurable (De k i) := by
  have _ := hΩo
  have _ := hΩb
  let μ : Measure (E N) := volume.restrict Ω
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let X := Lp ℝ 2 μ × (Fin N → Lp ℝ 2 μ)
  let S : Set X := {p | ∀ i, IsWeakPartialDerivOn Ω i p.1 (p.2 i)}
  have hS0 : (0 : X) ∈ S := by
    intro i
    refine c3_weak_congr (((c3_zero Ω).2 i).2) ?_ ?_
    · exact (Lp.coeFn_zero ℝ 2 μ).symm
    · exact (Lp.coeFn_zero ℝ 2 μ).symm
  have : Nonempty S := ⟨⟨0, hS0⟩⟩
  have : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq S
  refine ⟨fun k => (s k).1.1, fun k i => (s k).1.2 i, ⟨fun k => ?_, ?_⟩, fun k => ?_, fun k i => ?_⟩
  · exact ⟨Lp.memLp _, fun i => ⟨Lp.memLp _, (s k).2 i⟩⟩
  · intro φ Dφ h ε hε
    let P : X := (h.1.toLp φ, fun i => (h.2 i).1.toLp (Dφ i))
    have hP : P ∈ S := fun i => c3_weak_congr (h.2 i).2 h.1.coeFn_toLp.symm
      (h.2 i).1.coeFn_toLp.symm
    let δ : ℝ := min 1 (ε / (2 * (N + 1)))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨k, hk⟩ := hs.exists_dist_lt ⟨P, hP⟩ hδ
    refine ⟨k, ?_⟩
    have hk' : dist P (s k).1 < δ := hk
    have h1 : dist P.1 (s k).1.1 < δ := (le_max_left _ _).trans_lt hk'
    have h2 : ∀ i, dist (P.2 i) ((s k).1.2 i) < δ := fun i =>
      (dist_le_pi_dist _ _ i).trans_lt ((le_max_right _ _).trans_lt hk')
    have hint : ∀ {f : E N → ℝ} (hf : MemLp f 2 μ) (g : Lp ℝ 2 μ), dist (hf.toLp f) g < δ →
        ∫ x in Ω, (f x - g x) ^ 2 ≤ δ := by
      intro f hf g hd
      have hg : MemLp (fun x => f x - g x) 2 μ := hf.sub (Lp.memLp g)
      rw [c3_int_sq hg, c3_toLp_sub hf g hg, ← dist_eq_norm]
      have hd1 : dist (hf.toLp f) g ≤ 1 := (hd.trans_le (min_le_left _ _)).le
      nlinarith [dist_nonneg (x := hf.toLp f) (y := g)]
    have i1 := hint h.1 _ h1
    have i2 : ∀ i, ∫ x in Ω, (Dφ i x - (s k).1.2 i x) ^ 2 ≤ δ := fun i => hint (h.2 i).1 _ (h2 i)
    have i3 : h1sq Ω (fun x => φ x - (s k).1.1 x) (fun i x => Dφ i x - (s k).1.2 i x) ≤
        δ + ∑ _i : Fin N, δ := add_le_add i1 (Finset.sum_le_sum fun i _ => i2 i)
    refine i3.trans_lt ?_
    have hδ2 : δ ≤ ε / (2 * (N + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hδ2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  · exact (Lp.stronglyMeasurable _).measurable
  · exact (Lp.stronglyMeasurable _).measurable

private theorem dense_L2 {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) {v : E N → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ Dφ, IsH1 Ω φ Dφ ∧ ∫ x in Ω, (v x - φ x) ^ 2 < ε := by
  let μ : Measure (E N) := volume.restrict Ω
  let S : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {f | ∃ Df, IsH1 Ω f Df}
      add_mem' := by
        rintro f g ⟨Df, hf⟩ ⟨Dg, hg⟩
        have h := c3_add hf hg
        refine ⟨_, ⟨Lp.memLp _, fun i => ⟨(h.2 i).1, c3_weak_congr (h.2 i).2 ?_ .rfl⟩⟩⟩
        exact (Lp.coeFn_add f g).symm
      zero_mem' := by
        refine ⟨_, ⟨Lp.memLp _, fun i => ⟨((c3_zero Ω).2 i).1, c3_weak_congr ((c3_zero Ω).2 i).2 ?_
          .rfl⟩⟩⟩
        exact (Lp.coeFn_zero ℝ 2 μ).symm
      smul_mem' := by
        rintro r f ⟨Df, hf⟩
        have h := c3_smul hf r
        refine ⟨_, ⟨Lp.memLp _, fun i => ⟨(h.2 i).1, c3_weak_congr (h.2 i).2 ?_ .rfl⟩⟩⟩
        exact (Lp.coeFn_smul r f).symm }
  have hS : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have hz : ∀ᵐ x ∂volume, x ∈ Ω → (g : E N → ℝ) x = 0 := by
      refine hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp g).locallyIntegrable (by norm_num))) ?_
      intro φ hφ hc hs
      have ht : IsTestFunctionOn Ω φ := ⟨hφ, hc, hs⟩
      have hm := c3_test_memLp ht
      have hin : hm.toLp φ ∈ S := by
        have h := c3_test_isH1 ht
        exact ⟨_, ⟨Lp.memLp _, fun i => ⟨(h.2 i).1,
          c3_weak_congr (h.2 i).2 hm.coeFn_toLp.symm .rfl⟩⟩⟩
      have h0 := (Submodule.mem_orthogonal S g).1 hg _ hin
      rw [L2.inner_def] at h0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h' => hx (hs h'))]), ← h0]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]
      simp [mul_comm]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (ae_restrict_iff' hΩo.measurableSet).2 hz
  have hmem : hv.toLp v ∈ closure (S : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, hS]
    trivial
  obtain ⟨g, ⟨Dg, hg⟩, hd⟩ := Metric.mem_closure_iff.1 hmem (min 1 ε) (lt_min one_pos hε)
  refine ⟨g, Dg, hg, ?_⟩
  have hvg : MemLp (fun x => v x - g x) 2 μ := hv.sub (Lp.memLp g)
  rw [c3_int_sq hvg, c3_toLp_sub hv g hvg, ← dist_eq_norm]
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  nlinarith [dist_nonneg (x := hv.toLp v) (y := g)]

end

/-! ### An interpolation inequality on compact subsets -/

section

private theorem c2_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : ∫ x, |f x| * |g x| ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h

private theorem c2_cs' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  refine (abs_integral_le_integral_abs).trans ?_
  simpa [abs_mul] using c2_cs hf hg

private theorem c2_test_memLp {N : ℕ} {φ : E N → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (μ : Measure (E N)) [IsFiniteMeasureOnCompacts μ] : MemLp φ 2 μ :=
  hφ.continuous.memLp_of_hasCompactSupport hc

/-- Translates of a test function have small pairing with a weakly differentiable function. -/
private theorem c2_translate {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω)
    {v : E N → ℝ} {Dv : Fin N → E N → ℝ} (hv : IsH1 Ω v Dv) {φ : E N → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {δ : ℝ} (hsupp : Metric.cthickening δ (tsupport φ) ⊆ Ω) {y : E N}
    (hy : ‖y‖ ≤ δ) :
    |∫ x in Ω, v x * (φ x - φ (x + y))| ≤
      ‖y‖ * (∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2)) * Real.sqrt (∫ x, φ x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  have hv1 : Integrable v (volume.restrict Ω) := hv.1.integrable (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdc : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖fderiv ℝ φ x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hdc
    exact ⟨M, hM⟩
  obtain ⟨M0, hM0⟩ : ∃ M, ∀ x, ‖φ x‖ ≤ M := hc.exists_bound_of_continuous hφ.continuous
  set F : ℝ → ℝ := fun s => ∫ x in Ω, v x * φ (x + s • y) with hF
  have hline : ∀ (x : E N) (s : ℝ),
      HasDerivAt (fun s : ℝ => φ (x + s • y)) (fderiv ℝ φ (x + s • y) y) s := by
    intro x s
    have h1 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hφ1.differentiable one_ne_zero (x + s • y)).hasFDerivAt).comp_hasDerivAt s h1
  have hcs : ∀ s : ℝ, Continuous fun x : E N => φ (x + s • y) := fun s =>
    hφ.continuous.comp (by fun_prop)
  have hderiv : ∀ s : ℝ, HasDerivAt F (∫ x in Ω, v x * fderiv ℝ φ (x + s • y) y) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
      (F := fun s x => v x * φ (x + s • y)) (F' := fun s x => v x * fderiv ℝ φ (x + s • y) y)
      (bound := fun x => ‖v x‖ * (M * ‖y‖)) (s := Set.univ) (x₀ := s) Filter.univ_mem ?_ ?_ ?_ ?_ ?_
      ?_).2
    · exact Eventually.of_forall fun s =>
        hv1.aestronglyMeasurable.mul (hcs s).aestronglyMeasurable
    · exact hv1.mul_bdd (c := M0) (hcs s).aestronglyMeasurable
        (Eventually.of_forall fun x => hM0 _)
    · refine hv1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      exact (hdc.comp (by fun_prop : Continuous fun x : E N => x + s • y)).clm_apply
        continuous_const
    · refine Eventually.of_forall fun x t _ => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ((fderiv ℝ φ _).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    · exact hv1.norm.mul_const _
    · exact Eventually.of_forall fun x t _ => (hline x t).const_mul (v x)
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖∫ x in Ω, v x * fderiv ℝ φ (x + s • y) y‖ ≤
      ‖y‖ * (∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2)) * Real.sqrt (∫ x, φ x ^ 2) := by
    intro s hs
    set φs : E N → ℝ := fun x => φ (x + s • y) with hφs
    have hsm : ContDiff ℝ ∞ φs := hφ.comp (by fun_prop)
    have hsc : HasCompactSupport φs := hc.comp_homeomorph (Homeomorph.addRight (s • y))
    have hsub : tsupport φs ⊆ Ω := by
      intro x hx
      have hx' : x + s • y ∈ tsupport φ := by
        have : tsupport φs ⊆ (Homeomorph.addRight (s • y)) ⁻¹' tsupport φ := by
          refine closure_minimal (fun z hz => subset_tsupport _ hz) ?_
          exact (isClosed_tsupport φ).preimage (Homeomorph.addRight (s • y)).continuous
        exact this hx
      refine hsupp (Metric.mem_cthickening_of_dist_le x (x + s • y) δ _ hx' ?_)
      have : dist x (x + s • y) = |s| * ‖y‖ := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      rw [this, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hy
    have hpart : ∀ i x, partialDeriv i φs x =
        fderiv ℝ φ (x + s • y) (EuclideanSpace.single i 1) := by
      intro i x
      simp only [partialDeriv, hφs]
      rw [fderiv_comp_add_right]
    have hsum : ∀ x, fderiv ℝ φ (x + s • y) y = ∑ i, y i * partialDeriv i φs x := by
      intro x
      have hy' : y = ∑ i, y i • (EuclideanSpace.single i (1 : ℝ) : E N) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      refine (congrArg (fderiv ℝ φ (x + s • y)) hy').trans ?_
      simp [map_sum, hpart]
    have hpc : ∀ i, Continuous (partialDeriv i φs) := by
      intro i
      have : partialDeriv i φs = fun x => fderiv ℝ φ (x + s • y) (EuclideanSpace.single i 1) :=
        funext (hpart i)
      rw [this]
      exact (hdc.comp (by fun_prop : Continuous fun x : E N => x + s • y)).clm_apply
        continuous_const
    have hint : ∀ i, Integrable (fun x => y i * (v x * partialDeriv i φs x))
        (volume.restrict Ω) := by
      intro i
      refine (hv1.mul_bdd (c := M) (hpc i).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)).const_mul _
      rw [hpart]
      refine ((fderiv ℝ φ _).le_opNorm _).trans ?_
      simpa using hM _
    have heq : ∫ x in Ω, v x * fderiv ℝ φ (x + s • y) y =
        ∑ i, y i * (-∫ x in Ω, Dv i x * φs x) := by
      have : (fun x => v x * fderiv ℝ φ (x + s • y) y) =
          fun x => ∑ i, y i * (v x * partialDeriv i φs x) := by
        funext x
        rw [hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, (hv.2 i).2 φs ⟨hsm, hsc, hsub⟩]
    have hnorm : Real.sqrt (∫ x in Ω, φs x ^ 2) ≤ Real.sqrt (∫ x, φ x ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∫ x, φs x ^ 2 = ∫ x, φ x ^ 2 :=
        integral_add_right_eq_self (fun x => φ x ^ 2) (s • y)
      rw [← h1]
      exact setIntegral_le_integral (c2_test_memLp hsm hsc volume).integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _)
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_neg]
    refine mul_le_mul (PiLp.norm_apply_le y i) ?_ (norm_nonneg _) (norm_nonneg _)
    exact (c2_cs' (hv.2 i).1 (c2_test_memLp hsm hsc _)).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F)
    (f' := fun s => ∫ x in Ω, v x * fderiv ℝ φ (x + s • y) y)
    (C := ‖y‖ * (∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2)) * Real.sqrt (∫ x, φ x ^ 2))
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s hs => hbd s ⟨hs.1, hs.2.le⟩)
  have hrew : ∫ x in Ω, v x * (φ x - φ (x + y)) = F 0 - F 1 := by
    simp only [hF, zero_smul, add_zero, one_smul]
    rw [← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · exact hv1.mul_bdd (c := M0) hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hM0 _)
    · exact hv1.mul_bdd (c := M0) (by simpa using (hcs 1).aestronglyMeasurable)
        (Eventually.of_forall fun x => hM0 _)
  rw [hrew, abs_sub_comm]
  exact hmv

private theorem c2_tri {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h1 : ∫ x, (f x + g x) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, f x * g x ∂μ + ∫ x, g x ^ 2 ∂μ := by
    have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
    have e1 : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
    have e2 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf.integrable_sq.add e1
    rw [← integral_const_mul, ← integral_add hf.integrable_sq e1,
      ← integral_add e2 hg.integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h2 := (abs_le.1 (c2_cs' hf hg)).2
  have h3 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h4 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [h1]
  nlinarith [Real.sq_sqrt h3, Real.sq_sqrt h4]

private theorem c2_three (a b d : ℝ) : (a + b + d) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (a - d)]

private theorem c2_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, (f x - h x) ^ 2 ∂μ ≤ 2 * ∫ x, (f x - g x) ^ 2 ∂μ + 2 * ∫ x, (g x - h x) ^ 2 ∂μ := by
  have h1 : Integrable (fun x => (f x - g x) ^ 2) μ := (hf.sub hg).integrable_sq
  have h2 : Integrable (fun x => (g x - h x) ^ 2) μ := (hg.sub hh).integrable_sq
  have h3 : Integrable (fun x => (f x - h x) ^ 2) μ := (hf.sub hh).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono h3 ((h1.const_mul 2).add (h2.const_mul 2)) fun x => ?_
  beta_reduce
  nlinarith [sq_nonneg (f x - g x - (g x - h x))]

private theorem c2_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal ε) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ ε := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff hε).1 h
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h'

/-- Pairings with the translates of a kernel are controlled by finitely many members of a dense
family. -/
private theorem c2_net {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De) {K : Set (E N)}
    (hK : IsCompact K) {ρ : E N → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {η : ℝ}
    (hη : 0 < η) :
    ∃ M : ℕ, ∀ v : E N → ℝ, MemLp v 2 (volume.restrict Ω) → ∀ z ∈ K,
      |∫ x in Ω, v x * ρ (z - x)| ≤
        Real.sqrt (∑ j ∈ Finset.range M, (∫ x in Ω, v x * e j x) ^ 2) +
          η * Real.sqrt (∫ x in Ω, v x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  obtain ⟨M0, hM0⟩ : ∃ M, ∀ x, ‖ρ x‖ ≤ M := hρc.exists_bound_of_continuous hρ
  have hgm : ∀ z : E N, MemLp (fun x => ρ (z - x)) 2 (volume.restrict Ω) := fun z =>
    MemLp.of_bound (hρ.comp (by fun_prop)).aestronglyMeasurable M0
      (Eventually.of_forall fun x => hM0 _)
  set m : ℝ := (volume.restrict Ω).real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have huc : UniformContinuous ρ := hρc.uniformContinuous_of_continuous hρ
  obtain ⟨r, hr, hrρ⟩ := Metric.uniformContinuous_iff.1 huc (η / (2 * (m + 1))) (by positivity)
  have hk : ∀ z : E N, ∃ k, ∫ x in Ω, (ρ (z - x) - e k x) ^ 2 < η ^ 2 / 4 := by
    intro z
    obtain ⟨φ, Dφ, hφ, hφ2⟩ := dense_L2 hΩo (hgm z) (ε := η ^ 2 / 16) (by positivity)
    obtain ⟨k, hk⟩ := he.2 φ Dφ hφ (η ^ 2 / 16) (by positivity)
    have h1 : ∫ x in Ω, (φ x - e k x) ^ 2 ≤
        h1sq Ω (fun x => φ x - e k x) (fun i x => Dφ i x - De k i x) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
    refine ⟨k, (c2_sub_sq (hgm z) hφ.1 (he.1 k).1).trans_lt ?_⟩
    linarith
  choose k hk using hk
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z r)
    (fun z _ => Metric.ball_mem_nhds z hr)
  refine ⟨t.sup k + 1, fun v hv z hz => ?_⟩
  obtain ⟨z0, hz0, hzz0⟩ := Set.mem_iUnion₂.1 (ht hz)
  have h1 : ∫ x in Ω, (ρ (z - x) - ρ (z0 - x)) ^ 2 ≤ η ^ 2 / 4 := by
    have hpt : ∀ x, (ρ (z - x) - ρ (z0 - x)) ^ 2 ≤ (η / (2 * (m + 1))) ^ 2 := by
      intro x
      have hd : dist (z - x) (z0 - x) < r := by rw [dist_sub_right]; exact hzz0
      have := hrρ hd
      rw [Real.dist_eq] at this
      exact sq_le_sq' (by linarith [(abs_lt.1 this).1]) (abs_lt.1 this).2.le
    calc ∫ x in Ω, (ρ (z - x) - ρ (z0 - x)) ^ 2 ≤ ∫ _ in Ω, (η / (2 * (m + 1))) ^ 2 :=
          integral_mono ((hgm z).sub (hgm z0)).integrable_sq (integrable_const _) hpt
      _ = m * (η / (2 * (m + 1))) ^ 2 := by rw [integral_const, smul_eq_mul]
      _ ≤ η ^ 2 / 4 := by
          have : m * (η / (2 * (m + 1))) ^ 2 = η ^ 2 / 4 * (m / (m + 1) ^ 2) := by
            field_simp
            ring
          rw [this]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]
          nlinarith
  have h2 : ∫ x in Ω, (ρ (z - x) - e (k z0) x) ^ 2 ≤ η ^ 2 := by
    have := c2_sub_sq (hgm z) (hgm z0) (he.1 (k z0)).1
    linarith [hk z0]
  have h3 : |∫ x in Ω, v x * (ρ (z - x) - e (k z0) x)| ≤ Real.sqrt (∫ x in Ω, v x ^ 2) * η := by
    refine (c2_cs' hv ((hgm z).sub (he.1 (k z0)).1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨hη.le, h2⟩
  have h4 : ∫ x in Ω, v x * ρ (z - x) =
      (∫ x in Ω, v x * e (k z0) x) + ∫ x in Ω, v x * (ρ (z - x) - e (k z0) x) := by
    have e1 : Integrable (fun x => v x * e (k z0) x) (volume.restrict Ω) :=
      hv.integrable_mul (he.1 (k z0)).1
    have e2 : Integrable (fun x => v x * (ρ (z - x) - e (k z0) x)) (volume.restrict Ω) :=
      hv.integrable_mul ((hgm z).sub (he.1 (k z0)).1)
    rw [← integral_add e1 e2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h5 : |∫ x in Ω, v x * e (k z0) x| ≤
      Real.sqrt (∑ j ∈ Finset.range (t.sup k + 1), (∫ x in Ω, v x * e j x) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => (∫ x in Ω, v x * e j x) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hz0)))
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  linarith [mul_comm η (Real.sqrt (∫ x in Ω, v x ^ 2))]

/-- The pairing with a test function is controlled by the gradient and by pairings with a
kernel. -/
private theorem c2_dual {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω)
    {v : E N → ℝ} {Dv : Fin N → E N → ℝ} (hv : IsH1 Ω v Dv) {K : Set (E N)} (hK : IsCompact K)
    {δ : ℝ} (hKδ : Metric.cthickening δ K ⊆ Ω) (B : ContDiffBump (0 : E N))
    (hB : B.rOut = δ) {Q : ℝ}
    (hQ : ∀ z ∈ K, |∫ x in Ω, v x * B.normed volume (z - x)| ≤ Q) {φ : E N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ K) :
    |∫ x in Ω, v x * φ x| ≤
      (δ * (∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2)) + Q * Real.sqrt (volume.real K)) *
        Real.sqrt (∫ x, φ x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  have hc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hsupp
  have hv1 : Integrable v (volume.restrict Ω) := hv.1.integrable (by norm_num)
  set ρ : E N → ℝ := B.normed volume with hρ
  have hρc : Continuous ρ := B.continuous_normed
  have hρs : HasCompactSupport ρ := B.hasCompactSupport_normed
  have hρi : Integrable ρ := B.integrable_normed
  have hρ1 : ∫ y, ρ y = 1 := B.integral_normed
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => B.nonneg_normed y
  obtain ⟨M0, hM0⟩ : ∃ M, ∀ x, ‖φ x‖ ≤ M := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨M1, hM1⟩ : ∃ M, ∀ x, ‖ρ x‖ ≤ M := hρs.exists_bound_of_continuous hρc
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  set S : ℝ := ∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  set nφ : ℝ := Real.sqrt (∫ x, φ x ^ 2) with hnφ
  have hnφ0 : 0 ≤ nφ := Real.sqrt_nonneg _
  have hfub1 : Integrable (fun q : E N × E N => ρ q.1 * v q.2 * φ (q.2 + q.1))
      ((volume : Measure (E N)).prod (volume.restrict Ω)) :=
    (hρi.mul_prod hv1).mul_bdd (c := M0)
      (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => hM0 _)
  have hfub2 : Integrable (fun q : E N × E N => v q.1 * φ q.2 * ρ (q.2 - q.1))
      ((volume.restrict Ω).prod (volume : Measure (E N))) :=
    (hv1.mul_prod hφi).mul_bdd (c := M1)
      (hρc.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => hM1 _)
  have hI : Integrable (fun y => ρ y * ∫ x in Ω, v x * φ (x + y)) := by
    have := hfub1.integral_prod_left
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul]
  have h1 : ∫ x in Ω, v x * φ x =
      (∫ y, ρ y * ∫ x in Ω, v x * (φ x - φ (x + y))) + ∫ y, ρ y * ∫ x in Ω, v x * φ (x + y) := by
    have hsplit : ∀ y, ρ y * ∫ x in Ω, v x * (φ x - φ (x + y)) =
        ρ y * (∫ x in Ω, v x * φ x) - ρ y * ∫ x in Ω, v x * φ (x + y) := by
      intro y
      rw [← mul_sub, ← integral_sub]
      · congr 1
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      · exact hv1.mul_bdd (c := M0) hφ.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => hM0 _)
      · exact hv1.mul_bdd (c := M0) (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun x => hM0 _)
    simp_rw [hsplit]
    rw [integral_sub (hρi.mul_const _) hI, integral_mul_const, hρ1]
    ring
  have h2 : |∫ y, ρ y * ∫ x in Ω, v x * (φ x - φ (x + y))| ≤ δ * S * nφ := by
    have hb : ∀ y, ‖ρ y * ∫ x in Ω, v x * (φ x - φ (x + y))‖ ≤ ρ y * (δ * S * nφ) := by
      intro y
      rw [norm_mul, Real.norm_of_nonneg (hρ0 y)]
      by_cases hy : ‖y‖ ≤ δ
      · refine mul_le_mul_of_nonneg_left ?_ (hρ0 y)
        refine (c2_translate hΩb hv hφ hc
          ((Metric.cthickening_subset_of_subset δ hsupp).trans hKδ) hy).trans ?_
        gcongr
      · have : ρ y = 0 := by
          have hns : y ∉ Function.support ρ := by
            rw [hρ, B.support_normed_eq, hB, mem_ball_zero_iff]
            exact fun h => hy h.le
          simpa using hns
        simp [this]
    refine (norm_integral_le_of_norm_le (hρi.mul_const _) (Eventually.of_forall hb)).trans ?_
    rw [integral_mul_const, hρ1, one_mul]
  have h3 : ∫ y, ρ y * ∫ x in Ω, v x * φ (x + y) =
      ∫ z, φ z * ∫ x in Ω, v x * ρ (z - x) := by
    calc ∫ y, ρ y * ∫ x in Ω, v x * φ (x + y)
        = ∫ y, ∫ x in Ω, ρ y * v x * φ (x + y) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [mul_assoc]
          rw [integral_const_mul]
      _ = ∫ x in Ω, ∫ y, ρ y * v x * φ (x + y) := integral_integral_swap hfub1
      _ = ∫ x in Ω, ∫ z, v x * φ z * ρ (z - x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          have := integral_sub_right_eq_self (μ := (volume : Measure (E N)))
            (fun y => ρ y * v x * φ (x + y)) x
          simp only at this ⊢
          rw [← this]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [add_sub_cancel]
          ring
      _ = ∫ z, ∫ x in Ω, v x * φ z * ρ (z - x) := integral_integral_swap hfub2
      _ = ∫ z, φ z * ∫ x in Ω, v x * ρ (z - x) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h4 : |∫ z, φ z * ∫ x in Ω, v x * ρ (z - x)| ≤ Q * Real.sqrt (volume.real K) * nφ := by
    have hz : ∀ z ∉ K, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h)
    have hb : ∀ z, ‖φ z * ∫ x in Ω, v x * ρ (z - x)‖ ≤ |φ z| * Q := by
      intro z
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h : z ∈ K
      · exact mul_le_mul_of_nonneg_left (hQ z h) (abs_nonneg _)
      · simp [hz z h]
    refine (norm_integral_le_of_norm_le (hφi.abs.mul_const _) (Eventually.of_forall hb)).trans ?_
    rw [integral_mul_const]
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have h5 : ∫ z, |φ z| ≤ nφ * Real.sqrt (volume.real K) := by
      have e1 : ∫ z, |φ z| = ∫ z in K, |φ z| * |(1 : ℝ)| := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
          (fun z h => by simp [hz z h])]
        simp
      have e2 := c2_cs (μ := volume.restrict K) (f := φ) (g := fun _ => (1 : ℝ))
        (c2_test_memLp hφ hc _) (memLp_const 1)
      rw [e1]
      refine e2.trans ?_
      have e3 : ∫ z in K, φ z ^ 2 ≤ ∫ z, φ z ^ 2 :=
        setIntegral_le_integral (c2_test_memLp hφ hc volume).integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)
      have e4 : ∫ _ in K, (1 : ℝ) ^ 2 = volume.real K := by simp
      rw [e4]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt e3) (Real.sqrt_nonneg _)
    by_cases hKe : K.Nonempty
    · obtain ⟨z, hzK⟩ := hKe
      have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ z hzK)
      nlinarith [mul_le_mul_of_nonneg_right h5 hQ0]
    · have : φ = fun _ => 0 := funext fun z => hz z fun h => hKe ⟨z, h⟩
      simp [this, hnφ]
  rw [h1, h3]
  refine (abs_add_le _ _).trans ?_
  nlinarith

/-- Passage from test functions to the `L²` norm on a compact set. -/
private theorem c2_cutoff {N : ℕ} {Ω K L : Set (E N)} (hΩo : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω)
    {χ : E N → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχL : tsupport χ ⊆ L) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ1 : ∀ x ∈ K, χ x = 1) {v : E N → ℝ} (hv : MemLp v 2 (volume.restrict Ω)) {R : ℝ}
    (hR0 : 0 ≤ R) (hdual : ∀ φ : E N → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ L →
      |∫ x in Ω, v x * φ x| ≤ R * Real.sqrt (∫ x, φ x ^ 2)) :
    ∫ x in K, v x ^ 2 ≤ R ^ 2 := by
  -- extend by zero and use smooth approximations
  set w : E N → ℝ := Ω.indicator v with hw
  have hwm : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hΩo.measurableSet.nullMeasurableSet).2 hv
  have hχb : ∀ {f : E N → ℝ}, MemLp f 2 volume → MemLp (fun x => χ x * f x) 2 volume := by
    intro f hf
    exact hf.mono (hχ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hχ01 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2)
  have hχle : ∀ {f : E N → ℝ}, MemLp f 2 volume →
      Real.sqrt (∫ x, (χ x * f x) ^ 2) ≤ Real.sqrt (∫ x, f x ^ 2) := by
    intro f hf
    refine Real.sqrt_le_sqrt (integral_mono (hχb hf).integrable_sq hf.integrable_sq fun x => ?_)
    simp only [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 x).1 (hχ01 x).2)
  set X : ℝ := Real.sqrt (∫ x, (χ x * w x) ^ 2) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hXsq : X ^ 2 = ∫ x, (χ x * w x) ^ 2 := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hXR : ∀ ε > 0, X ^ 2 ≤ R * X + ε * (X + R) := by
    intro ε hε
    obtain ⟨g, hgc, hgs, hge⟩ := hwm.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
    have hgm : MemLp g 2 volume := c2_test_memLp hgs hgc _
    have hd : Real.sqrt (∫ x, (w x - g x) ^ 2) ≤ ε :=
      c2_eLpNorm (hwm.sub hgm) hε.le hge
    have hφs : ContDiff ℝ ∞ (fun x => χ x * (χ x * g x)) := hχ.mul (hχ.mul hgs)
    have hφt : tsupport (fun x => χ x * (χ x * g x)) ⊆ L :=
      (closure_mono fun x hx => left_ne_zero_of_mul hx).trans hχL
    have h1 := hdual _ hφs hφt
    have hdm : MemLp (fun x => w x - g x) 2 volume := hwm.sub hgm
    have h2 : Real.sqrt (∫ x, (χ x * (χ x * g x)) ^ 2) ≤ X + ε := by
      refine (hχle (hχb hgm)).trans ?_
      have h3 := c2_tri (hχb hwm) (hχb (hgm.sub hwm))
      have h4 : (fun x => (χ x * w x + χ x * (g - w) x) ^ 2) = fun x => (χ x * g x) ^ 2 := by
        funext x; simp only [Pi.sub_apply]; ring
      rw [h4] at h3
      refine h3.trans (add_le_add le_rfl ((hχle (hgm.sub hwm)).trans ?_))
      refine le_trans (le_of_eq ?_) hd
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have h5 : ∫ x in Ω, v x * (χ x * (χ x * g x)) =
        X ^ 2 - ∫ x, (χ x * w x) * (χ x * (w x - g x)) := by
      have e1 : ∫ x in Ω, v x * (χ x * (χ x * g x)) = ∫ x, (χ x * w x) * (χ x * g x) := by
        rw [← integral_indicator hΩo.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Ω
        · simp only [hw, Set.indicator_of_mem hx]; ring
        · simp only [hw, Set.indicator_of_notMem hx]; ring
      have e2 : Integrable (fun x => (χ x * w x) * (χ x * (w x - g x))) :=
        (hχb hwm).integrable_mul (hχb hdm)
      rw [e1, hXsq, ← integral_sub (hχb hwm).integrable_sq e2]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h6 : |∫ x, (χ x * w x) * (χ x * (w x - g x))| ≤ X * ε :=
      (c2_cs' (hχb hwm) (hχb hdm)).trans
        (mul_le_mul_of_nonneg_left ((hχle hdm).trans hd) hX0)
    rw [h5] at h1
    have h7 := (le_abs_self _).trans h1
    have h8 := (le_abs_self _).trans h6
    have h9 := mul_le_mul_of_nonneg_left h2 hR0
    nlinarith
  have hXR' : X ≤ R := by
    have h1 : X ^ 2 ≤ R * X := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hXR (ε / (X + R + 1)) (by positivity)
      refine this.trans (add_le_add le_rfl ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rcases eq_or_lt_of_le hX0 with h | h
    · rw [← h]; exact hR0
    · nlinarith
  have hKX : ∫ x in K, v x ^ 2 ≤ X ^ 2 := by
    rw [hXsq]
    have e1 : ∫ x in K, v x ^ 2 = ∫ x in K, (χ x * w x) ^ 2 := by
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      simp only [hw, Set.indicator_of_mem (hKΩ hx), hχ1 x hx, one_mul]
    rw [e1]
    exact setIntegral_le_integral (hχb hwm).integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)
  exact hKX.trans (pow_le_pow_left₀ hX0 hXR' 2)

/-- Final choice of constants. -/
private theorem c2_arith {n δ S κ s η η' A G R : ℝ} (hκ0 : 0 ≤ κ) (hs0 : 0 ≤ s) (hA0 : 0 ≤ A)
    (hG0 : 0 ≤ G) (hS2 : S ^ 2 ≤ n * G)
    (hδ2 : δ ^ 2 * (3 * (n + 1)) ≤ η) (hη'2 : η' ^ 2 * (3 * (κ + 1)) = η)
    (hR : R = δ * S + (Real.sqrt s + η' * Real.sqrt A) * Real.sqrt κ) :
    R ^ 2 ≤ η * (A + G) + 3 * κ * s := by
  have hR2 : R ^ 2 ≤ 3 * (δ ^ 2 * S ^ 2 + κ * s + κ * (η' ^ 2 * A)) := by
    have e1 := Real.sq_sqrt hκ0
    have e2 := Real.sq_sqrt hs0
    have e3 := Real.sq_sqrt hA0
    have hRe : R = δ * S + Real.sqrt s * Real.sqrt κ + η' * Real.sqrt A * Real.sqrt κ := by
      rw [hR]; ring
    have ha : (δ * S) ^ 2 = δ ^ 2 * S ^ 2 := by ring
    have hb : (Real.sqrt s * Real.sqrt κ) ^ 2 = κ * s := by rw [mul_pow, e1, e2]; ring
    have hdd : (η' * Real.sqrt A * Real.sqrt κ) ^ 2 = κ * (η' ^ 2 * A) := by
      rw [mul_pow, mul_pow, e1, e3]; ring
    rw [hRe, ← ha, ← hb, ← hdd]
    exact c2_three _ _ _
  have hfin1 : 3 * (δ ^ 2 * S ^ 2) ≤ η * G := by
    have h1 : 3 * (δ ^ 2 * S ^ 2) ≤ 3 * (δ ^ 2 * (n * G)) := by gcongr
    have h2 : 3 * (δ ^ 2 * (n * G)) ≤ δ ^ 2 * (3 * (n + 1)) * G := by
      have : 0 ≤ δ ^ 2 * G := by positivity
      nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hδ2 hG0))
  have hfin2 : 3 * (κ * (η' ^ 2 * A)) ≤ η * A := by
    have : 0 ≤ η' ^ 2 * A := by positivity
    calc 3 * (κ * (η' ^ 2 * A)) ≤ η' ^ 2 * (3 * (κ + 1)) * A := by nlinarith
      _ = η * A := by rw [hη'2]
  linarith

private theorem ehrling {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De) {K : Set (E N)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v Dv, IsH1 Ω v Dv →
      ∫ x in K, v x ^ 2 ≤
        η * h1sq Ω v Dv + C * ∑ j ∈ Finset.range M, (∫ x in Ω, v x * e j x) ^ 2 := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩo hKΩ
  obtain ⟨δ0, hδ0, hLδ⟩ := hL.exists_cthickening_subset_open hΩo hLΩ
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  have hχL : tsupport χ ⊆ L := by
    refine closure_minimal ?_ hL.isClosed
    rw [hχs]; exact interior_subset
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => hχr ⟨x, rfl⟩
  set κ : ℝ := volume.real L with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  set δ : ℝ := min δ0 (Real.sqrt (η / (3 * (N + 1)))) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (Real.sqrt_pos.2 (by positivity))
  have hδ2 : δ ^ 2 * (3 * (N + 1)) ≤ η := by
    have h1 : δ ^ 2 ≤ η / (3 * (N + 1)) := by
      have := pow_le_pow_left₀ hδ.le (min_le_right δ0 (Real.sqrt (η / (3 * (N + 1))))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    exact (le_div_iff₀ (by positivity)).1 h1
  have hLδ' : Metric.cthickening δ L ⊆ Ω :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hLδ
  let B : ContDiffBump (0 : E N) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set η' : ℝ := Real.sqrt (η / (3 * (κ + 1))) with hη'
  have hη'0 : 0 < η' := Real.sqrt_pos.2 (by positivity)
  have hη'2 : η' ^ 2 * (3 * (κ + 1)) = η := by
    rw [hη', Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨M, hM⟩ := c2_net hΩo hΩb he hL (B.continuous_normed (μ := volume))
    B.hasCompactSupport_normed hη'0
  refine ⟨M, 3 * κ, by positivity, fun v Dv hv => ?_⟩
  set Sg : ℝ := ∑ j ∈ Finset.range M, (∫ x in Ω, v x * e j x) ^ 2 with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun j _ => sq_nonneg _
  set A : ℝ := ∫ x in Ω, v x ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  set S : ℝ := ∑ i, Real.sqrt (∫ x in Ω, Dv i x ^ 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  set Q : ℝ := Real.sqrt Sg + η' * Real.sqrt A with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set R : ℝ := δ * S + Q * Real.sqrt κ with hR
  have hR0 : 0 ≤ R := by positivity
  have hdual : ∀ φ : E N → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ L →
      |∫ x in Ω, v x * φ x| ≤ R * Real.sqrt (∫ x, φ x ^ 2) := fun φ hφ hs =>
    c2_dual hΩb hv hL hLδ' B rfl (fun z hz => hM v hv.1 z hz) hφ hs
  refine (c2_cutoff hΩo hK hKΩ hχ hχL hχ01 (fun x hx => (hχ1 x).1 hx) hv.1 hR0 hdual).trans ?_
  have hS2 : S ^ 2 ≤ N * ∑ i, ∫ x in Ω, Dv i x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => Real.sqrt (∫ x in Ω, Dv i x ^ 2))
    refine this.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  exact c2_arith hκ0 hSg0 hA0
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _) hS2 hδ2 hη'2 hR

end

/-! ### Bounds and continuity of fluxes and reactions -/

section

private theorem f0_coef_cont (p : Params) (D : ℝ → ℝ → ℝ)
    (hD : Continuous fun q : ℝ × ℝ => D q.1 q.2) :
    ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2 / (p.Kcm ^ 2 * p.S1 q.1 q.2))
      {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by
  have hS : Continuous fun q : ℝ × ℝ => p.S1 q.1 q.2 := by unfold Params.S1; fun_prop
  refine hD.continuousOn.div (continuous_const.mul hS).continuousOn fun q hq => ?_
  have h1 := p.S1_pos hq.1 hq.2.1 hq.2.2
  have h2 := p.Kcm_pos
  positivity

private theorem f0_simplex_compact : IsCompact {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ)))
    (b := ((1 : ℝ), (1 : ℝ)))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

private theorem f0_dcc (p : Params) : Continuous fun q : ℝ × ℝ => p.Dcc q.1 q.2 := by
  unfold Params.Dcc; fun_prop
private theorem f0_dcm (p : Params) : Continuous fun q : ℝ × ℝ => p.Dcm q.1 q.2 := by
  unfold Params.Dcm; fun_prop
private theorem f0_dmc (p : Params) : Continuous fun q : ℝ × ℝ => p.Dmc q.1 q.2 := by
  unfold Params.Dmc; fun_prop
private theorem f0_dmm (p : Params) : Continuous fun q : ℝ × ℝ => p.Dmm q.1 q.2 := by
  unfold Params.Dmm; fun_prop

private theorem f0_coef_bound (p : Params) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
    |p.aCC a b| ≤ A ∧ |p.aCM a b| ≤ A ∧ |p.aMC a b| ≤ A ∧ |p.aMM a b| ≤ A := by
  obtain ⟨A1, h1⟩ := f0_simplex_compact.exists_bound_of_continuousOn
    (f0_coef_cont p p.Dcc (f0_dcc p))
  obtain ⟨A2, h2⟩ := f0_simplex_compact.exists_bound_of_continuousOn
    (f0_coef_cont p p.Dcm (f0_dcm p))
  obtain ⟨A3, h3⟩ := f0_simplex_compact.exists_bound_of_continuousOn
    (f0_coef_cont p p.Dmc (f0_dmc p))
  obtain ⟨A4, h4⟩ := f0_simplex_compact.exists_bound_of_continuousOn
    (f0_coef_cont p p.Dmm (f0_dmm p))
  refine ⟨|A1| + |A2| + |A3| + |A4|, by positivity, fun a b ha hb hab => ?_⟩
  have e1 := h1 (a, b) ⟨ha, hb, hab⟩
  have e2 := h2 (a, b) ⟨ha, hb, hab⟩
  have e3 := h3 (a, b) ⟨ha, hb, hab⟩
  have e4 := h4 (a, b) ⟨ha, hb, hab⟩
  rw [Real.norm_eq_abs] at e1 e2 e3 e4
  have p1 := le_abs_self A1
  have p2 := le_abs_self A2
  have p3 := le_abs_self A3
  have p4 := le_abs_self A4
  have q1 := abs_nonneg A1
  have q2 := abs_nonneg A2
  have q3 := abs_nonneg A3
  have q4 := abs_nonneg A4
  unfold Params.aCC Params.aCM Params.aMC Params.aMM
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem f0_g_bound (p : Params) {h : ℝ} (hh : 0 ≤ h) :
    |p.g h| ≤ p.χ * p.hmax ∧ |p.gDeriv h| ≤ p.χ := by
  have hm := p.hmax_pos
  have hc := p.χ_pos
  have hd : 1 ≤ 1 + h / p.hmax := by have := div_nonneg hh hm.le; linarith
  constructor
  · unfold Params.g
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_le_iff₀ (by linarith)]
    have : p.hmax * (1 + h / p.hmax) = p.hmax + h := by field_simp
    nlinarith [mul_assoc p.χ p.hmax (1 + h / p.hmax), mul_pos hc hm]
  · unfold Params.gDeriv
    rw [abs_of_nonneg (div_nonneg hc.le (by positivity))]
    exact div_le_self hc.le (one_le_pow₀ hd)

private theorem f0_gradC (p : Params) {a h : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hh : 0 ≤ h) (da dh : ℝ)
    :
    |p.gradPressureC a h da dh| ≤ (2 * p.αc + p.χ * p.hmax) * |da| + p.χ * |dh| := by
  obtain ⟨h1, h2⟩ := f0_g_bound p hh
  have hc := p.αc_pos
  have hx := p.χ_pos
  unfold Params.gradPressureC
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ h1)) (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_mul, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith [abs_nonneg (p.gDeriv h)]

private theorem f0_gradM (p : Params) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1)
    (da db : ℝ) : |p.gradPressureM a b da db| ≤
      (p.θ * p.αm) * |da| + (2 * p.αm * (1 + p.θ)) * |db| := by
  have hm := p.αm_pos
  have ht := p.θ_pos
  unfold Params.gradPressureM
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
    nlinarith [mul_pos ht hm]
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : 2 * p.αm * (1 + p.θ * a) ≤ 2 * p.αm * (1 + p.θ) := by
      have : p.θ * a ≤ p.θ := by nlinarith
      nlinarith
    calc 2 * p.αm * (1 + p.θ * a) * b ≤ 2 * p.αm * (1 + p.θ * a) * 1 := by gcongr
      _ ≤ _ := by linarith

private theorem f0_flux_aux {A c x1 x2 pc pm a j P1 P2 : ℝ} (hA : 0 ≤ A) (h1 : |x1| ≤ A)
    (h2 : |x2| ≤ A)
    (hp : |pc| ≤ P1) (hq : |pm| ≤ P2) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hc : A * P1 + A * P2 + |j| ≤ c) :
    |x1 * pc + x2 * pm - j * a| ≤ c := by
  have e1 : |x1 * pc| ≤ A * P1 := by
    rw [abs_mul]; exact mul_le_mul h1 hp (abs_nonneg _) hA
  have e2 : |x2 * pm| ≤ A * P2 := by
    rw [abs_mul]; exact mul_le_mul h2 hq (abs_nonneg _) hA
  have e3 : |j * a| ≤ |j| := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right (abs_nonneg _) ha1
  have t1 := abs_sub (x1 * pc + x2 * pm) (j * a)
  have t2 := abs_add_le (x1 * pc) (x2 * pm)
  linarith

/-- On the closed state set, each flux is bounded by a multiple of the gradients and the total
flux. -/
private theorem flux_bound (p : Params) (_hK : p.Ordered) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin 3)
    (a b h da db dh j : ℝ), (a, b, h) ∈ closedState →
      |Flux p k a b h da db dh j| ≤ C * (|da| + |db| + |dh| + |j|) := by
  obtain ⟨A, hA, hAb⟩ := f0_coef_bound p
  have hc := p.αc_pos
  have hm := p.αm_pos
  have ht := p.θ_pos
  have hx := p.χ_pos
  have hh := p.hmax_pos
  have hD := p.Dh_pos
  set C1 : ℝ := A * (2 * p.αc + p.χ * p.hmax) with hC1
  set C2 : ℝ := A * p.χ with hC2
  set C3 : ℝ := A * (p.θ * p.αm) with hC3
  set C4 : ℝ := A * (2 * p.αm * (1 + p.θ)) with hC4
  have n1 : 0 ≤ C1 := by positivity
  have n2 : 0 ≤ C2 := by positivity
  have n3 : 0 ≤ C3 := by positivity
  have n4 : 0 ≤ C4 := by positivity
  refine ⟨C1 + C2 + C3 + C4 + 1 + p.Dh, by positivity, ?_⟩
  intro k a b h da db dh j hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only at h1 h2 h3 h4
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨m1, m2, m3, m4⟩ := hAb a b h1 h2 h3
  have gC := f0_gradC p h1 ha1 h4 da dh
  have gM := f0_gradM p h1 ha1 h2 hb1 da db
  have q1 := abs_nonneg da
  have q2 := abs_nonneg db
  have q3 := abs_nonneg dh
  have q4 := abs_nonneg j
  have key : A * ((2 * p.αc + p.χ * p.hmax) * |da| + p.χ * |dh|) +
      A * ((p.θ * p.αm) * |da| + (2 * p.αm * (1 + p.θ)) * |db|) + |j| ≤
      (C1 + C2 + C3 + C4 + 1 + p.Dh) * (|da| + |db| + |dh| + |j|) := by
    have e : A * ((2 * p.αc + p.χ * p.hmax) * |da| + p.χ * |dh|) +
      A * ((p.θ * p.αm) * |da| + (2 * p.αm * (1 + p.θ)) * |db|) + |j| =
      C1 * |da| + C2 * |dh| + C3 * |da| + C4 * |db| + |j| := by rw [hC1, hC2, hC3, hC4]; ring
    rw [e]
    have r1 : 0 ≤ (C2 + C4 + 1 + p.Dh) * |da| := by positivity
    have r2 : 0 ≤ (C1 + C2 + C3 + 1 + p.Dh) * |db| := by positivity
    have r3 : 0 ≤ (C1 + C3 + C4 + 1 + p.Dh) * |dh| := by positivity
    have r4 : 0 ≤ (C1 + C2 + C3 + C4 + p.Dh) * |j| := by positivity
    linarith
  fin_cases k
  · exact f0_flux_aux hA m1 m2 gC gM h1 ha1 key
  · exact f0_flux_aux hA m3 m4 gC gM h2 hb1 key
  · change |p.Dh * dh| ≤ _
    rw [abs_mul, abs_of_pos hD]
    have r1 : 0 ≤ (C1 + C2 + C3 + C4 + 1) * |dh| := by positivity
    have r2 : 0 ≤ (C1 + C2 + C3 + C4 + 1 + p.Dh) * (|da| + |db| + |j|) := by positivity
    linarith

private theorem f0_reac_lip {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    (k : Fin 3) :
    ∃ L, LipschitzOnWith L (Reac fc fm fh k) closedState := by
  fin_cases k
  · exact hf.lipschitz_c
  · exact hf.lipschitz_m
  · exact hf.lipschitz_h

private theorem reac_bound {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin 3) (a b h : ℝ), (a, b, h) ∈ closedState →
      |Reac fc fm fh k (a, b, h)| ≤ C * (1 + h) := by
  choose L hL using f0_reac_lip hf
  have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ closedState := by
    refine ⟨le_rfl, le_rfl, ?_, le_rfl⟩
    simp
  refine ⟨∑ k, ((L k : ℝ) + |Reac fc fm fh k (0, 0, 0)|), by positivity, ?_⟩
  intro k a b h hs
  have h1 := (hL k).dist_le_mul _ hs _ h0
  have hs' := hs
  obtain ⟨s1, s2, s3, s4⟩ := hs'
  simp only at s1 s2 s3 s4
  have hd : dist (a, b, h) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≤ 1 + h := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg s1, abs_of_nonneg s2, abs_of_nonneg s4]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rw [Real.dist_eq] at h1
  have h2 : (L k : ℝ) * dist (a, b, h) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≤ L k * (1 + h) :=
    mul_le_mul_of_nonneg_left hd (L k).2
  have h3 : |Reac fc fm fh k (a, b, h)| ≤
      |Reac fc fm fh k (a, b, h) - Reac fc fm fh k (0, 0, 0)| + |Reac fc fm fh k (0, 0, 0)| := by
    have := abs_add_le (Reac fc fm fh k (a, b, h) - Reac fc fm fh k (0, 0, 0))
      (Reac fc fm fh k (0, 0, 0))
    simpa using this
  have h4 : (L k : ℝ) + |Reac fc fm fh k (0, 0, 0)| ≤
      ∑ k, ((L k : ℝ) + |Reac fc fm fh k (0, 0, 0)|) :=
    Finset.single_le_sum (f := fun k => (L k : ℝ) + |Reac fc fm fh k (0, 0, 0)|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have h5 := abs_nonneg (Reac fc fm fh k (0, 0, 0))
  calc |Reac fc fm fh k (a, b, h)| ≤ ((L k : ℝ) + |Reac fc fm fh k (0, 0, 0)|) * (1 + h) := by
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by linarith)

private theorem f0_coef_tendsto (p : Params) (D : ℝ → ℝ → ℝ)
    (hD : Continuous fun q : ℝ × ℝ => D q.1 q.2) {a b : ℕ → ℝ} {a0 b0 : ℝ}
    (h1 : 0 ≤ a0) (h2 : 0 ≤ b0) (h3 : a0 + b0 ≤ 1)
    (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0)) :
    Tendsto (fun n => D (a n) (b n) / (p.Kcm ^ 2 * p.S1 (a n) (b n))) atTop
      (𝓝 (D a0 b0 / (p.Kcm ^ 2 * p.S1 a0 b0))) := by
  have hS : Continuous fun q : ℝ × ℝ => p.S1 q.1 q.2 := by unfold Params.S1; fun_prop
  have hab := ha.prodMk_nhds hb
  have hs := p.S1_pos h1 h2 h3
  have hk := p.Kcm_pos
  exact ((hD.tendsto (a0, b0)).comp hab).div
    (((hS.tendsto (a0, b0)).comp hab).const_mul _) (by positivity)

/-- Continuity of the fluxes along sequences in the closed state set. -/
private theorem flux_tendsto (p : Params) (k : Fin 3) {v : ℕ → ℝ × ℝ × ℝ} {v0 : ℝ × ℝ × ℝ}
    (_hv : ∀ n, v n ∈ closedState) (h0 : v0 ∈ closedState) (hlim : Tendsto v atTop (𝓝 v0))
    {da db dh j : ℕ → ℝ} {da0 db0 dh0 j0 : ℝ} (ha : Tendsto da atTop (𝓝 da0))
    (hb : Tendsto db atTop (𝓝 db0)) (hh : Tendsto dh atTop (𝓝 dh0)) (hj : Tendsto j atTop (𝓝 j0)) :
    Tendsto (fun n => Flux p k (v n).1 (v n).2.1 (v n).2.2 (da n) (db n) (dh n) (j n)) atTop
      (𝓝 (Flux p k v0.1 v0.2.1 v0.2.2 da0 db0 dh0 j0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h0
  have t1 : Tendsto (fun n => (v n).1) atTop (𝓝 v0.1) := (continuous_fst.tendsto _).comp hlim
  have t2 : Tendsto (fun n => (v n).2.1) atTop (𝓝 v0.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have t3 : Tendsto (fun n => (v n).2.2) atTop (𝓝 v0.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hden : 1 + v0.2.2 / p.hmax ≠ 0 := by
    have := div_nonneg h4 p.hmax_pos.le
    positivity
  have tg : Tendsto (fun n => p.g (v n).2.2) atTop (𝓝 (p.g v0.2.2)) :=
    ((p.hasDerivAt_g hden).continuousAt.tendsto).comp t3
  have tgd : Tendsto (fun n => p.gDeriv (v n).2.2) atTop (𝓝 (p.gDeriv v0.2.2)) := by
    unfold Params.gDeriv
    exact tendsto_const_nhds.div (((t3.div_const _).const_add 1).pow 2) (pow_ne_zero 2 hden)
  have tC : Tendsto (fun n => p.gradPressureC (v n).1 (v n).2.2 (da n) (dh n)) atTop
      (𝓝 (p.gradPressureC v0.1 v0.2.2 da0 dh0)) := by
    unfold Params.gradPressureC
    exact (((t1.const_mul _).add tg).mul ha).add ((t1.mul tgd).mul hh)
  have tM : Tendsto (fun n => p.gradPressureM (v n).1 (v n).2.1 (da n) (db n)) atTop
      (𝓝 (p.gradPressureM v0.1 v0.2.1 da0 db0)) := by
    unfold Params.gradPressureM
    exact (((t2.pow 2).const_mul _).mul ha).add
      ((((t1.const_mul _).const_add 1).const_mul _ |>.mul t2).mul hb)
  fin_cases k
  · exact (((f0_coef_tendsto p p.Dcc (f0_dcc p) h1 h2 h3 t1 t2).mul tC).add
      ((f0_coef_tendsto p p.Dcm (f0_dcm p) h1 h2 h3 t1 t2).mul tM)).sub (hj.mul t1)
  · exact (((f0_coef_tendsto p p.Dmc (f0_dmc p) h1 h2 h3 t1 t2).mul tC).add
      ((f0_coef_tendsto p p.Dmm (f0_dmm p) h1 h2 h3 t1 t2).mul tM)).sub (hj.mul t2)
  · exact hh.const_mul _

private theorem reac_tendsto {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    (k : Fin 3)
    {v : ℕ → ℝ × ℝ × ℝ} {v0 : ℝ × ℝ × ℝ} (hv : ∀ n, v n ∈ closedState) (h0 : v0 ∈ closedState)
    (hlim : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n => Reac fc fm fh k (v n)) atTop (𝓝 (Reac fc fm fh k v0)) := by
  obtain ⟨L, hL⟩ := f0_reac_lip hf k
  have hw : Tendsto v atTop (𝓝[closedState] v0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hv⟩
  exact (hL.continuousOn v0 h0).tendsto.comp hw

private theorem f0_flux_measurable (p : Params) (k : Fin 3) :
    Measurable fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      Flux p k q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  fin_cases k
  · change Measurable fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.fluxC q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
    unfold Params.fluxC Params.aCC Params.aCM Params.gradPressureC Params.gradPressureM Params.S1
      Params.Dcc Params.Dcm Params.g Params.gDeriv
    fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.fluxM q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
    unfold Params.fluxM Params.aMC Params.aMM Params.gradPressureC Params.gradPressureM Params.S1
      Params.Dmc Params.Dmm Params.g Params.gDeriv
    fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.Dh * q.2.2.2.2.2.1
    fun_prop

/-- Fluxes of states in the closed state set with `L²` gradients are in `L²`. -/
private theorem flux_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : Params)
    (hK : p.Ordered)
    (k : Fin 3) {a b h da db dh j : α → ℝ} (hs : ∀ᵐ x ∂μ, (a x, b x, h x) ∈ closedState)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (hh : AEStronglyMeasurable h μ)
    (hda : MemLp da 2 μ) (hdb : MemLp db 2 μ) (hdh : MemLp dh 2 μ) (hj : MemLp j 2 μ) :
    MemLp (fun x => Flux p k (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) 2 μ := by
  obtain ⟨C, hC, hb'⟩ := flux_bound p hK
  have hm : MemLp (fun x => C * (|da x| + |db x| + |dh x| + |j x|)) 2 μ :=
    (((hda.abs.add hdb.abs).add hdh.abs).add hj.abs).const_mul C
  refine hm.mono' ?_ ?_
  · have h1 := hda.aestronglyMeasurable.aemeasurable
    have h2 := hdb.aestronglyMeasurable.aemeasurable
    have h3 := hdh.aestronglyMeasurable.aemeasurable
    have h4 := hj.aestronglyMeasurable.aemeasurable
    have hq : AEMeasurable (fun x => (a x, b x, h x, da x, db x, dh x, j x)) μ :=
      ha.aemeasurable.prodMk (hb.aemeasurable.prodMk (hh.aemeasurable.prodMk
        (h1.prodMk (h2.prodMk (h3.prodMk h4)))))
    exact ((f0_flux_measurable p k).comp_aemeasurable hq).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    exact hb' k _ _ _ _ _ _ _ hx

private theorem reac_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh) (k : Fin 3) {a b h : α → ℝ}
    (hs : ∀ᵐ x ∂μ, (a x, b x, h x) ∈ closedState)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (hh : MemLp h 2 μ) :
    MemLp (fun x => Reac fc fm fh k (a x, b x, h x)) 2 μ := by
  obtain ⟨C, hC, hb'⟩ := reac_bound hf
  have hm : MemLp (fun x => C * (1 + h x)) 2 μ := ((memLp_const 1).add hh).const_mul C
  obtain ⟨L, hL⟩ := f0_reac_lip hf k
  obtain ⟨F, hF, hFe⟩ := hL.extend_real
  refine hm.mono' ?_ ?_
  · refine AEStronglyMeasurable.congr (f := fun x => F (a x, b x, h x))
      (hF.continuous.comp_aestronglyMeasurable (ha.prodMk (hb.prodMk hh.aestronglyMeasurable))) ?_
    filter_upwards [hs] with x hx
    exact (hFe hx).symm
  · filter_upwards [hs] with x hx
    exact hb' k _ _ _ hx

end

/-! ### Energy inequality for smooth coefficient paths -/

section

/-- The `H¹` energy of the state at time `t`. -/
private noncomputable def enrg {p : Params} (S : Entropy p) {N n : ℕ} (Ω : Set (E N))
    (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) (c : ℝ → Fin n → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ k, h1sq Ω (S.st e c k t) (S.dst e De c k t)

/-- Algebra of the weighted flux terms. -/
private theorem d2a_flux_point {p : Params} (S : Entropy p) {Lam : ℝ}
    (hLam : S.C + S.δ ≤ Lam * p.Dh)
    (hL0 : 0 < Lam) (w d : Fin 3 → ℝ) (j : ℝ) :
    S.δ * ∑ k, S.dUv k w d ^ 2 - j * fderiv ℝ S.Hs (w 0, w 1) (d 0, d 1) ≤
      ∑ k, wt Lam k * (Flux p k (S.Uv 0 w) (S.Uv 1 w) (S.Uv 2 w) (S.dUv 0 w d) (S.dUv 1 w d)
        (S.dUv 2 w d) j * d k) := by
  have hsp : 0 ≤ sp (w 2) := (sp_pos _).le
  have h1 := S.dissipation (w 0, w 1) (d 0, d 1) (sp (w 2))
    (Real.exp (w 2) / (1 + Real.exp (w 2)) * d 2) hsp
  have hH := S.Hs_deriv (w 0, w 1) (d 0, d 1)
  set σ := Real.exp (w 2) / (1 + Real.exp (w 2)) with hσ
  have he := Real.exp_pos (w 2)
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one (by positivity)]; linarith
  have hDh := p.Dh_pos
  have h2 : (S.C + S.δ) * (σ * d 2) ^ 2 ≤ Lam * p.Dh * (σ * d 2 * d 2) := by
    have h3 : (σ * d 2) ^ 2 ≤ σ * d 2 * d 2 := by
      nlinarith [mul_nonneg (mul_nonneg hσ0 (sub_nonneg.2 hσ1)) (sq_nonneg (d 2))]
    calc (S.C + S.δ) * (σ * d 2) ^ 2 ≤ Lam * p.Dh * (σ * d 2) ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  simp only [Fin.sum_univ_three, Entropy.Uv, Entropy.dUv, Flux, wt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← hσ] at *
  unfold Params.fluxC Params.fluxM at *
  rw [hH]
  linarith

/-- Pointwise bound of `sp`. -/
private theorem d2a_sp_le (w : ℝ) : sp w ≤ |w| + 1 := by
  unfold sp
  have h1 : 1 + Real.exp w ≤ Real.exp (|w| + 1) := by
    have h2 : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.2 (le_abs_self w)
    have h3 : 1 ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
    have h4 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    rw [Real.exp_add]
    nlinarith
  calc Real.log (1 + Real.exp w) ≤ Real.log (Real.exp (|w| + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = _ := Real.log_exp _

/-- The relative entropy density of the state `w` with respect to `(a, b, h0)`. -/
private noncomputable def d2aPsi {p : Params} (S : Entropy p) (Lam a b h0 : ℝ) (w : Fin 3 → ℝ)
    : ℝ :=
  S.Hs (w 0, w 1) - a * w 0 - b * w 1 + S.C +
    Lam * (spI (w 2) - h0 * w 2 + h0 ^ 2 / 2 + 1)

/-- The time derivative of `d2aPsi` when `w` moves with velocity `d`. -/
private noncomputable def d2adPsi {p : Params} (S : Entropy p) (Lam a b h0 : ℝ) (w d : Fin 3 → ℝ)
    : ℝ :=
  (S.Uv 0 w - a) * d 0 + (S.Uv 1 w - b) * d 1 + Lam * ((S.Uv 2 w - h0) * d 2)

private theorem d2a_psi_nonneg {p : Params} (S : Entropy p) {Lam a b h0 : ℝ} (hL : 0 < Lam)
    (hs : (a, b, h0) ∈ closedState) (w : Fin 3 → ℝ) : 0 ≤ d2aPsi S Lam a b h0 w := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have e1 := S.fenchel (w 0, w 1) a b h1 h2 h3
  have e2 := spI_fenchel (w 2) h0 h4
  unfold d2aPsi
  exact add_nonneg e1 (mul_nonneg hL.le e2)

/-- The full pointwise lower bound. -/
private theorem d2a_point {p : Params} (S : Entropy p) {fc fm fh : ℝ × ℝ × ℝ → ℝ} {C1 C2 C3 : ℝ}
    (hC1 : ∀ (w : ℝ × ℝ) (h : ℝ), 0 ≤ h →
      fc (S.U1 w, S.U2 w, h) * w.1 + fm (S.U1 w, S.U2 w, h) * w.2 ≤ C1 * (1 + h))
    (hC2 : ∀ (w : ℝ × ℝ) (z : ℝ), fh (S.U1 w, S.U2 w, sp z) * z ≤ C2 * (1 + sp z ^ 2))
    (hC3 : ∀ w, sp w ^ 2 / 4 - C3 ≤ sp w * w - spI w) (hC10 : 0 ≤ C1)
    {lam Lam : ℝ} (hLam : S.C + S.δ ≤ Lam * p.Dh) (hL0 : 0 < Lam) (hl0 : 0 < lam)
    (hlam : C1 + Lam * C2 + S.δ ≤ lam * Lam / 4) {N : ℕ} (v w d : Fin 3 → ℝ)
    (D : Fin N → Fin 3 → ℝ) (j : Fin N → ℝ) :
    S.δ * (∑ k, (S.Uv k w ^ 2 + ∑ i, S.dUv k w (D i) ^ 2)) +
        (lam * d2aPsi S Lam (v 0) (v 1) (v 2) w - d2adPsi S Lam (v 0) (v 1) (v 2) w d) -
        (∑ i, j i * fderiv ℝ S.Hs (w 0, w 1) (D i 0, D i 1)) -
        (2 * S.δ + lam * (2 * S.C + Lam * (C3 + 1)) + 2 * C1 + Lam * C2 +
          lam * Lam / 2 * v 2 ^ 2) ≤
      ∑ k, wt Lam k * ((S.Uv k w - v k) * (lam * w k - d k) +
        ∑ i, Flux p k (S.Uv 0 w) (S.Uv 1 w) (S.Uv 2 w) (S.dUv 0 w (D i)) (S.dUv 1 w (D i))
          (S.dUv 2 w (D i)) (j i) * D i k -
        Reac fc fm fh k (S.Uv 0 w, S.Uv 1 w, S.Uv 2 w) * w k) := by
  have hF : S.δ * ∑ k, ∑ i, S.dUv k w (D i) ^ 2 -
      ∑ i, j i * fderiv ℝ S.Hs (w 0, w 1) (D i 0, D i 1) ≤
      ∑ k, wt Lam k * ∑ i, Flux p k (S.Uv 0 w) (S.Uv 1 w) (S.Uv 2 w) (S.dUv 0 w (D i))
        (S.dUv 1 w (D i)) (S.dUv 2 w (D i)) (j i) * D i k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin 3)), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := d2a_flux_point S hLam hL0 w (D i) (j i)
    rwa [Finset.mul_sum] at this
  have r1 := hC1 (w 0, w 1) (sp (w 2)) (sp_pos _).le
  have r2 := hC2 (w 0, w 1) (w 2)
  have l1 := S.legendre (w 0, w 1)
  have l2 := hC3 (w 2)
  have u1 := S.U1_pos (w 0, w 1)
  have u2 := S.U2_pos (w 0, w 1)
  have u3 := S.sum_lt (w 0, w 1)
  have hd := S.δ_pos
  have hsp := sp_pos (w 2)
  have e1 : S.δ * (S.U1 (w 0, w 1) ^ 2 + S.U2 (w 0, w 1) ^ 2) ≤ 2 * S.δ := by
    have : S.U1 (w 0, w 1) ^ 2 + S.U2 (w 0, w 1) ^ 2 ≤ 2 := by nlinarith
    nlinarith
  have e2 : C1 * (1 + sp (w 2)) ≤ C1 * (2 + sp (w 2) ^ 2) := by
    gcongr ?_ * ?_
    nlinarith [sq_nonneg (sp (w 2) - 1)]
  have e3 : Lam * (fh (S.U1 (w 0, w 1), S.U2 (w 0, w 1), sp (w 2)) * w 2) ≤
      Lam * (C2 * (1 + sp (w 2) ^ 2)) := by gcongr
  have e4 : (C1 + Lam * C2 + S.δ) * sp (w 2) ^ 2 ≤ lam * Lam / 4 * sp (w 2) ^ 2 := by gcongr
  have e5 := mul_le_mul_of_nonneg_left l1 hl0.le
  have e6 := mul_le_mul_of_nonneg_left l2 (mul_pos hl0 hL0).le
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℝ, ∀ k, ∑ i, Flux p k (S.Uv 0 w) (S.Uv 1 w) (S.Uv 2 w)
      (S.dUv 0 w (D i)) (S.dUv 1 w (D i)) (S.dUv 2 w (D i)) (j i) * D i k = A k := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ℝ, ∀ k, ∑ i, S.dUv k w (D i) ^ 2 = B k := ⟨_, fun _ => rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ Jt : ℝ, ∑ i, j i * fderiv ℝ S.Hs (w 0, w 1) (D i 0, D i 1) = Jt := ⟨_, rfl⟩
  simp only [hA, hB, hJt] at hF ⊢
  simp only [Fin.sum_univ_three, wt, Reac, d2aPsi, d2adPsi, Entropy.Uv, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hF ⊢
  simp only at r1 r2 l1 l2 e5 e6
  linarith

/-- The weighted time measure. -/
private noncomputable def d2aRho (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (Real.exp (-lam * t)))

private theorem d2a_rho_finite {lam : ℝ} (hl : 0 < lam) : IsFiniteMeasure (d2aRho lam) :=
  isFiniteMeasure_withDensity_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).hasFiniteIntegral

private theorem d2a_rho_le {lam : ℝ} (hl : 0 < lam) : d2aRho lam ≤ volume.restrict (Ioi (0 : ℝ)) :=
    by
  have h : d2aRho lam ≤ (volume.restrict (Ioi (0 : ℝ))).withDensity 1 := by
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 ht])
    simpa using ENNReal.ofReal_le_ofReal this
  simpa using h

private theorem d2a_rho_integral (lam : ℝ) (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f t = ∫ t, f t ∂(d2aRho lam) := by
  rw [d2aRho, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Coefficient paths with continuous compactly supported derivative. -/
private theorem d2a_path {n : ℕ} (c0 : Fin n → Fin 3 → ℝ) {b : ℝ → Fin n → Fin 3 → ℝ}
    (hb : Continuous b)
    (hbc : HasCompactSupport b) :
    (∀ t i k, HasDerivAt (fun t => cpath c0 b t i k) (b t i k) t) ∧
      ∃ K, 0 ≤ K ∧ ∀ t i k, |cpath c0 b t i k| ≤ K ∧ |b t i k| ≤ K := by
  have hbik : ∀ i k, Continuous (fun s => b s i k) := fun i k => by fun_prop
  have hcs : ∀ i k, HasCompactSupport (fun s => b s i k) := fun i k =>
    hbc.comp_left (g := fun y : Fin n → Fin 3 → ℝ => y i k) rfl
  refine ⟨fun t i k => ?_, ?_⟩
  · unfold cpath prim
    exact (((hbik i k).integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  · obtain ⟨Kb, hKb⟩ := hbc.exists_bound_of_continuous hb
    have hint : ∀ i k, Integrable (fun s => b s i k) := fun i k =>
      (hbik i k).integrable_of_hasCompactSupport (hcs i k)
    set K1 : ℝ := ∑ i, ∑ k, (|c0 i k| + ∫ s, |b s i k|) with hK1
    have hterm : ∀ i k, 0 ≤ |c0 i k| + ∫ s, |b s i k| := fun i k =>
      add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    have hle : ∀ i k, |c0 i k| + ∫ s, |b s i k| ≤ K1 := fun i k =>
      (Finset.single_le_sum (f := fun k => |c0 i k| + ∫ s, |b s i k|) (fun k _ => hterm i k)
        (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, (|c0 i k| + ∫ s, |b s i k|))
        (fun i _ => Finset.sum_nonneg fun k _ => hterm i k) (Finset.mem_univ i))
    refine ⟨max |Kb| K1, le_max_of_le_left (abs_nonneg _), fun t i k => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ ((hle i k).trans (le_max_right _ _))
      unfold cpath prim
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun s => b s i k)
        (a := 0) (b := t) (μ := volume)).trans ?_
      exact setIntegral_le_integral (hint i k).norm
        (Eventually.of_forall fun s => abs_nonneg _)
    · refine le_trans ?_ (le_max_left _ _)
      have h1 := norm_le_pi_norm (b t) i
      have h2 := norm_le_pi_norm (b t i) k
      exact (h2.trans h1).trans ((hKb t).trans (le_abs_self _))

/-- The time integral of the relative entropy balance is nonnegative at every point. -/
private theorem d2a_time {p : Params} (S : Entropy p) {Lam lam a b h0 : ℝ} (hL : 0 < Lam)
    (hl : 0 < lam)
    (hs : (a, b, h0) ∈ closedState) {W W' : ℝ → Fin 3 → ℝ}
    (hW : ∀ t k, HasDerivAt (fun t => W t k) (W' t k) t) (hW' : Continuous W') {K : ℝ}
    (hK : ∀ t k, |W t k| ≤ K) (hK' : ∀ t k, |W' t k| ≤ K) :
    0 ≤ ∫ t, (lam * d2aPsi S Lam a b h0 (W t) - d2adPsi S Lam a b h0 (W t) (W' t))
      ∂(d2aRho lam) := by
  rw [← d2a_rho_integral]
  have hWc : Continuous W := continuous_pi fun k =>
    continuous_iff_continuousAt.2 fun t => (hW t k).continuousAt
  have hsp : Continuous sp := contDiff_sp.continuous
  have hspI : Continuous spI :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_spI t).continuousAt
  have hU1 := S.U1_smooth.continuous
  have hU2 := S.U2_smooth.continuous
  have hHs := S.Hs_smooth.continuous
  have hPsi : Continuous (fun w => d2aPsi S Lam a b h0 w) := by unfold d2aPsi; fun_prop
  have hdPsi : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => d2adPsi S Lam a b h0 q.1 q.2) := by
    change Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (S.U1 (q.1 0, q.1 1) - a) * q.2 0 + (S.U2 (q.1 0, q.1 1) - b) * q.2 1 +
        Lam * ((sp (q.1 2) - h0) * q.2 2))
    fun_prop
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) |K|) := isCompact_closedBall _ _
  have hmem : ∀ t, W t ∈ Metric.closedBall (0 : Fin 3 → ℝ) |K| := fun t => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    exact fun k => (hK t k).trans (le_abs_self _)
  have hmem' : ∀ t, W' t ∈ Metric.closedBall (0 : Fin 3 → ℝ) |K| := fun t => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    exact fun k => (hK' t k).trans (le_abs_self _)
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn hPsi.continuousOn
  obtain ⟨M2, hM2⟩ := (hcomp.prod hcomp).exists_bound_of_continuousOn hdPsi.continuousOn
  have hderiv : ∀ t, HasDerivAt (fun t => d2aPsi S Lam a b h0 (W t))
      (d2adPsi S Lam a b h0 (W t) (W' t)) t := by
    intro t
    have hH : HasDerivAt (fun t => S.Hs (W t 0, W t 1))
        (S.U1 (W t 0, W t 1) * W' t 0 + S.U2 (W t 0, W t 1) * W' t 1) t := by
      have h1 := ((S.Hs_smooth.differentiable one_ne_zero) (W t 0, W t 1)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt t ((hW t 0).prodMk (hW t 1))
      rwa [S.Hs_deriv] at h2
    have hI := (hasDerivAt_spI (W t 2)).comp t (hW t 2)
    have := (((hH.sub ((hW t 0).const_mul a)).sub ((hW t 1).const_mul b)).add_const S.C).add
      ((((hI.sub ((hW t 2).const_mul h0)).add_const (h0 ^ 2 / 2)).add_const 1).const_mul Lam)
    refine HasDerivAt.congr_deriv this ?_
    change _ = (S.U1 (W t 0, W t 1) - a) * W' t 0 + (S.U2 (W t 0, W t 1) - b) * W' t 1 +
        Lam * ((sp (W t 2) - h0) * W' t 2)
    ring
  have hexp : ∀ t, HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam)) t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
  have hFd : ∀ t, HasDerivAt (fun t => -(Real.exp (-lam * t) * d2aPsi S Lam a b h0 (W t)))
      (Real.exp (-lam * t) * (lam * d2aPsi S Lam a b h0 (W t) -
        d2adPsi S Lam a b h0 (W t) (W' t))) t := by
    intro t
    convert ((hexp t).mul (hderiv t)).neg using 1
    ring
  have hlim0 : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hl))
  have hlim : Tendsto (fun t => -(Real.exp (-lam * t) * d2aPsi S Lam a b h0 (W t))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-lam * t) * M1) (fun t => ?_)
      (by simpa using hlim0.mul_const M1)
    rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    exact hM1 _ (hmem t)
  have hint : IntegrableOn (fun t => Real.exp (-lam * t) * (lam * d2aPsi S Lam a b h0 (W t) -
      d2adPsi S Lam a b h0 (W t) (W' t))) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).mul_const
      (lam * M1 + M2)) ?_ (Eventually.of_forall fun t => ?_)
    · have h1 : Continuous fun t => d2aPsi S Lam a b h0 (W t) := hPsi.comp hWc
      have h2 : Continuous fun t => d2adPsi S Lam a b h0 (W t) (W' t) :=
        hdPsi.comp (hWc.prodMk hW')
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hM2 (W t, W' t) ⟨hmem t, hmem' t⟩))
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hl]
      gcongr
      exact hM1 _ (hmem t)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hFd 0).continuousAt.continuousWithinAt
    (fun t _ => hFd t) hint hlim]
  have := d2a_psi_nonneg S hL hs (W 0)
  simpa using this

private theorem d2a_mob_bound (p : Params) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
    |p.aCC a b| ≤ M ∧ |p.aCM a b| ≤ M ∧ |p.aMC a b| ≤ M ∧ |p.aMM a b| ≤ M := by
  set K : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
      rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  have hden : ∀ q ∈ K, p.Kcm ^ 2 * p.S1 q.1 q.2 ≠ 0 := fun q hq =>
    (mul_pos (pow_pos p.Kcm_pos 2) (p.S1_pos hq.1 hq.2.1 hq.2.2)).ne'
  have hS1 : Continuous fun q : ℝ × ℝ => p.Kcm ^ 2 * p.S1 q.1 q.2 := by
    unfold Params.S1; fun_prop
  have c1 : ContinuousOn (fun q : ℝ × ℝ => p.aCC q.1 q.2) K := by
    unfold Params.aCC
    exact ContinuousOn.div (by unfold Params.Dcc; fun_prop) hS1.continuousOn hden
  have c2 : ContinuousOn (fun q : ℝ × ℝ => p.aCM q.1 q.2) K := by
    unfold Params.aCM
    exact ContinuousOn.div (by unfold Params.Dcm; fun_prop) hS1.continuousOn hden
  have c3 : ContinuousOn (fun q : ℝ × ℝ => p.aMC q.1 q.2) K := by
    unfold Params.aMC
    exact ContinuousOn.div (by unfold Params.Dmc; fun_prop) hS1.continuousOn hden
  have c4 : ContinuousOn (fun q : ℝ × ℝ => p.aMM q.1 q.2) K := by
    unfold Params.aMM
    exact ContinuousOn.div (by unfold Params.Dmm; fun_prop) hS1.continuousOn hden
  obtain ⟨M1, h1⟩ := hKc.exists_bound_of_continuousOn c1
  obtain ⟨M2, h2⟩ := hKc.exists_bound_of_continuousOn c2
  obtain ⟨M3, h3⟩ := hKc.exists_bound_of_continuousOn c3
  obtain ⟨M4, h4⟩ := hKc.exists_bound_of_continuousOn c4
  refine ⟨|M1| + |M2| + |M3| + |M4|, by positivity, fun a b ha hb hab => ?_⟩
  have hm : (a, b) ∈ K := ⟨ha, hb, hab⟩
  have g1 := (h1 _ hm).trans (le_abs_self _)
  have g2 := (h2 _ hm).trans (le_abs_self _)
  have g3 := (h3 _ hm).trans (le_abs_self _)
  have g4 := (h4 _ hm).trans (le_abs_self _)
  simp only [Real.norm_eq_abs] at g1 g2 g3 g4
  have := abs_nonneg M1
  have := abs_nonneg M2
  have := abs_nonneg M3
  have := abs_nonneg M4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem d2a_flux_bound (p : Params) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin 3)
    (a b h da db dh j : ℝ), (a, b, h) ∈ closedState →
      |Flux p k a b h da db dh j| ≤ C * (|da| + |db| + |dh| + |j|) := by
  obtain ⟨M, hM0, hM⟩ := d2a_mob_bound p
  have h1 := p.αc_pos
  have h2 := p.αm_pos
  have h3 := p.θ_pos
  have h4 := p.hmax_pos
  have h5 := p.χ_pos
  have h6 := p.Dh_pos
  set P : ℝ := 2 * p.αc + p.χ * p.hmax + p.χ + p.θ * p.αm + 2 * p.αm * (1 + p.θ) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨2 * M * P + 1 + p.Dh, by positivity, fun k a b h da db dh j hs => ?_⟩
  obtain ⟨ha, hb, hab, hh⟩ := hs
  simp only at ha hb hab hh
  obtain ⟨m1, m2, m3, m4⟩ := hM a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hden : 1 ≤ 1 + h / p.hmax := le_add_of_nonneg_right (by positivity)
  have hg0 : 0 ≤ p.g h := by unfold Params.g; positivity
  have hg1 : p.g h ≤ p.χ * p.hmax := by
    unfold Params.g
    rw [div_le_iff₀ (by positivity)]
    have : p.χ * p.hmax * (1 + h / p.hmax) = p.χ * p.hmax + p.χ * h := by field_simp
    rw [this]
    have := mul_pos h5 h4
    linarith
  have hd0 : 0 ≤ p.gDeriv h := by unfold Params.gDeriv; positivity
  have hd1 : p.gDeriv h ≤ p.χ := by
    unfold Params.gDeriv
    exact div_le_self h5.le (one_le_pow₀ hden)
  have gC : |p.gradPressureC a h da dh| ≤ P * (|da| + |db| + |dh| + |j|) := by
    unfold Params.gradPressureC
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * p.αc * a + p.g h),
      abs_of_nonneg (by positivity : 0 ≤ a * p.gDeriv h)]
    have q1 : 2 * p.αc * a + p.g h ≤ P := by
      have : 2 * p.αc * a ≤ 2 * p.αc := by nlinarith
      have : 0 ≤ p.χ + p.θ * p.αm + 2 * p.αm * (1 + p.θ) := by positivity
      linarith
    have q2 : a * p.gDeriv h ≤ P := by
      have : a * p.gDeriv h ≤ p.χ := by nlinarith
      have : 0 ≤ 2 * p.αc + p.χ * p.hmax + p.θ * p.αm + 2 * p.αm * (1 + p.θ) := by positivity
      linarith
    calc _ ≤ P * |da| + P * |dh| := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hP0 (abs_nonneg db), mul_nonneg hP0 (abs_nonneg j)]
  have gM : |p.gradPressureM a b da db| ≤ P * (|da| + |db| + |dh| + |j|) := by
    unfold Params.gradPressureM
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (p.θ * p.αm * b ^ 2) da, abs_mul (2 * p.αm * (1 + p.θ * a) * b) db,
      abs_of_nonneg (by positivity : 0 ≤ p.θ * p.αm * b ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 2 * p.αm * (1 + p.θ * a) * b)]
    have q1 : p.θ * p.αm * b ^ 2 ≤ P := by
      have : p.θ * p.αm * b ^ 2 ≤ p.θ * p.αm * 1 := by gcongr; nlinarith
      have : 0 ≤ 2 * p.αc + p.χ * p.hmax + p.χ + 2 * p.αm * (1 + p.θ) := by positivity
      linarith
    have q2 : 2 * p.αm * (1 + p.θ * a) * b ≤ P := by
      have : 2 * p.αm * (1 + p.θ * a) * b ≤ 2 * p.αm * (1 + p.θ * 1) * 1 := by gcongr
      have : 0 ≤ 2 * p.αc + p.χ * p.hmax + p.χ + p.θ * p.αm := by positivity
      linarith
    calc _ ≤ P * |da| + P * |db| := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hP0 (abs_nonneg dh), mul_nonneg hP0 (abs_nonneg j)]
  set Z := |da| + |db| + |dh| + |j| with hZ
  have hj : |j| ≤ Z := by
    have := abs_nonneg da
    have := abs_nonneg db
    have := abs_nonneg dh
    linarith
  have hdh : |dh| ≤ Z := by
    have := abs_nonneg da
    have := abs_nonneg db
    have := abs_nonneg j
    linarith
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hj
  have key : ∀ m1 m2 c : ℝ, |m1| ≤ M → |m2| ≤ M → 0 ≤ c → c ≤ 1 →
      |m1 * p.gradPressureC a h da dh + m2 * p.gradPressureM a b da db - j * c| ≤
        (2 * M * P + 1 + p.Dh) * Z := by
    intro x y c hx hy hc0 hc1
    have e1 : |x * p.gradPressureC a h da dh| ≤ M * (P * Z) := by rw [abs_mul]; gcongr
    have e2 : |y * p.gradPressureM a b da db| ≤ M * (P * Z) := by rw [abs_mul]; gcongr
    have e3 : |j * c| ≤ Z * 1 := by rw [abs_mul, abs_of_nonneg hc0]; gcongr
    have e4 := abs_sub (x * p.gradPressureC a h da dh + y * p.gradPressureM a b da db) (j * c)
    have e5 := abs_add_le (x * p.gradPressureC a h da dh) (y * p.gradPressureM a b da db)
    have e6 := mul_nonneg h6.le hZ0
    linarith
  fin_cases k
  · exact key _ _ a m1 m2 ha ha1
  · exact key _ _ b m3 m4 hb hb1
  · change |p.Dh * dh| ≤ _
    rw [abs_mul, abs_of_pos h6]
    have : 0 ≤ (2 * M * P + 1) * Z := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hdh h6.le]

private theorem d2a_flux_meas {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : Params)
    (k : Fin 3)
    {a b h da db dh j : α → ℝ} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hh : AEMeasurable h μ) (hda : AEMeasurable da μ) (hdb : AEMeasurable db μ)
    (hdh : AEMeasurable dh μ) (hj : AEMeasurable j μ) :
    AEStronglyMeasurable (fun x => Flux p k (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ := by
  refine AEMeasurable.aestronglyMeasurable ?_
  fin_cases k
  · change AEMeasurable (fun x => p.fluxC (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ
    unfold Params.fluxC Params.aCC Params.aCM Params.gradPressureC Params.gradPressureM Params.Dcc
      Params.Dcm Params.S1 Params.g Params.gDeriv
    fun_prop
  · change AEMeasurable (fun x => p.fluxM (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ
    unfold Params.fluxM Params.aMC Params.aMM Params.gradPressureC Params.gradPressureM Params.Dmc
      Params.Dmm Params.S1 Params.g Params.gDeriv
    fun_prop
  · change AEMeasurable (fun x => p.Dh * dh x) μ
    fun_prop

private theorem d2a_comb {N n : ℕ} {μ : Measure (E N)} [SFinite μ] {ρ : Measure ℝ}
    [IsFiniteMeasure ρ]
    {f : ℕ → E N → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hfm : ∀ k, Measurable (f k))
    {c : ℝ → Fin n → Fin 3 → ℝ} (hc : ∀ i k, Continuous fun t => c t i k) {K : ℝ}
    (hK : ∀ t i k, |c t i k| ≤ K) (k : Fin 3) :
    Measurable (fun q : ℝ × E N => comb f (c q.1) k q.2) ∧
      MemLp (fun q : ℝ × E N => comb f (c q.1) k q.2) 2 (ρ.prod μ) := by
  have hm : ∀ i : Fin n, Measurable (fun q : ℝ × E N => c q.1 i k * f i q.2) := fun i =>
    ((hc i k).measurable.comp measurable_fst).mul ((hfm i).comp measurable_snd)
  refine ⟨?_, ?_⟩
  · unfold comb
    exact Finset.measurable_sum _ fun i _ => hm i
  · unfold comb
    refine memLp_finsetSum _ fun i _ => ?_
    refine ((hf i).comp_snd ρ).of_le_mul (c := K) (hm i).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    gcongr
    exact hK _ _ _

private theorem d2a_Uv_meas {p : Params} (S : Entropy p) (k : Fin 3) : Continuous (S.Uv k) := by
  have hsp : Continuous sp := contDiff_sp.continuous
  have hU1 := S.U1_smooth.continuous
  have hU2 := S.U2_smooth.continuous
  fin_cases k
  · change Continuous fun w : Fin 3 → ℝ => S.U1 (w 0, w 1)
    fun_prop
  · change Continuous fun w : Fin 3 → ℝ => S.U2 (w 0, w 1)
    fun_prop
  · change Continuous fun w : Fin 3 → ℝ => sp (w 2)
    fun_prop

private theorem d2a_dUv_meas {p : Params} (S : Entropy p) (k : Fin 3) :
    Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => S.dUv k q.1 q.2 := by
  have hU1 := S.U1_smooth.continuous_fderiv one_ne_zero
  have hU2 := S.U2_smooth.continuous_fderiv one_ne_zero
  fin_cases k
  · change Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      fderiv ℝ S.U1 (q.1 0, q.1 1) (q.2 0, q.2 1)
    exact (hU1.comp (by fun_prop : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (q.1 0, q.1 1))).clm_apply (by fun_prop)
  · change Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      fderiv ℝ S.U2 (q.1 0, q.1 1) (q.2 0, q.2 1)
    exact (hU2.comp (by fun_prop : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (q.1 0, q.1 1))).clm_apply (by fun_prop)
  · change Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Real.exp (q.1 2) / (1 + Real.exp (q.1 2)) * q.2 2
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_) (by fun_prop)
    positivity

private theorem d2a_Uv_bound {p : Params} (S : Entropy p) (k : Fin 3) (w : Fin 3 → ℝ) :
    ‖S.Uv k w‖ ≤ ‖w 2‖ + 1 := by
  have u1 := S.U1_pos (w 0, w 1)
  have u2 := S.U2_pos (w 0, w 1)
  have u3 := S.sum_lt (w 0, w 1)
  have h := norm_nonneg (w 2)
  fin_cases k
  · change ‖S.U1 (w 0, w 1)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos u1]; linarith
  · change ‖S.U2 (w 0, w 1)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos u2]; linarith
  · change ‖sp (w 2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (sp_pos _)]; exact d2a_sp_le _

private theorem d2a_dUv_bound {p : Params} (S : Entropy p) (k : Fin 3) (w d : Fin 3 → ℝ) :
    ‖S.dUv k w d‖ ≤ |S.B| * (‖d 0‖ + ‖d 1‖) + ‖d 2‖ := by
  have hpr : ‖((d 0, d 1) : ℝ × ℝ)‖ ≤ ‖d 0‖ + ‖d 1‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hB := abs_nonneg S.B
  fin_cases k
  · change ‖fderiv ℝ S.U1 (w 0, w 1) (d 0, d 1)‖ ≤ _
    refine (ContinuousLinearMap.le_of_opNorm_le_of_le _
      ((S.U1_deriv _).trans (le_abs_self _)) hpr).trans (le_add_of_nonneg_right (norm_nonneg _))
  · change ‖fderiv ℝ S.U2 (w 0, w 1) (d 0, d 1)‖ ≤ _
    refine (ContinuousLinearMap.le_of_opNorm_le_of_le _
      ((S.U2_deriv _).trans (le_abs_self _)) hpr).trans (le_add_of_nonneg_right (norm_nonneg _))
  · change ‖Real.exp (w 2) / (1 + Real.exp (w 2)) * d 2‖ ≤ _
    have he := Real.exp_pos (w 2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (w 2) / (1 + Real.exp (w 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : Real.exp (w 2) / (1 + Real.exp (w 2)) * ‖d 2‖ ≤ 1 * ‖d 2‖ := by gcongr
    have h3 : 0 ≤ |S.B| * (‖d 0‖ + ‖d 1‖) := by positivity
    linarith

private theorem d2a_state {p : Params} (S : Entropy p) (w : Fin 3 → ℝ) :
    (S.Uv 0 w, S.Uv 1 w, S.Uv 2 w) ∈ closedState :=
  ⟨(S.U1_pos _).le, (S.U2_pos _).le, (S.sum_lt _).le, (sp_pos _).le⟩

private theorem d2a_Hs_deriv_bound {p : Params} (S : Entropy p) (w : ℝ × ℝ) : ‖fderiv ℝ S.Hs w‖ ≤
    2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun d => ?_
  rw [S.Hs_deriv]
  have u1 := S.U1_pos w
  have u2 := S.U2_pos w
  have u3 := S.sum_lt w
  have h1 := norm_fst_le d
  have h2 := norm_snd_le d
  have h0 := norm_nonneg d
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (S.U1 w), Real.norm_eq_abs (S.U2 w), abs_of_pos u1,
    abs_of_pos u2]
  have e1 : S.U1 w * ‖d.1‖ ≤ 1 * ‖d‖ := by gcongr; linarith
  have e2 : S.U2 w * ‖d.2‖ ≤ 1 * ‖d‖ := by gcongr; linarith
  linarith

/-- Integrability of the relative entropy density of `L²` states. -/
private theorem d2a_psi_integrable {p : Params} (S : Entropy p) (Lam : ℝ) {α : Type*}
    [MeasurableSpace α]
    {R : Measure α} [IsFiniteMeasure R] {v w d : α → Fin 3 → ℝ}
    (hv : ∀ k, MemLp (fun q => v q k) 2 R) (hwm : ∀ k, Measurable fun q => w q k)
    (hw : ∀ k, MemLp (fun q => w q k) 2 R) (hd : ∀ k, MemLp (fun q => d q k) 2 R)
    (hU : ∀ k, MemLp (fun q => S.Uv k (w q)) 2 R) (lam : ℝ) :
    Integrable (fun q => lam * d2aPsi S Lam (v q 0) (v q 1) (v q 2) (w q) -
      d2adPsi S Lam (v q 0) (v q 1) (v q 2) (w q) (d q)) R := by
  obtain ⟨C3, hC3⟩ := spI_legendre
  have hHs : Integrable (fun q => S.Hs (w q 0, w q 1)) R := by
    have hg : Integrable (fun q => ‖w q 0‖ + ‖w q 1‖ + |S.C|) R :=
      (((hw 0).integrable one_le_two).norm.add ((hw 1).integrable one_le_two).norm).add
        (integrable_const _)
    refine Integrable.mono' hg ?_ (Eventually.of_forall fun q => ?_)
    · exact (S.Hs_smooth.continuous.measurable.comp
        ((hwm 0).prodMk (hwm 1))).aestronglyMeasurable
    · have h1 := S.fenchel (w q 0, w q 1) 0 0 le_rfl le_rfl (by norm_num)
      have h2 := S.legendre (w q 0, w q 1)
      have u1 := S.U1_pos (w q 0, w q 1)
      have u2 := S.U2_pos (w q 0, w q 1)
      have u3 := S.sum_lt (w q 0, w q 1)
      have e1 : S.U1 (w q 0, w q 1) * w q 0 ≤ 1 * |w q 0| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_of_pos u1]; gcongr; linarith)
      have e2 : S.U2 (w q 0, w q 1) * w q 1 ≤ 1 * |w q 1| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_of_pos u2]; gcongr; linarith)
      simp only [Real.norm_eq_abs] at *
      have := le_abs_self S.C
      have := abs_nonneg (w q 0)
      have := abs_nonneg (w q 1)
      rw [abs_le]
      constructor <;> linarith
  have hspI : Integrable (fun q => spI (w q 2)) R := by
    have hg : Integrable (fun q => w q 2 * w q 2 + ‖w q 2‖ + (|C3| + 1)) R :=
      (((hw 2).integrable_mul (hw 2)).add ((hw 2).integrable one_le_two).norm).add
        (integrable_const _)
    refine Integrable.mono' hg ?_ (Eventually.of_forall fun q => ?_)
    · have hc : Continuous spI :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_spI t).continuousAt
      exact (hc.measurable.comp (hwm 2)).aestronglyMeasurable
    · have h1 := spI_fenchel (w q 2) 0 le_rfl
      have h2 := hC3 (w q 2)
      have h3 := d2a_sp_le (w q 2)
      have h4 := sp_pos (w q 2)
      have e1 : sp (w q 2) * w q 2 ≤ (|w q 2| + 1) * |w q 2| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_of_pos h4]; gcongr)
      have e2 := abs_mul_abs_self (w q 2)
      have := le_abs_self C3
      have := abs_nonneg (w q 2)
      have := abs_nonneg C3
      have := sq_nonneg (sp (w q 2))
      have := mul_self_nonneg (w q 2)
      simp only [Real.norm_eq_abs] at *
      rw [abs_le]
      constructor <;> nlinarith
  have m1 : ∀ k, Integrable (fun q => v q k * w q k) R := fun k => (hv k).integrable_mul (hw k)
  have m2 : Integrable (fun q => v q 2 * v q 2) R := (hv 2).integrable_mul (hv 2)
  have m3 : ∀ k, Integrable (fun q => (S.Uv k (w q) - v q k) * d q k) R := fun k =>
    ((hU k).sub (hv k)).integrable_mul (hd k)
  have hP : Integrable (fun q => d2aPsi S Lam (v q 0) (v q 1) (v q 2) (w q)) R := by
    have := (((hHs.sub (m1 0)).sub (m1 1)).add (integrable_const S.C)).add
      ((((hspI.sub (m1 2)).add (m2.div_const 2)).add (integrable_const 1)).const_mul Lam)
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [d2aPsi, Pi.add_apply, Pi.sub_apply]
    ring
  have hdP : Integrable (fun q => d2adPsi S Lam (v q 0) (v q 1) (v q 2) (w q) (d q)) R := by
    have := ((m3 0).add (m3 1)).add ((m3 2).const_mul Lam)
    exact this
  exact (hP.const_mul lam).sub hdP

private theorem d2a_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α}
    {μ : Measure β} [SFinite ρ] [SFinite μ] (w : Fin 3 → ℝ) {T F R : Fin 3 → α × β → ℝ}
    (iT : ∀ k, Integrable (T k) (ρ.prod μ)) (iF : ∀ k, Integrable (F k) (ρ.prod μ))
    (iR : ∀ k, Integrable (R k) (ρ.prod μ)) :
    Integrable (fun q => ∑ k, w k * (T k q + F k q - R k q)) (ρ.prod μ) ∧
    ∫ q, ∑ k, w k * (T k q + F k q - R k q) ∂(ρ.prod μ) =
      ∫ t, ∑ k, w k * ((∫ x, T k (t, x) ∂μ) + (∫ x, F k (t, x) ∂μ) - ∫ x, R k (t, x) ∂μ) ∂ρ := by
  have hI : Integrable (fun q => ∑ k, w k * (T k q + F k q - R k q)) (ρ.prod μ) :=
    integrable_finsetSum _ fun k _ => (((iT k).add (iF k)).sub (iR k)).const_mul _
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  refine integral_congr_ae ?_
  have a1 := ae_all_iff.2 fun k => (iT k).prod_right_ae
  have a2 := ae_all_iff.2 fun k => (iF k).prod_right_ae
  have a3 := ae_all_iff.2 fun k => (iR k).prod_right_ae
  filter_upwards [a1, a2, a3] with t h1 h2 h3
  have h4 : ∀ k, Integrable (fun x => T k (t, x) + F k (t, x)) μ := fun k => (h1 k).add (h2 k)
  have h5 : ∀ k, Integrable (fun x => w k * (T k (t, x) + F k (t, x) - R k (t, x))) μ := fun k =>
    ((h4 k).sub (h3 k)).const_mul _
  rw [integral_finsetSum _ fun k _ => h5 k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_sub (h4 k) (h3 k), integral_add (h1 k) (h2 k)]

private theorem d2a_split_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    {ρ : Measure α} {μ : Measure β} [SFinite ρ] [SFinite μ] {A : Fin 3 → α × β → ℝ}
    {B : Fin 3 → ι → α × β → ℝ}
    (iA : ∀ k, Integrable (A k) (ρ.prod μ)) (iB : ∀ k i, Integrable (B k i) (ρ.prod μ)) :
    Integrable (fun q => ∑ k, (A k q + ∑ i, B k i q)) (ρ.prod μ) ∧
    ∫ q, ∑ k, (A k q + ∑ i, B k i q) ∂(ρ.prod μ) =
      ∫ t, ∑ k, ((∫ x, A k (t, x) ∂μ) + ∑ i, ∫ x, B k i (t, x) ∂μ) ∂ρ := by
  have hI : Integrable (fun q => ∑ k, (A k q + ∑ i, B k i q)) (ρ.prod μ) :=
    integrable_finsetSum _ fun k _ => (iA k).add (integrable_finsetSum _ fun i _ => iB k i)
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  refine integral_congr_ae ?_
  have a1 := ae_all_iff.2 fun k => (iA k).prod_right_ae
  have a2 := ae_all_iff.2 fun k => ae_all_iff.2 fun i => (iB k i).prod_right_ae
  filter_upwards [a1, a2] with t h1 h2
  have h3 : ∀ k, Integrable (fun x => ∑ i, B k i (t, x)) μ := fun k =>
    integrable_finsetSum _ fun i _ => h2 k i
  have h4 : ∀ k, Integrable (fun x => A k (t, x) + ∑ i, B k i (t, x)) μ := fun k =>
    (h1 k).add (h3 k)
  rw [integral_finsetSum _ fun k _ => h4 k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (h1 k) (h3 k), integral_finsetSum _ fun i _ => h2 k i]

private theorem energy_smooth {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    (hs0 : ∀ᵐ x ∂(volume.restrict Ω), (u0 0 x, u0 1 x, u0 2 x) ∈ closedState) :
    ∃ lam Lam δ C : ℝ, 0 < lam ∧ 0 < Lam ∧ 0 < δ ∧
      ∀ (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ), (∀ k, IsH1 Ω (e k) (De k)) →
      (∀ k, Measurable (e k)) → (∀ k i, Measurable (De k i)) →
      ∀ J : ℝ → Fin N → E N → ℝ, TotalFluxAdmissible Ω J →
      (∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (Qinf Ω)) →
      ∀ (n : ℕ) (c0 : Fin n → Fin 3 → ℝ) (b : ℝ → Fin n → Fin 3 → ℝ), Continuous b →
      HasCompactSupport b →
        δ * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (cpath c0 b) t) - C ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
            aform S Ω fc fm fh J u0 e De lam Lam (cpath c0 b) (cpath c0 b t) (b t) t := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨C1, hC1⟩ := reaction_bound S hf
  obtain ⟨C2, hC2⟩ := reaction_h S hf
  obtain ⟨C3, hC3⟩ := spI_legendre
  have hδ := S.δ_pos
  have hDh := p.Dh_pos
  set Lam : ℝ := (|S.C| + S.δ) / p.Dh with hLdef
  have hL0 : 0 < Lam := by positivity
  have hLam : S.C + S.δ ≤ Lam * p.Dh := by
    rw [hLdef, div_mul_cancel₀ _ hDh.ne']
    linarith [le_abs_self S.C]
  set lam : ℝ := 4 * (|C1| + Lam * |C2| + S.δ) / Lam with hldef
  have hl0 : 0 < lam := by positivity
  have hlam : |C1| + Lam * |C2| + S.δ ≤ lam * Lam / 4 := by
    rw [hldef, div_mul_cancel₀ _ hL0.ne']
    linarith
  have hC1' : ∀ (w : ℝ × ℝ) (h : ℝ), 0 ≤ h →
      fc (S.U1 w, S.U2 w, h) * w.1 + fm (S.U1 w, S.U2 w, h) * w.2 ≤ |C1| * (1 + h) :=
    fun w h hh => (hC1 w h hh).trans (by gcongr; exact le_abs_self _)
  have hC2' : ∀ (w : ℝ × ℝ) (z : ℝ), fh (S.U1 w, S.U2 w, sp z) * z ≤ |C2| * (1 + sp z ^ 2) :=
    fun w z => (hC2 w z).trans (by gcongr; exact le_abs_self _)
  have := d2a_rho_finite hl0
  set μ : Measure (E N) := volume.restrict Ω with hμ
  set ρ : Measure ℝ := d2aRho lam with hρ
  set Kf : ℝ × E N → ℝ := fun q => 2 * S.δ + lam * (2 * S.C + Lam * (C3 + 1)) + 2 * |C1| +
    Lam * |C2| + lam * Lam / 2 * u0 2 q.2 ^ 2 with hKf
  refine ⟨lam, Lam, S.δ, ∫ q, Kf q ∂(ρ.prod μ), hl0, hL0, hδ, ?_⟩
  intro e De he hem hDem J hJ hJ2 n c0 b hb hbc
  obtain ⟨hder, K, hK0, hKb⟩ := d2a_path c0 hb hbc
  have hcc : ∀ i k, Continuous fun t => cpath c0 b t i k := fun i k =>
    continuous_iff_continuousAt.2 fun t => (hder t i k).continuousAt
  have hbcc : ∀ i k, Continuous fun t => b t i k := fun i k => by fun_prop
  -- the state variables, their time derivatives and gradients
  set W : ℝ × E N → Fin 3 → ℝ := fun q l => comb e (cpath c0 b q.1) l q.2 with hW
  set W' : ℝ × E N → Fin 3 → ℝ := fun q l => comb e (b q.1) l q.2 with hW'
  set DW : ℝ × E N → Fin N → Fin 3 → ℝ :=
    fun q i l => comb (fun m => De m i) (cpath c0 b q.1) l q.2 with hDW
  have wW : ∀ l, Measurable (fun q => W q l) ∧ MemLp (fun q => W q l) 2 (ρ.prod μ) := fun l =>
    d2a_comb (fun k => (he k).1) hem hcc (fun t i k => (hKb t i k).1) l
  have wW' : ∀ l, Measurable (fun q => W' q l) ∧ MemLp (fun q => W' q l) 2 (ρ.prod μ) := fun l =>
    d2a_comb (fun k => (he k).1) hem hbcc (fun t i k => (hKb t i k).2) l
  have wDW : ∀ i l, Measurable (fun q => DW q i l) ∧ MemLp (fun q => DW q i l) 2 (ρ.prod μ) :=
    fun i l => d2a_comb (fun k => ((he k).2 i).1) (fun k => hDem k i) hcc
      (fun t i k => (hKb t i k).1) l
  have hWm : Measurable W := measurable_pi_iff.2 fun l => (wW l).1
  have hDWm : ∀ i, Measurable fun q => DW q i := fun i => measurable_pi_iff.2 fun l => (wDW i l).1
  have hv : ∀ k, MemLp (fun q : ℝ × E N => u0 k q.2) 2 (ρ.prod μ) := fun k => (hu0 k).comp_snd ρ
  have hUm : ∀ k, Measurable fun q => S.Uv k (W q) := fun k =>
    (d2a_Uv_meas S k).measurable.comp hWm
  have hU : ∀ k, MemLp (fun q => S.Uv k (W q)) 2 (ρ.prod μ) := fun k =>
    MemLp.mono' ((wW 2).2.norm.add (memLp_const (1 : ℝ))) (hUm k).aestronglyMeasurable
      (Eventually.of_forall fun q => d2a_Uv_bound S k (W q))
  have hdUm : ∀ k i, Measurable fun q => S.dUv k (W q) (DW q i) := fun k i =>
    (d2a_dUv_meas S k).measurable.comp (hWm.prodMk (hDWm i))
  have hdU : ∀ k i, MemLp (fun q => S.dUv k (W q) (DW q i)) 2 (ρ.prod μ) := fun k i =>
    MemLp.mono' ((((wDW i 0).2.norm.add (wDW i 1).2.norm).const_mul |S.B|).add
      (wDW i 2).2.norm) (hdUm k i).aestronglyMeasurable
      (Eventually.of_forall fun q => d2a_dUv_bound S k (W q) (DW q i))
  have hρle := d2a_rho_le hl0
  have hJR : ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (ρ.prod μ) := fun i =>
    (hJ2 i).mono_measure (Measure.prod_mono hρle le_rfl)
  obtain ⟨Cf, hCf0, hCf⟩ := d2a_flux_bound p
  have hFl : ∀ k i, MemLp (fun q : ℝ × E N => Flux p k (S.Uv 0 (W q)) (S.Uv 1 (W q))
      (S.Uv 2 (W q)) (S.dUv 0 (W q) (DW q i)) (S.dUv 1 (W q) (DW q i)) (S.dUv 2 (W q) (DW q i))
      (J q.1 i q.2)) 2 (ρ.prod μ) := fun k i =>
    MemLp.mono' ((((hdU 0 i).norm.add (hdU 1 i).norm).add ((hdU 2 i).norm)).add
        (hJR i).norm |>.const_mul Cf)
      (d2a_flux_meas p k (hUm 0).aemeasurable (hUm 1).aemeasurable (hUm 2).aemeasurable
        (hdUm 0 i).aemeasurable (hdUm 1 i).aemeasurable (hdUm 2 i).aemeasurable
        (hJR i).aestronglyMeasurable.aemeasurable)
      (Eventually.of_forall fun q => hCf k _ _ _ _ _ _ _ (d2a_state S (W q)))
  have hRe : ∀ k, MemLp (fun q : ℝ × E N =>
      Reac fc fm fh k (S.Uv 0 (W q), S.Uv 1 (W q), S.Uv 2 (W q))) 2 (ρ.prod μ) := fun k =>
    reac_memLp hf k (Eventually.of_forall fun q => d2a_state S (W q))
      (hUm 0).aestronglyMeasurable (hUm 1).aestronglyMeasurable (hU 2)
  -- the pieces of the integrand
  have iT : ∀ k, Integrable (fun q : ℝ × E N =>
      (S.Uv k (W q) - u0 k q.2) * (lam * W q k - W' q k)) (ρ.prod μ) := fun k =>
    ((hU k).sub (hv k)).integrable_mul (((wW k).2.const_mul lam).sub (wW' k).2)
  have iF : ∀ k, Integrable (fun q : ℝ × E N => ∑ i, Flux p k (S.Uv 0 (W q)) (S.Uv 1 (W q))
      (S.Uv 2 (W q)) (S.dUv 0 (W q) (DW q i)) (S.dUv 1 (W q) (DW q i)) (S.dUv 2 (W q) (DW q i))
      (J q.1 i q.2) * DW q i k) (ρ.prod μ) := fun k =>
    integrable_finsetSum _ fun i _ => (hFl k i).integrable_mul (wDW i k).2
  have iR : ∀ k, Integrable (fun q : ℝ × E N =>
      Reac fc fm fh k (S.Uv 0 (W q), S.Uv 1 (W q), S.Uv 2 (W q)) * W q k) (ρ.prod μ) := fun k =>
    (hRe k).integrable_mul (wW k).2
  have iU : ∀ k, Integrable (fun q : ℝ × E N => S.Uv k (W q) ^ 2) (ρ.prod μ) := fun k =>
    (hU k).integrable_sq
  have idU : ∀ k i, Integrable (fun q : ℝ × E N => S.dUv k (W q) (DW q i) ^ 2) (ρ.prod μ) :=
    fun k i => (hdU k i).integrable_sq
  have iJ : ∀ i, Integrable (fun q : ℝ × E N =>
      J q.1 i q.2 * fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)) (ρ.prod μ) := by
    intro i
    have hHc := S.Hs_smooth.continuous_fderiv one_ne_zero
    have hmeas : Measurable fun q : ℝ × E N =>
        fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1) := by
      have hc : Continuous fun r : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ S.Hs r.1 r.2 :=
        (hHc.comp continuous_fst).clm_apply continuous_snd
      exact hc.measurable.comp (((wW 0).1.prodMk (wW 1).1).prodMk
        ((wDW i 0).1.prodMk (wDW i 1).1))
    have hdom : ∀ q : ℝ × E N, ‖fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)‖ ≤
        2 * (‖DW q i 0‖ + ‖DW q i 1‖) := by
      intro q
      refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (d2a_Hs_deriv_bound S _) ?_
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hmem : MemLp (fun q : ℝ × E N => fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)) 2
        (ρ.prod μ) :=
      MemLp.mono' (((wDW i 0).2.norm.add (wDW i 1).2.norm).const_mul 2)
        hmeas.aestronglyMeasurable (Eventually.of_forall hdom)
    exact (hJR i).integrable_mul hmem
  have iPsi := d2a_psi_integrable S Lam (R := ρ.prod μ) (v := fun q k => u0 k q.2) (w := W)
    (d := W') hv (fun k => (wW k).1) (fun k => (wW k).2) (fun k => (wW' k).2) hU lam
  have iK : Integrable Kf (ρ.prod μ) :=
    (integrable_const _).add ((hv 2).integrable_sq.const_mul _)
  -- the sections
  obtain ⟨iG, hR1⟩ := d2a_split (wt Lam) iT iF iR
  obtain ⟨iE, hR2⟩ := d2a_split_sum iU idU
  have hR1' : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
      aform S Ω fc fm fh J u0 e De lam Lam (cpath c0 b) (cpath c0 b t) (b t) t =
      ∫ t, ∑ k, wt Lam k * ((∫ x, (S.Uv k (W (t, x)) - u0 k x) *
        (lam * W (t, x) k - W' (t, x) k) ∂μ) + (∫ x, ∑ i, Flux p k (S.Uv 0 (W (t, x)))
        (S.Uv 1 (W (t, x))) (S.Uv 2 (W (t, x))) (S.dUv 0 (W (t, x)) (DW (t, x) i))
        (S.dUv 1 (W (t, x)) (DW (t, x) i)) (S.dUv 2 (W (t, x)) (DW (t, x) i)) (J t i x) *
        DW (t, x) i k ∂μ) - ∫ x, Reac fc fm fh k (S.Uv 0 (W (t, x)), S.Uv 1 (W (t, x)),
        S.Uv 2 (W (t, x))) * W (t, x) k ∂μ) ∂ρ := by
    rw [d2a_rho_integral]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    unfold aform
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold gpair
    rw [sub_add_eq_sub_sub, sub_neg_eq_add]
    rfl
  have hR2' : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (cpath c0 b) t =
      ∫ t, ∑ k, ((∫ x, S.Uv k (W (t, x)) ^ 2 ∂μ) +
        ∑ i, ∫ x, S.dUv k (W (t, x)) (DW (t, x) i) ^ 2 ∂μ) ∂ρ := by
    rw [d2a_rho_integral]
    rfl
  have hR3 : ∫ q, ∑ i, J q.1 i q.2 * fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)
      ∂(ρ.prod μ) = 0 := by
    rw [integral_prod _ (integrable_finsetSum _ fun i _ => iJ i)]
    refine integral_eq_zero_of_ae ?_
    have hac : ρ ≪ volume.restrict (Ioi (0 : ℝ)) := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le hJ.2] with t ht
    have h0 := isH1_comb hΩo he (cpath c0 b t) 0
    have h1 := isH1_comb hΩo he (cpath c0 b t) 1
    have hc := chain_rule hΩo hΩb h0 h1 S.Hs_smooth (d2a_Hs_deriv_bound S)
    exact ht.2 _ _ hc.1 hc.2
  have hR4 : 0 ≤ ∫ q : ℝ × E N, (lam * d2aPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) -
      d2adPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) (W' q)) ∂(ρ.prod μ) := by
    rw [integral_prod_symm _ iPsi]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hs0] with x hx
    refine d2a_time S hL0 hl0 hx (W := fun t => W (t, x)) (W' := fun t => W' (t, x))
      (K := K * ∑ i : Fin n, |e i x|) ?_ ?_ ?_ ?_
    · intro t k
      simp only [hW, hW', comb]
      exact HasDerivAt.fun_sum fun i _ => (hder t i k).mul_const _
    · simp only [hW', comb]
      fun_prop
    · intro t k
      simp only [hW, comb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      gcongr
      exact (hKb t i k).1
    · intro t k
      simp only [hW', comb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      gcongr
      exact (hKb t i k).2
  rw [hR1', hR2', ← hR1, ← hR2]
  have iJs : Integrable (fun q : ℝ × E N =>
      ∑ i, J q.1 i q.2 * fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)) (ρ.prod μ) :=
    integrable_finsetSum _ fun i _ => iJ i
  have i1 : Integrable (fun q : ℝ × E N => S.δ * ∑ k, (S.Uv k (W q) ^ 2 +
      ∑ i, S.dUv k (W q) (DW q i) ^ 2) +
      (lam * d2aPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) -
      d2adPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) (W' q))) (ρ.prod μ) :=
    (iE.const_mul S.δ).add iPsi
  have i2 : Integrable (fun q : ℝ × E N => S.δ * ∑ k, (S.Uv k (W q) ^ 2 +
      ∑ i, S.dUv k (W q) (DW q i) ^ 2) +
      (lam * d2aPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) -
      d2adPsi S Lam (u0 0 q.2) (u0 1 q.2) (u0 2 q.2) (W q) (W' q)) -
      ∑ i, J q.1 i q.2 * fderiv ℝ S.Hs (W q 0, W q 1) (DW q i 0, DW q i 1)) (ρ.prod μ) :=
    i1.sub iJs
  have hmono := integral_mono (i2.sub iK) iG (fun q =>
    d2a_point S hC1' hC2' hC3 (abs_nonneg C1) hLam hL0 hl0 hlam (fun k => u0 k q.2)
      (W q) (W' q) (DW q) (fun i => J q.1 i q.2))
  rw [integral_sub' i2 iK, integral_sub i1 iJs, integral_add (iE.const_mul S.δ) iPsi,
    integral_const_mul, hR3] at hmono
  refine le_trans ?_ hmono
  linarith

end

/-! ### Continuity of the regularized problem -/

section

private theorem d2c_time_int {lam : ℝ} (h : 0 < lam) :
    Integrable (fun t : ℝ => Real.exp (-lam * t) * (1 + t) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := by
  set r := min 1 (lam / 4) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ lam / 4 := min_le_right _ _
  have h1 : Integrable (fun t : ℝ => (1 / r) ^ 2 * Real.exp (-(lam / 2) * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < lam / 2)).const_mul _
  refine h1.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have h2 : 1 + t ≤ 1 / r * Real.exp (r * t) := by
    have h3 := Real.add_one_le_exp (r * t)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr0, one_mul]
    nlinarith
  have h4 : (1 + t) ^ 2 ≤ (1 / r * Real.exp (r * t)) ^ 2 := by gcongr
  have h5 : Real.exp (r * t) ^ 2 ≤ Real.exp (lam / 2 * t) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-lam * t) * (1 + t) ^ 2 ≤
        Real.exp (-lam * t) * (1 / r * Real.exp (r * t)) ^ 2 := by gcongr
    _ = (1 / r) ^ 2 * (Real.exp (-lam * t) * Real.exp (r * t) ^ 2) := by ring
    _ ≤ (1 / r) ^ 2 * (Real.exp (-lam * t) * Real.exp (lam / 2 * t)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem d2c_dom {N : ℕ} {Ω : Set (E N)} {lam : ℝ} (h : 0 < lam) {g : E N → ℝ}
    (hg : Integrable g (volume.restrict Ω)) :
    Integrable (fun q : ℝ × E N => Real.exp (-lam * q.1) * (1 + q.1) ^ 2 * g q.2) (Qinf Ω) :=
  (d2c_time_int h).mul_prod hg

private theorem d2c_domL2 {N : ℕ} {Ω : Set (E N)} {lam : ℝ} (h : 0 < lam) {g : E N → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun q : ℝ × E N => Real.exp (-lam * q.1) * (1 + q.1) * g q.2) 2 (Qinf Ω) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × E N => Real.exp (-lam * q.1) * (1 + q.1) * g q.2)
      (Qinf Ω) := by
    refine AEStronglyMeasurable.mul (by fun_prop) ?_
    exact hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  refine (d2c_dom (lam := 2 * lam) (by positivity) hg.integrable_sq).congr ?_
  refine Eventually.of_forall fun q => ?_
  have : Real.exp (-(2 * lam) * q.1) = Real.exp (-lam * q.1) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [this]
  ring

/-- Integrability of a sequence and its limit, with convergence of the integrals. -/
private def d2c_T {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : ℕ → α → ℝ) (f0 : α → ℝ)
    : Prop :=
  (∀ m, Integrable (f m) μ) ∧ Integrable f0 μ ∧
    Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 (∫ x, f0 x ∂μ))

private theorem d2c_T.add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : ℕ → α → ℝ}
    {f0 g0 : α → ℝ} (hf : d2c_T μ f f0) (hg : d2c_T μ g g0) :
    d2c_T μ (fun m x => f m x + g m x) (fun x => f0 x + g0 x) := by
  refine ⟨fun m => (hf.1 m).add (hg.1 m), hf.2.1.add hg.2.1, ?_⟩
  simp only [fun m => integral_add (hf.1 m) (hg.1 m), integral_add hf.2.1 hg.2.1]
  exact hf.2.2.add hg.2.2

private theorem d2c_T.sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : ℕ → α → ℝ}
    {f0 g0 : α → ℝ} (hf : d2c_T μ f f0) (hg : d2c_T μ g g0) :
    d2c_T μ (fun m x => f m x - g m x) (fun x => f0 x - g0 x) := by
  refine ⟨fun m => (hf.1 m).sub (hg.1 m), hf.2.1.sub hg.2.1, ?_⟩
  simp only [fun m => integral_sub (hf.1 m) (hg.1 m), integral_sub hf.2.1 hg.2.1]
  exact hf.2.2.sub hg.2.2

private theorem d2c_T.sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → ℕ → α → ℝ} {f0 : ι → α → ℝ} (hf : ∀ i, d2c_T μ (f i) (f0 i)) :
    d2c_T μ (fun m x => ∑ i ∈ s, f i m x) (fun x => ∑ i ∈ s, f0 i x) := by
  refine ⟨fun m => integrable_finsetSum _ fun i _ => (hf i).1 m,
    integrable_finsetSum _ fun i _ => (hf i).2.1, ?_⟩
  have h1 : ∀ m, ∫ x, ∑ i ∈ s, f i m x ∂μ = ∑ i ∈ s, ∫ x, f i m x ∂μ := fun m =>
    integral_finsetSum _ fun i _ => (hf i).1 m
  have h2 : ∫ x, ∑ i ∈ s, f0 i x ∂μ = ∑ i ∈ s, ∫ x, f0 i x ∂μ :=
    integral_finsetSum _ fun i _ => (hf i).2.1
  simp only [h1, h2]
  exact tendsto_finsetSum _ fun i _ => (hf i).2.2

private theorem d2c_dct {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {f0 G : α → ℝ}
    (hf : ∀ m, AEStronglyMeasurable (f m) μ) (hG : Integrable G μ)
    (hb : ∀ m, ∀ᵐ x ∂μ, |f m x| ≤ G x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun m => f m x) atTop (𝓝 (f0 x))) : d2c_T μ f f0 := by
  have h0 : AEStronglyMeasurable f0 μ := aestronglyMeasurable_of_tendsto_ae atTop hf hl
  refine ⟨fun m => hG.mono' (hf m) (hb m), hG.mono' h0 ?_,
    tendsto_integral_of_dominated_convergence G hf hG hb hl⟩
  filter_upwards [hl, ae_all_iff.2 hb] with x hx hbx
  exact le_of_tendsto hx.abs (Eventually.of_forall hbx)

private theorem d2c_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h2 : (ENNReal.ofReal 2) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    (Real.HolderConjugate.two_two) (by rw [h2]; exact hf) (by rw [h2]; exact hg)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans ?_ h
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  simp only [abs_mul]

private theorem d2c_pair {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : ℕ → α → ℝ}
    {f0 g0 G : α → ℝ} (hf : ∀ m, MemLp (f m) 2 μ) (hf0 : MemLp f0 2 μ)
    (hlim : Tendsto (fun m => ∫ x, (f m x - f0 x) ^ 2 ∂μ) atTop (𝓝 0))
    (hg : ∀ m, AEStronglyMeasurable (g m) μ) (hG : MemLp G 2 μ)
    (hb : ∀ m, ∀ᵐ x ∂μ, |g m x| ≤ G x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun m => g m x) atTop (𝓝 (g0 x))) :
    d2c_T μ (fun m x => f m x * g m x) (fun x => f0 x * g0 x) := by
  have h0 : AEStronglyMeasurable g0 μ := aestronglyMeasurable_of_tendsto_ae atTop hg hl
  have hgm : ∀ m, MemLp (g m) 2 μ := fun m => hG.mono' (hg m) (hb m)
  have hb0 : ∀ᵐ x ∂μ, |g0 x| ≤ G x := by
    filter_upwards [hl, ae_all_iff.2 hb] with x hx hbx
    exact le_of_tendsto hx.abs (Eventually.of_forall hbx)
  have hg0 : MemLp g0 2 μ := hG.mono' h0 hb0
  refine ⟨fun m => (hf m).integrable_mul (hgm m), hf0.integrable_mul hg0, ?_⟩
  have hA : Tendsto (fun m => ∫ x, (f m x - f0 x) * g m x ∂μ) atTop (𝓝 0) := by
    have hs : Tendsto (fun m => Real.sqrt (∫ x, (f m x - f0 x) ^ 2 ∂μ) *
        Real.sqrt (∫ x, G x ^ 2 ∂μ)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hlim
      simpa using this.mul_const (Real.sqrt (∫ x, G x ^ 2 ∂μ))
    refine squeeze_zero_norm (fun m => ?_) hs
    rw [Real.norm_eq_abs]
    refine (d2c_cs ((hf m).sub hf0) (hgm m)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    refine integral_mono_ae (hgm m).integrable_sq hG.integrable_sq ?_
    filter_upwards [hb m] with x hx
    exact sq_le_sq' (by linarith [neg_abs_le (g m x)]) ((le_abs_self _).trans hx)
  have hB : Tendsto (fun m => ∫ x, f0 x * g m x ∂μ) atTop (𝓝 (∫ x, f0 x * g0 x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f0 x| * G x)
      (fun m => hf0.aestronglyMeasurable.mul (hg m)) (hf0.abs.integrable_mul hG) (fun m => ?_) ?_
    · filter_upwards [hb m] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
    · filter_upwards [hl] with x hx
      exact hx.const_mul _
  have hE : ∀ m, ∫ x, f m x * g m x ∂μ =
      (∫ x, (f m x - f0 x) * g m x ∂μ) + ∫ x, f0 x * g m x ∂μ := fun m => by
    have h1 : Integrable (fun x => (f m x - f0 x) * g m x) μ :=
      ((hf m).sub hf0).integrable_mul (hgm m)
    have h2 : Integrable (fun x => f0 x * g m x) μ := hf0.integrable_mul (hgm m)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  simp only [hE]
  simpa using hA.add hB

private theorem d2c_pos {N : ℕ} {Ω : Set (E N)} : ∀ᵐ q ∂(Qinf Ω), 0 < q.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

private theorem d2c_sp_le (w : ℝ) : sp w ≤ 1 + |w| := by
  unfold sp
  have h1 : 1 + Real.exp w ≤ Real.exp (1 + |w|) := by
    rw [Real.exp_add]
    have h2 : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.2 (le_abs_self w)
    have h3 : 1 ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    nlinarith
  calc Real.log (1 + Real.exp w) ≤ Real.log (Real.exp (1 + |w|)) :=
        Real.log_le_log (by positivity) h1
    _ = _ := Real.log_exp _

private theorem d2c_Uv_cont {p : Params} (S : Entropy p) (k : Fin 3) : Continuous (S.Uv k) := by
  have h1 := S.U1_smooth.continuous
  have h2 := S.U2_smooth.continuous
  have h3 : Continuous sp := contDiff_sp.continuous
  fin_cases k
  · change Continuous fun w : Fin 3 → ℝ => S.U1 (w 0, w 1)
    fun_prop
  · change Continuous fun w : Fin 3 → ℝ => S.U2 (w 0, w 1)
    fun_prop
  · change Continuous fun w : Fin 3 → ℝ => sp (w 2)
    fun_prop

private theorem d2c_dUv_cont {p : Params} (S : Entropy p) (k : Fin 3) :
    Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => S.dUv k z.1 z.2) := by
  have h1 := S.U1_smooth.continuous_fderiv one_ne_zero
  have h2 := S.U2_smooth.continuous_fderiv one_ne_zero
  fin_cases k
  · change Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      fderiv ℝ S.U1 (z.1 0, z.1 1) (z.2 0, z.2 1)
    exact (h1.comp (by fun_prop)).clm_apply (by fun_prop)
  · change Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      fderiv ℝ S.U2 (z.1 0, z.1 1) (z.2 0, z.2 1)
    exact (h2.comp (by fun_prop)).clm_apply (by fun_prop)
  · change Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Real.exp (z.1 2) / (1 + Real.exp (z.1 2)) * z.2 2
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) (by fun_prop)
    positivity

private theorem d2c_Uv_state {p : Params} (S : Entropy p) (w : Fin 3 → ℝ) :
    (S.Uv 0 w, S.Uv 1 w, S.Uv 2 w) ∈ closedState :=
  ⟨(S.U1_pos _).le, (S.U2_pos _).le, (S.sum_lt _).le, (sp_pos _).le⟩

private theorem d2c_Uv_bound {p : Params} (S : Entropy p) (k : Fin 3) (w : Fin 3 → ℝ) :
    |S.Uv k w| ≤ 1 + |w 2| := by
  have h0 := abs_nonneg (w 2)
  have h1 := S.U1_pos (w 0, w 1)
  have h2 := S.U2_pos (w 0, w 1)
  have h3 := S.sum_lt (w 0, w 1)
  fin_cases k
  · change |S.U1 (w 0, w 1)| ≤ _
    rw [abs_of_pos h1]; linarith
  · change |S.U2 (w 0, w 1)| ≤ _
    rw [abs_of_pos h2]; linarith
  · change |sp (w 2)| ≤ _
    rw [abs_of_pos (sp_pos _)]; exact d2c_sp_le _

private theorem d2c_dUv_bound {p : Params} (S : Entropy p) (k : Fin 3) (w d : Fin 3 → ℝ) {A : ℝ}
    (hA : ∀ l, |d l| ≤ A) : |S.dUv k w d| ≤ (1 + |S.B|) * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB := abs_nonneg S.B
  have key : ∀ F : ℝ × ℝ → ℝ, (∀ w, ‖fderiv ℝ F w‖ ≤ S.B) →
      |fderiv ℝ F (w 0, w 1) (d 0, d 1)| ≤ (1 + |S.B|) * A := fun F hF => by
    have h1 := (fderiv ℝ F (w 0, w 1)).le_opNorm (d 0, d 1)
    have h2 : ‖((d 0, d 1) : ℝ × ℝ)‖ ≤ A := max_le (hA 0) (hA 1)
    calc |fderiv ℝ F (w 0, w 1) (d 0, d 1)| ≤ ‖fderiv ℝ F (w 0, w 1)‖ * ‖((d 0, d 1) : ℝ × ℝ)‖ := h1
      _ ≤ |S.B| * A := by
          gcongr
          exact (hF _).trans (le_abs_self _)
      _ ≤ _ := by nlinarith
  fin_cases k
  · exact key S.U1 S.U1_deriv
  · exact key S.U2 S.U2_deriv
  · change |Real.exp (w 2) / (1 + Real.exp (w 2)) * d 2| ≤ _
    have h1 : 0 ≤ Real.exp (w 2) / (1 + Real.exp (w 2)) := by positivity
    have h2 : Real.exp (w 2) / (1 + Real.exp (w 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [abs_mul, abs_of_nonneg h1]
    have h3 := hA 2
    have h4 := abs_nonneg (d 2)
    nlinarith

/-- Continuous paths with linear growth converging pointwise. -/
private structure d2c_Seq {n : ℕ} (L : ℝ) (cm : ℕ → ℝ → Fin n → Fin 3 → ℝ)
    (c : ℝ → Fin n → Fin 3 → ℝ) :
    Prop where
  one_le : 1 ≤ L
  cont : ∀ m, Continuous (cm m)
  cont0 : Continuous c
  bd : ∀ m t, 0 < t → ∀ i k, |cm m t i k| ≤ (L - 1) * (1 + t)
  lim : ∀ t, 0 < t → Tendsto (fun m => cm m t) atTop (𝓝 (c t))

/-- The spatial dominating function. -/
private noncomputable def d2c_Es {N : ℕ} (n : ℕ) (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ)
    (x : E N) :
    ℝ := 1 + ∑ i : Fin n, (|e i x| + ∑ j, |De i j x|)

private theorem d2c_Es_one {N : ℕ} (n : ℕ) (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) (x : E N) :
    1 ≤ d2c_Es n e De x := by
  have : 0 ≤ ∑ i : Fin n, (|e i x| + ∑ j, |De i j x|) := by positivity
  unfold d2c_Es
  linarith

private theorem d2c_Es_memLp {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω) (n : ℕ)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k)) :
    MemLp (d2c_Es n e De) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  refine (memLp_const 1).add ?_
  refine memLp_finsetSum _ fun i _ => ?_
  refine (he i).1.abs.add ?_
  exact memLp_finsetSum _ fun j _ => ((he i).2 j).1.abs

private theorem d2c_comb_le {N n : ℕ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    {c : Fin n → Fin 3 → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i k, |c i k| ≤ A) (k : Fin 3) (x : E N) :
    |comb e c k x| ≤ A * (d2c_Es n e De x - 1) ∧
      ∀ j, |comb (fun m => De m j) c k x| ≤ A * (d2c_Es n e De x - 1) := by
  unfold comb d2c_Es
  rw [add_sub_cancel_left, Finset.mul_sum]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 := hA i k
    have h2 : 0 ≤ ∑ j, |De i j x| := by positivity
    have h3 := abs_nonneg (e i x)
    calc |c i k| * |e i x| ≤ A * |e i x| := by gcongr
      _ ≤ _ := by nlinarith
  · intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h2 : |De i j x| ≤ ∑ j, |De i j x| :=
      Finset.single_le_sum (f := fun j => |De i j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 := abs_nonneg (e i x)
    calc |c i k| * |De i j x| ≤ A * |De i j x| := by gcongr; exact hA i k
      _ ≤ A * (|e i x| + ∑ j, |De i j x|) := by gcongr; linarith

private theorem d2c_comb_meas {N n : ℕ} {e : ℕ → E N → ℝ} (hem : ∀ k, Measurable (e k))
    {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) :
    Measurable (fun q : ℝ × E N => comb e (c q.1) k q.2) := by
  unfold comb
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Continuous fun t => c t i k := by fun_prop
  exact (h1.measurable.comp measurable_fst).mul ((hem i).comp measurable_snd)

private theorem d2c_comb_lim {N n : ℕ} {e : ℕ → E N → ℝ} {cm : ℕ → Fin n → Fin 3 → ℝ}
    {c : Fin n → Fin 3 → ℝ} (h : Tendsto cm atTop (𝓝 c)) (k : Fin 3) (x : E N) :
    Tendsto (fun m => comb e (cm m) k x) atTop (𝓝 (comb e c k x)) := by
  unfold comb
  refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) k

private theorem d2c_st_meas {N n : ℕ} {p : Params} (S : Entropy p) {e : ℕ → E N → ℝ}
    (hem : ∀ k, Measurable (e k)) {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) :
    Measurable (fun q : ℝ × E N => S.st e c k q.1 q.2) :=
  (d2c_Uv_cont S k).measurable.comp (Measurable.of_eval fun l => d2c_comb_meas hem hc l)

private theorem d2c_dst_meas {N n : ℕ} {p : Params} (S : Entropy p) {e : ℕ → E N → ℝ}
    {De : ℕ → Fin N → E N → ℝ} (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) (j : Fin N) :
    Measurable (fun q : ℝ × E N => S.dst e De c k q.1 j q.2) :=
  (d2c_dUv_cont S k).measurable.comp
    ((Measurable.of_eval fun l => d2c_comb_meas hem hc l).prodMk
      (Measurable.of_eval fun l => d2c_comb_meas (fun m => hDem m j) hc l))

private theorem d2c_st_lim {N n : ℕ} {p : Params} (S : Entropy p) {e : ℕ → E N → ℝ} {L : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ} (h : d2c_Seq L cm c) (k : Fin 3)
    {t : ℝ} (ht : 0 < t) (x : E N) :
    Tendsto (fun m => S.st e (cm m) k t x) atTop (𝓝 (S.st e c k t x)) :=
  ((d2c_Uv_cont S k).tendsto _).comp (tendsto_pi_nhds.2 fun l => d2c_comb_lim (h.lim t ht) l x)

private theorem d2c_dst_lim {N n : ℕ} {p : Params} (S : Entropy p) {e : ℕ → E N → ℝ}
    {De : ℕ → Fin N → E N → ℝ} {L : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ} (h : d2c_Seq L cm c) (k : Fin 3)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (x : E N) :
    Tendsto (fun m => S.dst e De (cm m) k t j x) atTop (𝓝 (S.dst e De c k t j x)) :=
  ((d2c_dUv_cont S k).tendsto _).comp
    ((tendsto_pi_nhds.2 fun l => d2c_comb_lim (e := e) (h.lim t ht) l x).prodMk_nhds
      (tendsto_pi_nhds.2 fun l => d2c_comb_lim (e := fun m => De m j) (h.lim t ht) l x))

private theorem d2c_comb_bd {N n : ℕ} (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) {L : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ} (h : d2c_Seq L cm c) (m : ℕ)
    (k : Fin 3) {t : ℝ} (ht : 0 < t) (x : E N) :
    |comb e (cm m t) k x| ≤ L * (1 + t) * d2c_Es n e De x ∧
      ∀ j, |comb (fun m => De m j) (cm m t) k x| ≤ L * (1 + t) * d2c_Es n e De x := by
  have hL := h.one_le
  have hEs := d2c_Es_one n e De x
  have h0 : 0 ≤ (L - 1) * (1 + t) := mul_nonneg (by linarith) (by linarith)
  have h1 := d2c_comb_le (De := De) (e := e) h0 (h.bd m t ht) k x
  have h2 : (L - 1) * (1 + t) * (d2c_Es n e De x - 1) ≤ L * (1 + t) * d2c_Es n e De x := by
    gcongr <;> linarith
  exact ⟨h1.1.trans h2, fun j => (h1.2 j).trans h2⟩

private theorem d2c_st_bd {N n : ℕ} {p : Params} (S : Entropy p) (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) {L : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ} (h : d2c_Seq L cm c) (m : ℕ)
    (k : Fin 3) {t : ℝ} (ht : 0 < t) (x : E N) :
    |S.st e (cm m) k t x| ≤ L * (1 + t) * d2c_Es n e De x := by
  have hL := h.one_le
  have hEs := d2c_Es_one n e De x
  have h0 : 0 ≤ (L - 1) * (1 + t) := mul_nonneg (by linarith) (by linarith)
  have h1 := (d2c_comb_le (De := De) (e := e) h0 (h.bd m t ht) 2 x).1
  have h2 := d2c_Uv_bound S k (fun l => comb e (cm m t) l x)
  have h3 : 1 ≤ (1 + t) * d2c_Es n e De x := by nlinarith
  calc |S.st e (cm m) k t x| ≤ 1 + (L - 1) * (1 + t) * (d2c_Es n e De x - 1) := by
        exact h2.trans (by linarith)
    _ ≤ _ := by nlinarith

private theorem d2c_dst_bd {N n : ℕ} {p : Params} (S : Entropy p) (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) {L : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ} (h : d2c_Seq L cm c) (m : ℕ)
    (k : Fin 3) {t : ℝ} (ht : 0 < t) (j : Fin N) (x : E N) :
    |S.dst e De (cm m) k t j x| ≤ (1 + |S.B|) * (L * (1 + t) * d2c_Es n e De x) :=
  d2c_dUv_bound S k _ _ fun l => (d2c_comb_bd e De h m l ht x).2 j

private theorem d2c_T.congr {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : ℕ → α → ℝ}
    {f0 g0 : α → ℝ} (hf : d2c_T μ f f0) (h : ∀ m x, g m x = f m x) (h0 : ∀ x, g0 x = f0 x) :
    d2c_T μ g g0 := by
  have e1 : g = f := funext fun m => funext (h m)
  have e2 : g0 = f0 := funext h0
  rw [e1, e2]
  exact hf

private theorem d2c_flux_aem {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : Params)
    (k : Fin 3)
    {a b h da db dh j : α → ℝ} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hh : AEMeasurable h μ) (hda : AEMeasurable da μ) (hdb : AEMeasurable db μ)
    (hdh : AEMeasurable dh μ) (hj : AEMeasurable j μ) :
    AEMeasurable (fun x => Flux p k (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ := by
  fin_cases k
  · change AEMeasurable (fun x => p.fluxC (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ
    unfold Params.fluxC Params.aCC Params.aCM Params.gradPressureC Params.gradPressureM Params.Dcc
      Params.Dcm Params.S1 Params.g Params.gDeriv
    fun_prop
  · change AEMeasurable (fun x => p.fluxM (a x) (b x) (h x) (da x) (db x) (dh x) (j x)) μ
    unfold Params.fluxM Params.aMC Params.aMM Params.gradPressureC Params.gradPressureM Params.Dmc
      Params.Dmm Params.S1 Params.g Params.gDeriv
    fun_prop
  · change AEMeasurable (fun x => p.Dh * dh x) μ
    fun_prop

private theorem d2c_reac_meas {α : Type*} [MeasurableSpace α] {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    (hf : ReactionHypotheses fc fm fh) (k : Fin 3) {v : α → ℝ × ℝ × ℝ} (hv : Measurable v)
    (hs : ∀ x, v x ∈ closedState) : Measurable (fun x => Reac fc fm fh k (v x)) := by
  have key : ∀ f : ℝ × ℝ × ℝ → ℝ, (∃ L, LipschitzOnWith L f closedState) →
      Measurable fun x => f (v x) := fun f ⟨L, hL⟩ => by
    obtain ⟨g, hg, hfg⟩ := hL.extend_real
    have : (fun x => f (v x)) = fun x => g (v x) := funext fun x => hfg (hs x)
    rw [this]
    exact hg.continuous.measurable.comp hv
  fin_cases k
  · exact key fc hf.lipschitz_c
  · exact key fm hf.lipschitz_m
  · exact key fh hf.lipschitz_h

/-- The time-derivative part of the integrand. -/
private noncomputable def d2c_F1 {p : Params} (S : Entropy p) {N n : ℕ} (u0 : Fin 3 → E N → ℝ)
    (e : ℕ → E N → ℝ) (lam : ℝ) (c a b : ℝ → Fin n → Fin 3 → ℝ) (k : Fin 3) (q : ℝ × E N) : ℝ :=
  Real.exp (-lam * q.1) * ((S.st e c k q.1 q.2 - u0 k q.2) *
    (lam * comb e (a q.1) k q.2 - comb e (b q.1) k q.2))

/-- The flux part of the integrand. -/
private noncomputable def d2c_F2 {p : Params} (S : Entropy p) {N n : ℕ} (J : ℝ → Fin N → E N → ℝ)
    (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) (lam : ℝ) (c a : ℝ → Fin n → Fin 3 → ℝ)
    (k : Fin 3) (q : ℝ × E N) : ℝ :=
  Real.exp (-lam * q.1) * ∑ j, FluxAt p J (S.st e c) (S.dst e De c) k q.1 j q.2 *
    comb (fun m => De m j) (a q.1) k q.2

/-- The reaction part of the integrand. -/
private noncomputable def d2c_F3 {p : Params} (S : Entropy p) {N n : ℕ} (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (e : ℕ → E N → ℝ) (lam : ℝ) (c a : ℝ → Fin n → Fin 3 → ℝ)
    (k : Fin 3) (q : ℝ × E N) : ℝ :=
  Real.exp (-lam * q.1) * (ReacAt fc fm fh (S.st e c) k q.1 q.2 * comb e (a q.1) k q.2)

private theorem d2c_F1_T {N n : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    (hΩb : Bornology.IsBounded Ω)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) {lam : ℝ} (hlam : 0 < lam) {L : ℝ}
    {cm am bm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c a b : ℝ → Fin n → Fin 3 → ℝ}
    (hc : d2c_Seq L cm c) (ha : d2c_Seq L am a)
    (hbm : ∀ m i k, MemLp (fun t => bm m t i k) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hb : ∀ i k, MemLp (fun t => b t i k) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hblim : ∀ i k, Tendsto (fun m => ∫ t in Ioi (0 : ℝ), (bm m t i k - b t i k) ^ 2) atTop (𝓝 0))
    (k : Fin 3) :
    d2c_T (Qinf Ω) (fun m => d2c_F1 S u0 e lam (cm m) (am m) (bm m) k)
      (d2c_F1 S u0 e lam c a b k) := by
  have hEs := d2c_Es_memLp hΩb n he
  have hL : 0 ≤ L := by linarith [hc.one_le]
  have hG : MemLp (fun x => L * d2c_Es n e De x + |u0 k x|) 2 (volume.restrict Ω) :=
    (hEs.const_mul L).add (hu0 k).abs
  have hum : AEStronglyMeasurable (fun q : ℝ × E N => u0 k q.2) (Qinf Ω) :=
    (hu0 k).aestronglyMeasurable.comp_snd
  have hdm : ∀ m, AEStronglyMeasurable (fun q : ℝ × E N => Real.exp (-lam * q.1) *
      (S.st e (cm m) k q.1 q.2 - u0 k q.2)) (Qinf Ω) := fun m =>
    AEStronglyMeasurable.mul (by fun_prop)
      ((d2c_st_meas S hem (hc.cont m) k).aestronglyMeasurable.sub hum)
  have hbd : ∀ m (q : ℝ × E N), 0 < q.1 → |S.st e (cm m) k q.1 q.2 - u0 k q.2| ≤
      (1 + q.1) * (L * d2c_Es n e De q.2 + |u0 k q.2|) := fun m q hq => by
    have h1 := d2c_st_bd S e De hc m k hq q.2
    have h2 := abs_sub (S.st e (cm m) k q.1 q.2) (u0 k q.2)
    have h3 := abs_nonneg (u0 k q.2)
    nlinarith
  have hT1 : d2c_T (Qinf Ω)
      (fun m q => (Real.exp (-lam * q.1) * (S.st e (cm m) k q.1 q.2 - u0 k q.2)) *
        (lam * comb e (am m q.1) k q.2))
      (fun q => (Real.exp (-lam * q.1) * (S.st e c k q.1 q.2 - u0 k q.2)) *
        (lam * comb e (a q.1) k q.2)) := by
    have hi : Integrable (fun x => lam * L * ((L * d2c_Es n e De x + |u0 k x|) *
        d2c_Es n e De x)) (volume.restrict Ω) := (hG.integrable_mul hEs).const_mul _
    refine d2c_dct (fun m => (hdm m).mul
      ((d2c_comb_meas hem (ha.cont m) k).const_mul lam).aestronglyMeasurable)
      (d2c_dom hlam hi) (fun m => ?_) ?_
    · filter_upwards [d2c_pos] with q hq
      have h1 := hbd m q hq
      have h2 := (d2c_comb_bd e De ha m k hq q.2).1
      have hE0 : 0 ≤ d2c_Es n e De q.2 := zero_le_one.trans (d2c_Es_one n e De q.2)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hlam]
      calc _ ≤ Real.exp (-lam * q.1) * ((1 + q.1) * (L * d2c_Es n e De q.2 + |u0 k q.2|)) *
            (lam * (L * (1 + q.1) * d2c_Es n e De q.2)) := by gcongr
        _ = _ := by ring
    · filter_upwards [d2c_pos] with q hq
      exact (((d2c_st_lim S hc k hq q.2).sub_const _).const_mul _).mul
        ((d2c_comb_lim (ha.lim q.1 hq) k q.2).const_mul _)
  have hbb : ∀ (β : ℝ → ℝ) (i : Fin n), MemLp β 2 (volume.restrict (Ioi (0 : ℝ))) →
      MemLp (fun q : ℝ × E N => β q.1 * e i q.2) 2 (Qinf Ω) := fun β i hβ => by
    have hm : AEStronglyMeasurable (fun q : ℝ × E N => β q.1 * e i q.2) (Qinf Ω) :=
      hβ.aestronglyMeasurable.comp_fst.mul (he i).1.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    simp only [mul_pow]
    exact hβ.integrable_sq.mul_prod (he i).1.integrable_sq
  have hT2 : ∀ i : Fin n, d2c_T (Qinf Ω)
      (fun m q => (bm m q.1 i k * e i q.2) * (Real.exp (-lam * q.1) *
        (S.st e (cm m) k q.1 q.2 - u0 k q.2)))
      (fun q => (b q.1 i k * e i q.2) * (Real.exp (-lam * q.1) *
        (S.st e c k q.1 q.2 - u0 k q.2))) := fun i => by
    refine d2c_pair (fun m => hbb _ i (hbm m i k)) (hbb _ i (hb i k)) ?_ hdm
      (d2c_domL2 hlam hG) (fun m => ?_) ?_
    · have h1 : ∀ m, ∫ q, (bm m q.1 i k * e i q.2 - b q.1 i k * e i q.2) ^ 2 ∂(Qinf Ω) =
          (∫ t in Ioi (0 : ℝ), (bm m t i k - b t i k) ^ 2) * ∫ x in Ω, e i x ^ 2 := fun m => by
        rw [← integral_prod_mul (fun t => (bm m t i k - b t i k) ^ 2) (fun x => e i x ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        ring
      simp only [h1]
      simpa using (hblim i k).mul_const (∫ x in Ω, e i x ^ 2)
    · filter_upwards [d2c_pos] with q hq
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      gcongr
      exact hbd m q hq
    · filter_upwards [d2c_pos] with q hq
      exact ((d2c_st_lim S hc k hq q.2).sub_const _).const_mul _
  refine (hT1.sub (d2c_T.sum Finset.univ hT2)).congr (fun m q => ?_) fun q => ?_
  · unfold d2c_F1
    rw [← Finset.sum_mul]
    change _ = _ - (comb e (bm m q.1) k q.2) * _
    ring
  · unfold d2c_F1
    rw [← Finset.sum_mul]
    change _ = _ - (comb e (b q.1) k q.2) * _
    ring

private theorem d2c_F2_T {N n : ℕ} {p : Params} (S : Entropy p) (hK : p.Ordered) {Ω : Set (E N)}
    (hΩb : Bornology.IsBounded Ω)
    {J : ℝ → Fin N → E N → ℝ} (hJ : ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (Qinf Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ}
    {cm am : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c a : ℝ → Fin n → Fin 3 → ℝ}
    (hc : d2c_Seq L cm c) (ha : d2c_Seq L am a) (k : Fin 3) :
    d2c_T (Qinf Ω) (fun m => d2c_F2 S J e De lam (cm m) (am m) k)
      (d2c_F2 S J e De lam c a k) := by
  obtain ⟨C, hC0, hC⟩ := flux_bound p hK
  have hEs := d2c_Es_memLp hΩb n he
  have hL : 0 ≤ L := by linarith [hc.one_le]
  have hj : ∀ j : Fin N, d2c_T (Qinf Ω)
      (fun m q => Real.exp (-lam * q.1) *
        (FluxAt p J (S.st e (cm m)) (S.dst e De (cm m)) k q.1 j q.2 *
          comb (fun m => De m j) (am m q.1) k q.2))
      (fun q => Real.exp (-lam * q.1) *
        (FluxAt p J (S.st e c) (S.dst e De c) k q.1 j q.2 *
          comb (fun m => De m j) (a q.1) k q.2)) := fun j => by
    have hi1 : Integrable (fun x => 3 * C * (1 + |S.B|) * L ^ 2 * (d2c_Es n e De x) ^ 2)
      (volume.restrict Ω) := hEs.integrable_sq.const_mul _
    have hi2 : Integrable (fun q : ℝ × E N => C * L * (|J q.1 j q.2| *
        (Real.exp (-lam * q.1) * (1 + q.1) * d2c_Es n e De q.2))) (Qinf Ω) :=
      ((hJ j).abs.integrable_mul (d2c_domL2 hlam hEs)).const_mul _
    refine d2c_dct (fun m => ?_) ((d2c_dom hlam hi1).add hi2) (fun m => ?_) ?_
    · refine AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.mul ?_
        (d2c_comb_meas (fun m => hDem m j) (ha.cont m) k).aestronglyMeasurable)
      refine (d2c_flux_aem p k (d2c_st_meas S hem (hc.cont m) 0).aemeasurable
        (d2c_st_meas S hem (hc.cont m) 1).aemeasurable
        (d2c_st_meas S hem (hc.cont m) 2).aemeasurable
        (d2c_dst_meas S hem hDem (hc.cont m) 0 j).aemeasurable
        (d2c_dst_meas S hem hDem (hc.cont m) 1 j).aemeasurable
        (d2c_dst_meas S hem hDem (hc.cont m) 2 j).aemeasurable
        (hJ j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards [d2c_pos] with q hq
      have h1 := hC k (S.st e (cm m) 0 q.1 q.2) (S.st e (cm m) 1 q.1 q.2)
        (S.st e (cm m) 2 q.1 q.2) (S.dst e De (cm m) 0 q.1 j q.2) (S.dst e De (cm m) 1 q.1 j q.2)
        (S.dst e De (cm m) 2 q.1 j q.2) (J q.1 j q.2) (d2c_Uv_state S _)
      have h2 := (d2c_comb_bd e De ha m k hq q.2).2 j
      have hE0 : 0 ≤ d2c_Es n e De q.2 := zero_le_one.trans (d2c_Es_one n e De q.2)
      have d0 := d2c_dst_bd S e De hc m 0 hq j q.2
      have d1 := d2c_dst_bd S e De hc m 1 hq j q.2
      have d2 := d2c_dst_bd S e De hc m 2 hq j q.2
      have h3 : |FluxAt p J (S.st e (cm m)) (S.dst e De (cm m)) k q.1 j q.2| ≤
          C * (3 * ((1 + |S.B|) * (L * (1 + q.1) * d2c_Es n e De q.2)) + |J q.1 j q.2|) := by
        refine h1.trans ?_
        gcongr
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (-lam * q.1) *
            ((C * (3 * ((1 + |S.B|) * (L * (1 + q.1) * d2c_Es n e De q.2)) + |J q.1 j q.2|)) *
              (L * (1 + q.1) * d2c_Es n e De q.2)) := by gcongr
        _ = _ := by simp only [Pi.add_apply]; ring
    · filter_upwards [d2c_pos] with q hq
      refine Tendsto.const_mul _ (Tendsto.mul ?_
        (d2c_comb_lim (e := fun m => De m j) (ha.lim q.1 hq) k q.2))
      exact flux_tendsto p k
        (v := fun m => (S.st e (cm m) 0 q.1 q.2, S.st e (cm m) 1 q.1 q.2, S.st e (cm m) 2 q.1 q.2))
        (v0 := (S.st e c 0 q.1 q.2, S.st e c 1 q.1 q.2, S.st e c 2 q.1 q.2))
        (fun m => d2c_Uv_state S _) (d2c_Uv_state S _)
        ((d2c_st_lim S hc 0 hq q.2).prodMk_nhds
          ((d2c_st_lim S hc 1 hq q.2).prodMk_nhds (d2c_st_lim S hc 2 hq q.2)))
        (d2c_dst_lim S hc 0 hq j q.2) (d2c_dst_lim S hc 1 hq j q.2) (d2c_dst_lim S hc 2 hq j q.2)
        tendsto_const_nhds
  refine (d2c_T.sum Finset.univ hj).congr (fun m q => ?_) fun q => ?_
  · unfold d2c_F2; rw [Finset.mul_sum]
  · unfold d2c_F2; rw [Finset.mul_sum]

private theorem d2c_F3_T {N n : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) {lam : ℝ} (hlam : 0 < lam) {L : ℝ}
    {cm am : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c a : ℝ → Fin n → Fin 3 → ℝ}
    (hc : d2c_Seq L cm c) (ha : d2c_Seq L am a) (k : Fin 3) :
    d2c_T (Qinf Ω) (fun m => d2c_F3 S fc fm fh e lam (cm m) (am m) k)
      (d2c_F3 S fc fm fh e lam c a k) := by
  obtain ⟨C, hC0, hC⟩ := reac_bound hf
  have hEs := d2c_Es_memLp hΩb n he
  have hL : 1 ≤ L := hc.one_le
  have hi1 : Integrable (fun x => 2 * C * L ^ 2 * (d2c_Es n e De x) ^ 2)
    (volume.restrict Ω) := hEs.integrable_sq.const_mul _
  refine d2c_dct (fun m => ?_) (d2c_dom hlam hi1) (fun m => ?_) ?_
  · refine AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.mul ?_
      (d2c_comb_meas hem (ha.cont m) k).aestronglyMeasurable)
    exact (d2c_reac_meas hf k ((d2c_st_meas S hem (hc.cont m) 0).prodMk
      ((d2c_st_meas S hem (hc.cont m) 1).prodMk (d2c_st_meas S hem (hc.cont m) 2)))
      fun q => d2c_Uv_state S _).aestronglyMeasurable
  · filter_upwards [d2c_pos] with q hq
    have h1 := hC k (S.st e (cm m) 0 q.1 q.2) (S.st e (cm m) 1 q.1 q.2)
      (S.st e (cm m) 2 q.1 q.2) (d2c_Uv_state S _)
    have h2 := (d2c_comb_bd e De ha m k hq q.2).1
    have h4 := (le_abs_self _).trans (d2c_st_bd S e De hc m 2 hq q.2)
    have hE1 := d2c_Es_one n e De q.2
    have h5 : 1 ≤ L * (1 + q.1) * d2c_Es n e De q.2 := by
      have : 1 ≤ L * (1 + q.1) := by nlinarith
      nlinarith
    have h3 : |ReacAt fc fm fh (S.st e (cm m)) k q.1 q.2| ≤
        C * (2 * (L * (1 + q.1) * d2c_Es n e De q.2)) := by
      refine h1.trans ?_
      gcongr
      linarith
    unfold d2c_F3
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-lam * q.1) * (C * (2 * (L * (1 + q.1) * d2c_Es n e De q.2)) *
            (L * (1 + q.1) * d2c_Es n e De q.2)) := by gcongr
      _ = _ := by ring
  · filter_upwards [d2c_pos] with q hq
    refine Tendsto.const_mul _ (Tendsto.mul ?_ (d2c_comb_lim (ha.lim q.1 hq) k q.2))
    exact reac_tendsto hf k
      (v := fun m => (S.st e (cm m) 0 q.1 q.2, S.st e (cm m) 1 q.1 q.2, S.st e (cm m) 2 q.1 q.2))
      (v0 := (S.st e c 0 q.1 q.2, S.st e c 1 q.1 q.2, S.st e c 2 q.1 q.2))
      (fun m => d2c_Uv_state S _) (d2c_Uv_state S _)
      ((d2c_st_lim S hc 0 hq q.2).prodMk_nhds
        ((d2c_st_lim S hc 1 hq q.2).prodMk_nhds (d2c_st_lim S hc 2 hq q.2)))

private theorem d2c_aform_eq {N n : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ} (c a b : ℝ → Fin n → Fin 3 → ℝ)
    (t : ℝ) :
    Real.exp (-lam * t) * aform S Ω fc fm fh J u0 e De lam Lam c (a t) (b t) t =
      ∑ k, wt Lam k * ((∫ x in Ω, d2c_F1 S u0 e lam c a b k (t, x)) +
        (∫ x in Ω, d2c_F2 S J e De lam c a k (t, x)) -
          ∫ x in Ω, d2c_F3 S fc fm fh e lam c a k (t, x)) := by
  unfold aform gpair d2c_F1 d2c_F2 d2c_F3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [integral_const_mul]
  ring

private theorem d2c_int_eq {N n : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ} {c a b : ℝ → Fin n → Fin 3 → ℝ}
    (h1 : ∀ k, Integrable (d2c_F1 S u0 e lam c a b k) (Qinf Ω))
    (h2 : ∀ k, Integrable (d2c_F2 S J e De lam c a k) (Qinf Ω))
    (h3 : ∀ k, Integrable (d2c_F3 S fc fm fh e lam c a k) (Qinf Ω)) :
    IntegrableOn (fun t => Real.exp (-lam * t) *
      aform S Ω fc fm fh J u0 e De lam Lam c (a t) (b t) t) (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        aform S Ω fc fm fh J u0 e De lam Lam c (a t) (b t) t =
      ∑ k, wt Lam k * ((∫ q, d2c_F1 S u0 e lam c a b k q ∂(Qinf Ω)) +
        (∫ q, d2c_F2 S J e De lam c a k q ∂(Qinf Ω)) -
          ∫ q, d2c_F3 S fc fm fh e lam c a k q ∂(Qinf Ω)) := by
  simp only [d2c_aform_eq]
  have hk : ∀ k, Integrable (fun t => wt Lam k * ((∫ x in Ω, d2c_F1 S u0 e lam c a b k (t, x)) +
        (∫ x in Ω, d2c_F2 S J e De lam c a k (t, x)) -
          ∫ x in Ω, d2c_F3 S fc fm fh e lam c a k (t, x))) (volume.restrict (Ioi (0 : ℝ))) :=
    fun k => (((h1 k).integral_prod_left.add (h2 k).integral_prod_left).sub
      (h3 k).integral_prod_left).const_mul _
  refine ⟨integrable_finsetSum _ fun k _ => hk k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hk k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_prod _ (h1 k), integral_prod _ (h2 k), integral_prod _ (h3 k)]
  have e1 := integral_sub ((h1 k).integral_prod_left.add (h2 k).integral_prod_left)
    (h3 k).integral_prod_left
  have e2 := integral_add (h1 k).integral_prod_left (h2 k).integral_prod_left
  simp only [Pi.add_apply] at e1
  rw [e1, e2]

private theorem d2c_seq_mk {n : ℕ} {K : ℝ} {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ}
    {c : ℝ → Fin n → Fin 3 → ℝ}
    (hcm : ∀ m, Continuous (cm m)) (hc : Continuous c)
    (hcmK : ∀ m t, 0 < t → ∀ i k, |cm m t i k| ≤ K * (1 + t))
    (hclim : ∀ t, 0 < t → Tendsto (fun m => cm m t) atTop (𝓝 (c t))) :
    d2c_Seq (1 + |K|) cm c :=
  ⟨by linarith [abs_nonneg K], hcm, hc, fun m t ht i k => (hcmK m t ht i k).trans (by
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)), hclim⟩

private theorem aform_tendsto {N n : ℕ} {p : Params} (S : Entropy p) (hK : p.Ordered)
    {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (Qinf Ω))
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {lam Lam : ℝ} (hlam : 0 < lam) {K : ℝ}
    {cm am : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c a : ℝ → Fin n → Fin 3 → ℝ}
    {bm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {b : ℝ → Fin n → Fin 3 → ℝ}
    (hcm : ∀ m, Continuous (cm m)) (hc : Continuous c)
    (ham : ∀ m, Continuous (am m)) (ha : Continuous a)
    (hcmK : ∀ m t, 0 < t → ∀ i k, |cm m t i k| ≤ K * (1 + t))
    (hamK : ∀ m t, 0 < t → ∀ i k, |am m t i k| ≤ K * (1 + t))
    (hclim : ∀ t, 0 < t → Tendsto (fun m => cm m t) atTop (𝓝 (c t)))
    (halim : ∀ t, 0 < t → Tendsto (fun m => am m t) atTop (𝓝 (a t)))
    (hbm : ∀ m i k, MemLp (fun t => bm m t i k) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hb : ∀ i k, MemLp (fun t => b t i k) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hblim : ∀ i k, Tendsto (fun m => ∫ t in Ioi (0 : ℝ), (bm m t i k - b t i k) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        aform S Ω fc fm fh J u0 e De lam Lam (cm m) (am m t) (bm m t) t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        aform S Ω fc fm fh J u0 e De lam Lam c (a t) (b t) t)) := by
  have _ := hΩo
  have sc := d2c_seq_mk hcm hc hcmK hclim
  have sa := d2c_seq_mk ham ha hamK halim
  have t1 := d2c_F1_T S hΩb hu0 he hem hlam sc sa hbm hb hblim
  have t2 := d2c_F2_T S hK hΩb hJ he hem hDem hlam sc sa
  have t3 := d2c_F3_T S hΩb hf he hem hlam sc sa
  have em := fun m => (d2c_int_eq (Lam := Lam) S (fun k => (t1 k).1 m) (fun k => (t2 k).1 m)
    fun k => (t3 k).1 m).2
  have e0 := (d2c_int_eq (Lam := Lam) S (fun k => (t1 k).2.1) (fun k => (t2 k).2.1)
    fun k => (t3 k).2.1).2
  rw [e0]
  simp only [em]
  exact tendsto_finsetSum _ fun k _ =>
    (((t1 k).2.2.add (t2 k).2.2).sub (t3 k).2.2).const_mul _

private theorem aform_integrable {N n : ℕ} {p : Params} (S : Entropy p) (hK : p.Ordered)
    {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (Qinf Ω))
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {lam Lam : ℝ} (hlam : 0 < lam) {K : ℝ}
    {c a b : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (ha : Continuous a)
    (hcK : ∀ t, 0 < t → ∀ i k, |c t i k| ≤ K * (1 + t))
    (haK : ∀ t, 0 < t → ∀ i k, |a t i k| ≤ K * (1 + t))
    (hb : ∀ i k, MemLp (fun t => b t i k) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun t => Real.exp (-lam * t) *
      aform S Ω fc fm fh J u0 e De lam Lam c (a t) (b t) t) (Ioi (0 : ℝ)) := by
  have _ := hΩo
  have sc := d2c_seq_mk (cm := fun _ => c) (fun _ => hc) hc (fun _ => hcK)
    fun _ _ => tendsto_const_nhds
  have sa := d2c_seq_mk (cm := fun _ => a) (fun _ => ha) ha (fun _ => haK)
    fun _ _ => tendsto_const_nhds
  have t1 := d2c_F1_T S hΩb hu0 he hem hlam sc sa (bm := fun _ => b) (fun _ => hb) hb
    fun i k => by simp
  have t2 := d2c_F2_T S hK hΩb hJ he hem hDem hlam sc sa
  have t3 := d2c_F3_T S hΩb hf he hem hlam sc sa
  exact (d2c_int_eq (Lam := Lam) S (fun k => (t1 k).2.1) (fun k => (t2 k).2.1)
    fun k => (t3 k).2.1).1

private theorem enrg_tendsto {N n : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    (hΩb : Bornology.IsBounded Ω)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {lam : ℝ} (hlam : 0 < lam) {K : ℝ}
    {cm : ℕ → ℝ → Fin n → Fin 3 → ℝ} {c : ℝ → Fin n → Fin 3 → ℝ}
    (hcm : ∀ m, Continuous (cm m)) (hc : Continuous c)
    (hcmK : ∀ m t, 0 < t → ∀ i k, |cm m t i k| ≤ K * (1 + t))
    (hclim : ∀ t, 0 < t → Tendsto (fun m => cm m t) atTop (𝓝 (c t))) :
    IntegrableOn (fun t => Real.exp (-lam * t) * enrg S Ω e De c t) (Ioi (0 : ℝ)) ∧
    Tendsto (fun m => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (cm m) t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De c t)) := by
  have sc := d2c_seq_mk hcm hc hcmK hclim
  have hEs := d2c_Es_memLp hΩb n he
  have hL : 0 ≤ 1 + |K| := by positivity
  have t1 : ∀ k, d2c_T (Qinf Ω)
      (fun m q => Real.exp (-lam * q.1) * S.st e (cm m) k q.1 q.2 ^ 2)
      (fun q => Real.exp (-lam * q.1) * S.st e c k q.1 q.2 ^ 2) := fun k => by
    refine d2c_dct (fun m => AEStronglyMeasurable.mul (by fun_prop)
      ((d2c_st_meas S hem (hcm m) k).pow_const 2).aestronglyMeasurable)
      (d2c_dom hlam (hEs.integrable_sq.const_mul ((1 + |K|) ^ 2))) (fun m => ?_) ?_
    · filter_upwards [d2c_pos] with q hq
      have h1 := d2c_st_bd S e De sc m k hq q.2
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      calc _ ≤ Real.exp (-lam * q.1) * ((1 + |K|) * (1 + q.1) * d2c_Es n e De q.2) ^ 2 := by
            gcongr
        _ = _ := by ring
    · filter_upwards [d2c_pos] with q hq
      exact ((d2c_st_lim S sc k hq q.2).pow 2).const_mul _
  have t2 : ∀ k j, d2c_T (Qinf Ω)
      (fun m q => Real.exp (-lam * q.1) * S.dst e De (cm m) k q.1 j q.2 ^ 2)
      (fun q => Real.exp (-lam * q.1) * S.dst e De c k q.1 j q.2 ^ 2) := fun k j => by
    refine d2c_dct (fun m => AEStronglyMeasurable.mul (by fun_prop)
      ((d2c_dst_meas S hem hDem (hcm m) k j).pow_const 2).aestronglyMeasurable)
      (d2c_dom hlam (hEs.integrable_sq.const_mul (((1 + |S.B|) * (1 + |K|)) ^ 2)))
      (fun m => ?_) ?_
    · filter_upwards [d2c_pos] with q hq
      have h1 := d2c_dst_bd S e De sc m k hq j q.2
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      calc _ ≤ Real.exp (-lam * q.1) *
            ((1 + |S.B|) * ((1 + |K|) * (1 + q.1) * d2c_Es n e De q.2)) ^ 2 := by gcongr
        _ = _ := by ring
    · filter_upwards [d2c_pos] with q hq
      exact ((d2c_dst_lim S sc k hq j q.2).pow 2).const_mul _
  have key : ∀ c' : ℝ → Fin n → Fin 3 → ℝ,
      (∀ k, Integrable (fun q : ℝ × E N => Real.exp (-lam * q.1) * S.st e c' k q.1 q.2 ^ 2)
        (Qinf Ω)) →
      (∀ k j, Integrable (fun q : ℝ × E N => Real.exp (-lam * q.1) *
        S.dst e De c' k q.1 j q.2 ^ 2) (Qinf Ω)) →
      IntegrableOn (fun t => Real.exp (-lam * t) * enrg S Ω e De c' t) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De c' t =
        ∑ k, ((∫ q, Real.exp (-lam * q.1) * S.st e c' k q.1 q.2 ^ 2 ∂(Qinf Ω)) +
          ∑ j, ∫ q, Real.exp (-lam * q.1) * S.dst e De c' k q.1 j q.2 ^ 2 ∂(Qinf Ω)) := by
    intro c' i1 i2
    have e0 : ∀ t, Real.exp (-lam * t) * enrg S Ω e De c' t =
        ∑ k, ((∫ x in Ω, Real.exp (-lam * t) * S.st e c' k t x ^ 2) +
          ∑ j, ∫ x in Ω, Real.exp (-lam * t) * S.dst e De c' k t j x ^ 2) := fun t => by
      unfold enrg h1sq
      simp only [Finset.mul_sum, mul_add, integral_const_mul]
    simp only [e0]
    have hk2 : ∀ k, Integrable (fun t => ∑ j, ∫ x in Ω, Real.exp (-lam * t) *
        S.dst e De c' k t j x ^ 2) (volume.restrict (Ioi (0 : ℝ))) := fun k =>
      integrable_finsetSum _ fun j _ => (i2 k j).integral_prod_left
    have hk : ∀ k, Integrable (fun t => (∫ x in Ω, Real.exp (-lam * t) * S.st e c' k t x ^ 2) +
          ∑ j, ∫ x in Ω, Real.exp (-lam * t) * S.dst e De c' k t j x ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) := fun k => (i1 k).integral_prod_left.add (hk2 k)
    refine ⟨integrable_finsetSum _ fun k _ => hk k, ?_⟩
    rw [integral_finsetSum _ fun k _ => hk k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_add (i1 k).integral_prod_left (hk2 k),
      integral_finsetSum _ fun j _ => (i2 k j).integral_prod_left, integral_prod _ (i1 k)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod _ (i2 k j)]
  have k0 := key c (fun k => (t1 k).2.1) fun k j => (t2 k j).2.1
  refine ⟨k0.1, ?_⟩
  rw [k0.2]
  simp only [fun m => (key (cm m) (fun k => (t1 k).1 m) fun k j => (t2 k j).1 m).2]
  exact tendsto_finsetSum _ fun k _ => (t1 k).2.2.add (tendsto_finsetSum _ fun j _ => (t2 k j).2.2)

end

/-! ### Solutions of the regularized problems -/

section

/-- Lebesgue measure on the positive axis plus a unit mass at `0`. -/
private noncomputable def d2b_rho : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) + Measure.dirac 0

private instance d2b_sf : SFinite d2b_rho := by unfold d2b_rho; infer_instance

private instance d2b_lf : IsFiniteMeasureOnCompacts d2b_rho := by
  refine ⟨fun K hK => ?_⟩
  unfold d2b_rho
  rw [add_apply]
  exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, measure_lt_top _ _⟩

private instance d2b_llf : IsLocallyFiniteMeasure d2b_rho :=
  isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Values of coefficient functions. -/
private noncomputable abbrev d2b_H (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)
/-- Space of initial values and derivatives. -/
private noncomputable abbrev d2b_X (n : ℕ) := Lp (d2b_H n) 2 d2b_rho

private instance d2b_fact : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private instance d2b_sep (n : ℕ) : TopologicalSpace.SeparableSpace (d2b_X n) := by
  have : SecondCountableTopology (d2b_X n) := Lp.SecondCountableTopology
  infer_instance

private theorem d2b_ae {q : ℝ → Prop} : (∀ᵐ t ∂d2b_rho, q t) ↔
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), q t) ∧ q 0 := by
  unfold d2b_rho
  rw [ae_add_measure_iff]
  simp

variable {n : ℕ}

/-- Initial value. -/
private noncomputable def d2b_cc (x : d2b_X n) (i : Fin n) (k : Fin 3) : ℝ := x 0 (i, k)
/-- Derivative on the positive axis. -/
private noncomputable def d2b_bb (x : d2b_X n) (s : ℝ) (i : Fin n) (k : Fin 3) : ℝ :=
  if 0 < s then x s (i, k) else 0
/-- Coefficient path. -/
private noncomputable def d2b_P (x : d2b_X n) : ℝ → Fin n → Fin 3 → ℝ := cpath (d2b_cc x) (d2b_bb x)

private theorem d2b_memLp_coord (x : d2b_X n) (i : Fin n) (k : Fin 3) :
    MemLp (fun t => x t (i, k)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h : MemLp x 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (Lp.memLp x).mono_measure (Measure.le_add_right le_rfl)
  exact h.eval_piLp (i, k)

private theorem d2b_bb_memLp (x : d2b_X n) (i : Fin n) (k : Fin 3) :
    MemLp (fun t => d2b_bb x t i k) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  refine (d2b_memLp_coord x i k).ae_eq ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp [d2b_bb, mem_Ioi.1 ht]

private theorem d2b_bb_memLp' (x : d2b_X n) (i : Fin n) (k : Fin 3) :
    MemLp (fun t => d2b_bb x t i k) 2 volume := by
  have : (fun t => d2b_bb x t i k) = (Ioi (0 : ℝ)).indicator (fun t => x t (i, k)) := by
    ext t
    by_cases ht : 0 < t <;> simp [d2b_bb, ht]
  rw [this]
  refine (memLp_indicator_iff_restrict
    (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet).2 ?_
  exact d2b_memLp_coord x i k

private theorem d2b_bb_ii (x : d2b_X n) (i : Fin n) (k : Fin 3) (s t : ℝ) :
    IntervalIntegrable (fun t => d2b_bb x t i k) volume s t :=
  (((d2b_bb_memLp' x i k).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private theorem d2b_P_cont (x : d2b_X n) : Continuous (d2b_P x) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  exact continuous_const.add (intervalIntegral.continuous_primitive (d2b_bb_ii x i k) 0)

private theorem d2b_fin (t : ℝ) : d2b_rho (Icc 0 t) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne

/-- Evaluation of the path as an inner product. -/
private noncomputable def d2b_ev (t : ℝ) (i : Fin n) (k : Fin 3) : d2b_X n :=
  indicatorConstLp 2 measurableSet_Icc (d2b_fin t) (EuclideanSpace.single (i, k) (1 : ℝ))

private theorem d2b_ev_norm {t : ℝ} (ht : 0 < t) (i : Fin n) (k : Fin 3) :
    ‖(d2b_ev t i k : d2b_X n)‖ ≤ 1 + t := by
  unfold d2b_ev
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  have h : d2b_rho.real (Icc 0 t) = 1 + t := by
    unfold d2b_rho Measure.real
    rw [add_apply, Measure.restrict_apply measurableSet_Icc]
    have : Icc 0 t ∩ Ioi 0 = Ioc (0 : ℝ) t := by ext; simp; grind
    rw [this, Real.volume_Ioc, Measure.dirac_apply' _ measurableSet_Icc]
    rw [indicator_of_mem (left_mem_Icc.2 ht.le), Pi.one_apply, sub_zero,
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal ht.le, ENNReal.toReal_one,
      add_comm]
  rw [h]
  have e1 : ‖(EuclideanSpace.single (i, k) (1 : ℝ) : d2b_H n)‖ = 1 := by simp
  rw [e1, one_mul, ENNReal.toReal_ofNat]
  calc (1 + t) ^ (1 / 2 : ℝ) ≤ (1 + t) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = 1 + t := Real.rpow_one _

private theorem d2b_P_eq (x : d2b_X n) {t : ℝ} (ht : 0 < t) (i : Fin n) (k : Fin 3) :
    d2b_P x t i k = inner ℝ x (d2b_ev t i k) := by
  rw [real_inner_comm]
  unfold d2b_ev
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  have h1 : d2b_rho.restrict (Icc 0 t) = volume.restrict (Ioc 0 t) + Measure.dirac 0 := by
    unfold d2b_rho
    rw [Measure.restrict_add, Measure.restrict_restrict measurableSet_Icc]
    have : Icc 0 t ∩ Ioi 0 = Ioc (0 : ℝ) t := by ext; simp; grind
    rw [this, restrict_dirac' measurableSet_Icc, ite_eq_left ⟨le_rfl, ht.le⟩]
  have h2 : ∀ s, inner ℝ (EuclideanSpace.single (i, k) (1 : ℝ)) (x s) = x s (i, k) := by
    intro s; simp [EuclideanSpace.inner_single_left]
  simp_rw [h2]
  have hi1 : Integrable (fun s => x s (i, k)) (volume.restrict (Ioc 0 t)) :=
    ((d2b_memLp_coord x i k).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc 0 t ⊆ _) le_rfl)).integrable (by norm_num)
  rw [h1, integral_add_measure hi1 (integrable_dirac (by simp)), integral_dirac]
  · unfold d2b_P cpath prim d2b_cc
    rw [intervalIntegral.integral_of_le ht.le, add_comm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp [d2b_bb, hs.1]

private theorem d2b_P_bound (x : d2b_X n) {t : ℝ} (ht : 0 < t) (i : Fin n) (k : Fin 3) :
    |d2b_P x t i k| ≤ ‖x‖ * (1 + t) := by
  rw [d2b_P_eq x ht]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (d2b_ev_norm ht i k) (norm_nonneg _))

private theorem d2b_P_add (x y : d2b_X n) {t : ℝ} (ht : 0 < t) :
    d2b_P (x + y) t = d2b_P x t + d2b_P y t := by
  ext i k
  simp only [Pi.add_apply, d2b_P_eq _ ht, inner_add_left]

private theorem d2b_P_smul (r : ℝ) (x : d2b_X n) {t : ℝ} (ht : 0 < t) :
    d2b_P (r • x) t = r • d2b_P x t := by
  ext i k
  simp only [Pi.smul_apply, d2b_P_eq _ ht, inner_smul_left, smul_eq_mul]
  simp

private theorem d2b_bb_add (x y : d2b_X n) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    d2b_bb (x + y) t = d2b_bb x t + d2b_bb y t := by
  filter_upwards [(d2b_ae.1 (Lp.coeFn_add x y)).1] with t ht
  ext i k
  simp only [d2b_bb, Pi.add_apply]
  split_ifs
  · rw [ht]; simp
  · simp

private theorem d2b_bb_smul (r : ℝ) (x : d2b_X n) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    d2b_bb (r • x) t = r • d2b_bb x t := by
  filter_upwards [(d2b_ae.1 (Lp.coeFn_smul r x)).1] with t ht
  ext i k
  simp only [d2b_bb, Pi.smul_apply]
  split_ifs
  · rw [ht]; simp
  · simp

private theorem d2b_normsq (x : d2b_X n) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ∫ t in Ioi (0 : ℝ), ‖x t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have key : ∀ f : ℝ → ℝ, Integrable f (volume.restrict (Ioi (0 : ℝ))) →
      ∫ t, f t ∂d2b_rho = f 0 + ∫ t in Ioi (0 : ℝ), f t := by
    intro f hf
    unfold d2b_rho
    rw [integral_add_measure hf (integrable_dirac (by simp)), integral_dirac, add_comm]
  have h : MemLp x 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (Lp.memLp x).mono_measure (Measure.le_add_right le_rfl)
  exact key _ (h.integrable_norm_pow (by norm_num))

private theorem d2b_bb_sq_le (x y : d2b_X n) (i : Fin n) (k : Fin 3) :
    ∫ t in Ioi (0 : ℝ), (d2b_bb x t i k - d2b_bb y t i k) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [d2b_normsq]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((d2b_bb_memLp x i k).sub (d2b_bb_memLp y i k)).integrable_sq
  · have h : MemLp (x - y : d2b_X n) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      (Lp.memLp (x - y)).mono_measure (Measure.le_add_right le_rfl)
    exact h.integrable_norm_pow (by norm_num)
  · filter_upwards [(d2b_ae.1 (Lp.coeFn_sub x y)).1, self_mem_ae_restrict measurableSet_Ioi]
      with t ht ht0
    have e : d2b_bb x t i k - d2b_bb y t i k = (x - y : d2b_X n) t (i, k) := by
      rw [ht]; simp [d2b_bb, mem_Ioi.1 ht0]
    rw [e]
    have := PiLp.norm_apply_le ((x - y : d2b_X n) t) (i, k)
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The path of an element with prescribed data. -/
private theorem d2b_exists_of_data (a0 : Fin n → Fin 3 → ℝ) (β : ℝ → Fin n → Fin 3 → ℝ)
    (hβ : ∀ i k, MemLp (fun t => β t i k) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∃ v : d2b_X n, d2b_cc v = a0 ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), d2b_bb v t = β t) ∧
      (∀ t, 0 < t → d2b_P v t = cpath a0 β t) ∧
      ‖v‖ ^ 2 = (∑ i, ∑ k, a0 i k ^ 2) + ∑ i, ∑ k, ∫ t in Ioi (0 : ℝ), β t i k ^ 2 := by
  classical
  let f : ℝ → d2b_H n := fun t => WithLp.toLp 2 (fun j => if t = 0 then a0 j.1 j.2 else β t j.1 j.2)
  have hf : MemLp f 2 d2b_rho := by
    refine MemLp.of_eval_piLp fun j => ?_
    unfold d2b_rho
    refine memLp_add_measure.2 ⟨?_, ?_⟩
    · refine (hβ j.1 j.2).ae_eq ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      simp [f, (mem_Ioi.1 ht).ne']
    · exact (memLp_const (a0 j.1 j.2)).ae_eq (by rw [Filter.EventuallyEq, ae_dirac_eq]; simp [f])
  have hv := d2b_ae.1 hf.coeFn_toLp
  have hb : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), d2b_bb (hf.toLp f) t = β t := by
    filter_upwards [hv.1, self_mem_ae_restrict measurableSet_Ioi] with t ht ht0
    ext i k
    simp only [d2b_bb, mem_Ioi.1 ht0, ite_true]
    rw [ht]
    simp [f, (mem_Ioi.1 ht0).ne']
  have hc : d2b_cc (hf.toLp f) = a0 := by
    ext i k
    unfold d2b_cc
    rw [hv.2]
    simp [f]
  refine ⟨hf.toLp f, hc, hb, ?_, ?_⟩
  · intro t ht
    ext i k
    unfold d2b_P cpath prim
    rw [hc]
    congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hb] with s hs
    rw [hs]
  · rw [d2b_normsq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hc i) k
      unfold d2b_cc at this
      rw [this, Real.norm_eq_abs, sq_abs]
    · have e : ∫ t in Ioi (0 : ℝ), ‖(hf.toLp f) t‖ ^ 2 =
          ∫ t in Ioi (0 : ℝ), ∑ i, ∑ k, β t i k ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hv.1, self_mem_ae_restrict measurableSet_Ioi] with t ht ht0
        rw [ht, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp [f, (mem_Ioi.1 ht0).ne']
      rw [e, integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        exact fun k _ => (hβ i k).integrable_sq
      · exact fun i _ => integrable_finsetSum _ fun k _ => (hβ i k).integrable_sq

/-- Elements with a continuous compactly supported representative. -/
private noncomputable def d2b_D (n : ℕ) : Submodule ℝ (d2b_X n) where
  carrier := {x | ∃ β : ℝ → d2b_H n, Continuous β ∧ HasCompactSupport β ∧ x =ᵐ[d2b_rho] β}
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro x y ⟨β, h1, h2, h3⟩ ⟨γ, h4, h5, h6⟩
    exact ⟨β + γ, h1.add h4, h2.add h5, (Lp.coeFn_add x y).trans (h3.add h6)⟩
  smul_mem' := by
    rintro r x ⟨β, h1, h2, h3⟩
    exact ⟨r • β, h1.const_smul r, h2.smul_left (f := fun _ => r),
      (Lp.coeFn_smul r x).trans (h3.const_smul r)⟩

private theorem d2b_D_dense : Dense (d2b_D n : Set (d2b_X n)) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨β, h1, h2, h3, h4⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by simp [hε])
  refine ⟨h4.toLp β, ⟨β, h3, h1, h4.coeFn_toLp⟩, ?_⟩
  have e : x = (Lp.memLp x).toLp x := (Lp.toLp_coeFn x _).symm
  rw [dist_eq_norm]
  conv_lhs => rw [e]
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  calc _ ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono (by simp) h2
    _ < ε := by rw [ENNReal.toReal_ofReal (by linarith)]; linarith

/-- Data of the approximate problem. -/
private structure d2b_Data {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ) (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) (lam : ℝ) : Prop where
  hK : p.Ordered
  hΩo : IsOpen Ω
  hΩb : Bornology.IsBounded Ω
  hf : ReactionHypotheses fc fm fh
  hJ : ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2 (Qinf Ω)
  hJt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i, MemLp (J t i) 2 (volume.restrict Ω)
  hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω)
  he : ∀ k, IsH1 Ω (e k) (De k)
  hem : ∀ k, Measurable (e k)
  hDem : ∀ k i, Measurable (De k i)
  hlam : 0 < lam

private theorem d2b_fd_sp (w d : ℝ × ℝ) : fderiv ℝ (fun w : ℝ × ℝ => sp w.1) w d =
    Real.exp w.1 / (1 + Real.exp w.1) * d.1 := by
  have h := (hasDerivAt_sp w.1).comp_hasFDerivAt w (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => sp w.1) _ w := h
  rw [h2.fderiv]
  simp

private theorem d2b_st_state {p : Params} (S : Entropy p) {N : ℕ} (e : ℕ → E N → ℝ)
    (c : ℝ → Fin n → Fin 3 → ℝ) (t : ℝ) (x : E N) :
    (S.st e c 0 t x, S.st e c 1 t x, S.st e c 2 t x) ∈ closedState :=
  ⟨(S.U1_pos _).le, (S.U2_pos _).le, (S.sum_lt _).le, (sp_pos _).le⟩

private theorem d2b_st_h1 {p : Params} (S : Entropy p) {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    (he : ∀ k, IsH1 Ω (e k) (De k)) (c : ℝ → Fin n → Fin 3 → ℝ) (k : Fin 3) (t : ℝ) :
    IsH1 Ω (S.st e c k t) (S.dst e De c k t) := by
  have hc := isH1_comb hΩo he (c t)
  fin_cases k
  · exact chain_rule hΩo hΩb (hc 0) (hc 1) S.U1_smooth S.U1_deriv
  · exact chain_rule hΩo hΩb (hc 0) (hc 1) S.U2_smooth S.U2_deriv
  · have h : IsH1 Ω (fun x => sp (comb e (c t) 2 x)) (fun i x => fderiv ℝ (fun w : ℝ × ℝ => sp w.1)
        (comb e (c t) 2 x, comb e (c t) 2 x)
        (comb (fun m => De m i) (c t) 2 x, comb (fun m => De m i) (c t) 2 x)) := by
      refine chain_rule (F := fun w : ℝ × ℝ => sp w.1) (B := 1) hΩo hΩb (hc 2) (hc 2)
        ((contDiff_sp.of_le (by exact_mod_cast le_top)).comp contDiff_fst) ?_
      intro w
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => ?_
      rw [d2b_fd_sp, norm_mul, one_mul]
      have h1 : ‖Real.exp w.1 / (1 + Real.exp w.1)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).2 (by linarith)
      calc _ ≤ 1 * ‖d.1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ ‖d‖ := by rw [one_mul]; exact norm_fst_le d
    simp only [d2b_fd_sp] at h
    exact h

private theorem d2b_aform_congr {p : Params} (S : Entropy p) {N : ℕ} (Ω : Set (E N))
    (fc fm fh : ℝ × ℝ × ℝ → ℝ) (J J' : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ)
    (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) (lam Lam : ℝ) (c c' : ℝ → Fin n → Fin 3 → ℝ)
    (a b : Fin n → Fin 3 → ℝ) (t : ℝ) (h : c t = c' t) (hJ : J t = J' t) :
    aform S Ω fc fm fh J u0 e De lam Lam c a b t =
      aform S Ω fc fm fh J' u0 e De lam Lam c' a b t := by
  unfold aform gpair FluxAt ReacAt Entropy.st Entropy.dst
  simp only [h, hJ]

private theorem d2b_gpair_congr {p : Params} {N : ℕ} (Ω : Set (E N))
    (fc fm fh : ℝ × ℝ × ℝ → ℝ) (J J' : ℝ → Fin N → E N → ℝ) (u : Fin 3 → ℝ → E N → ℝ)
    (Du : Fin 3 → ℝ → Fin N → E N → ℝ) (k : Fin 3) (t : ℝ) (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ)
    (hJ : J t = J' t) :
    gpair p Ω fc fm fh J u Du k t φ Dφ = gpair p Ω fc fm fh J' u Du k t φ Dφ := by
  unfold gpair FluxAt
  simp only [hJ]

private theorem d2b_enrg_congr {p : Params} (S : Entropy p) {N : ℕ} (Ω : Set (E N))
    (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) (c c' : ℝ → Fin n → Fin 3 → ℝ) (t : ℝ) (h : c t = c' t) :
    enrg S Ω e De c t = enrg S Ω e De c' t := by
  unfold enrg Entropy.st Entropy.dst
  simp only [h]

private theorem d2b_int_comb {N : ℕ} {Ω : Set (E N)} {V : E N → ℝ}
    (hV : MemLp V 2 (volume.restrict Ω))
    {f : ℕ → E N → ℝ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω)) (a : Fin n → Fin 3 → ℝ)
    (k : Fin 3) : ∫ x in Ω, V x * comb f a k x = ∑ i : Fin n, a i k * ∫ x in Ω, V x * f i x := by
  have e : ∀ x, V x * comb f a k x = ∑ i : Fin n, a i k * (V x * f i x) := by
    intro x
    unfold comb
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · exact fun i _ => (hV.integrable_mul (hf i)).const_mul _

private theorem d2b_comb_memLp {N : ℕ} {Ω : Set (E N)}
    {f : ℕ → E N → ℝ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω)) (a : Fin n → Fin 3 → ℝ)
    (k : Fin 3) : MemLp (comb f a k) 2 (volume.restrict Ω) := by
  unfold comb
  exact memLp_finsetSum _ fun i _ => (hf i).const_mul _

private theorem d2b_expand {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (c : ℝ → Fin n → Fin 3 → ℝ)
    (a b : Fin n → Fin 3 → ℝ) {t : ℝ} (hJt : ∀ i, MemLp (J t i) 2 (volume.restrict Ω)) :
    aform S Ω fc fm fh J u0 e De lam Lam c a b t = ∑ k, ∑ i : Fin n, wt Lam k *
      ((lam * a i k - b i k) * (∫ x in Ω, (S.st e c k t x - u0 k x) * e i x) -
        a i k * gpair p Ω fc fm fh J (S.st e c) (S.dst e De c) k t (e i) (De i)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact H.hΩb.measure_lt_top⟩
  have hh := fun k => d2b_st_h1 S H.hΩo H.hΩb H.he c k t
  have hst : ∀ᵐ x ∂(volume.restrict Ω),
      (S.st e c 0 t x, S.st e c 1 t x, S.st e c 2 t x) ∈ closedState :=
    ae_of_all _ (d2b_st_state S e c t)
  unfold aform
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  have hV : MemLp (fun x => S.st e c k t x - u0 k x) 2 (volume.restrict Ω) :=
    (hh k).1.sub (H.hu0 k)
  have hF : ∀ i, MemLp (FluxAt p J (S.st e c) (S.dst e De c) k t i) 2 (volume.restrict Ω) :=
    fun i => flux_memLp p H.hK k hst (hh 0).1.aestronglyMeasurable
      (hh 1).1.aestronglyMeasurable (hh 2).1.aestronglyMeasurable ((hh 0).2 i).1 ((hh 1).2 i).1
      ((hh 2).2 i).1 (hJt i)
  have hR : MemLp (ReacAt fc fm fh (S.st e c) k t) 2 (volume.restrict Ω) :=
    reac_memLp H.hf k hst (hh 0).1.aestronglyMeasurable (hh 1).1.aestronglyMeasurable (hh 2).1
  congr 1
  · have e1 : ∀ x, (S.st e c k t x - u0 k x) * (lam * comb e a k x - comb e b k x) =
        lam * ((S.st e c k t x - u0 k x) * comb e a k x) -
          (S.st e c k t x - u0 k x) * comb e b k x := fun x => by ring
    simp_rw [e1]
    rw [integral_sub, integral_const_mul, d2b_int_comb hV (fun k => (H.he k).1),
      d2b_int_comb hV (fun k => (H.he k).1), Finset.mul_sum, ← Finset.sum_sub_distrib]
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact (hV.integrable_mul (d2b_comb_memLp (fun k => (H.he k).1) a k)).const_mul _
    · exact hV.integrable_mul (d2b_comb_memLp (fun k => (H.he k).1) b k)
  · unfold gpair
    simp_rw [mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      d2b_int_comb hR (fun k => (H.he k).1)]
    congr 2
    rw [integral_finsetSum]
    · simp_rw [d2b_int_comb (hF _) (fun k => ((H.he k).2 _).1)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum, Finset.mul_sum]
      exact fun i _ => (hF i).integrable_mul ((H.he m).2 i).1
    · exact fun i _ => (hF i).integrable_mul (d2b_comb_memLp (fun k => ((H.he k).2 i).1) a k)

private theorem d2b_aform_add {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (c : ℝ → Fin n → Fin 3 → ℝ)
    (a b a' b' : Fin n → Fin 3 → ℝ) {t : ℝ} (hJt : ∀ i, MemLp (J t i) 2 (volume.restrict Ω)) :
    aform S Ω fc fm fh J u0 e De lam Lam c (a + a') (b + b') t =
      aform S Ω fc fm fh J u0 e De lam Lam c a b t +
        aform S Ω fc fm fh J u0 e De lam Lam c a' b' t := by
  rw [d2b_expand S H c _ _ hJt, d2b_expand S H c _ _ hJt, d2b_expand S H c _ _ hJt,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private theorem d2b_aform_smul {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (c : ℝ → Fin n → Fin 3 → ℝ) (r : ℝ)
    (a b : Fin n → Fin 3 → ℝ) {t : ℝ} (hJt : ∀ i, MemLp (J t i) 2 (volume.restrict Ω)) :
    aform S Ω fc fm fh J u0 e De lam Lam c (r • a) (r • b) t =
      r * aform S Ω fc fm fh J u0 e De lam Lam c a b t := by
  rw [d2b_expand S H c _ _ hJt, d2b_expand S H c _ _ hJt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The form evaluated on elements of the coefficient space. -/
private noncomputable def d2b_T {p : Params} (S : Entropy p) {N : ℕ} (Ω : Set (E N))
    (fc fm fh : ℝ × ℝ × ℝ → ℝ) (J : ℝ → Fin N → E N → ℝ) (u0 : Fin 3 → E N → ℝ)
    (e : ℕ → E N → ℝ) (De : ℕ → Fin N → E N → ℝ) (lam Lam : ℝ) (x v : d2b_X n) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
    aform S Ω fc fm fh J u0 e De lam Lam (d2b_P x) (d2b_P v t) (d2b_bb v t) t

private theorem d2b_P_tendsto {xm : ℕ → d2b_X n} {x : d2b_X n}
    (h : ∀ y, Tendsto (fun m => inner ℝ (xm m) y) atTop (𝓝 (inner ℝ x y))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => d2b_P (xm m) t) atTop (𝓝 (d2b_P x t)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
  simp only [d2b_P_eq _ ht]
  exact h _

private theorem d2b_T_tendsto {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) {xm vm : ℕ → d2b_X n} {x v : d2b_X n} {B : ℝ}
    (hB : ∀ m, ‖xm m‖ ≤ B)
    (hx : ∀ y, Tendsto (fun m => inner ℝ (xm m) y) atTop (𝓝 (inner ℝ x y)))
    (hv : Tendsto vm atTop (𝓝 v)) :
    Tendsto (fun m => d2b_T S Ω fc fm fh J u0 e De lam Lam (xm m) (vm m)) atTop
      (𝓝 (d2b_T S Ω fc fm fh J u0 e De lam Lam x v)) := by
  obtain ⟨B', hB'⟩ := hv.norm.bddAbove_range
  have hB'' : ∀ m, ‖vm m‖ ≤ B' := fun m => hB' ⟨m, rfl⟩
  refine aform_tendsto S H.hK H.hΩo H.hΩb H.hf H.hJ H.hu0 H.he H.hem H.hDem H.hlam
    (K := max B B') (cm := fun m => d2b_P (xm m)) (am := fun m => d2b_P (vm m))
    (bm := fun m => d2b_bb (vm m)) (fun m => d2b_P_cont _) (d2b_P_cont _) (fun m => d2b_P_cont _)
    (d2b_P_cont _) ?_ ?_ (fun t ht => d2b_P_tendsto hx ht)
    (fun t ht => d2b_P_tendsto (fun y => hv.inner tendsto_const_nhds) ht)
    (fun m => d2b_bb_memLp _) (d2b_bb_memLp _) ?_
  · intro m t ht i k
    exact (d2b_P_bound _ ht i k).trans
      (mul_le_mul_of_nonneg_right ((hB m).trans (le_max_left _ _)) (by linarith))
  · intro m t ht i k
    exact (d2b_P_bound _ ht i k).trans
      (mul_le_mul_of_nonneg_right ((hB'' m).trans (le_max_right _ _)) (by linarith))
  · intro i k
    have h0 : Tendsto (fun m => ‖vm m - v‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hv).pow 2
      simpa using this
    exact squeeze_zero (fun m => integral_nonneg fun t => sq_nonneg _)
      (fun m => d2b_bb_sq_le _ _ i k) h0

private theorem d2b_integrable {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (x v : d2b_X n) :
    IntegrableOn (fun t => Real.exp (-lam * t) *
      aform S Ω fc fm fh J u0 e De lam Lam (d2b_P x) (d2b_P v t) (d2b_bb v t) t) (Ioi (0 : ℝ)) := by
  refine aform_integrable S H.hK H.hΩo H.hΩb H.hf H.hJ H.hu0 H.he H.hem H.hDem H.hlam
    (K := max ‖x‖ ‖v‖) (d2b_P_cont _) (d2b_P_cont _) ?_ ?_ (d2b_bb_memLp _)
  · intro t ht i k
    exact (d2b_P_bound _ ht i k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · intro t ht i k
    exact (d2b_P_bound _ ht i k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

/-- The form as a continuous linear functional of the test element. -/
private noncomputable def d2b_TL {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam : ℝ} (Lam : ℝ)
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (x : d2b_X n) : d2b_X n →L[ℝ] ℝ where
  toFun := d2b_T S Ω fc fm fh J u0 e De lam Lam x
  map_add' v w := by
    unfold d2b_T
    rw [← integral_add (d2b_integrable S H x v) (d2b_integrable S H x w)]
    refine integral_congr_ae ?_
    filter_upwards [H.hJt, d2b_bb_add v w, self_mem_ae_restrict measurableSet_Ioi]
      with t h1 h2 h3
    rw [d2b_P_add v w h3, h2, d2b_aform_add S H _ _ _ _ _ h1, mul_add]
  map_smul' r v := by
    unfold d2b_T
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [H.hJt, d2b_bb_smul r v, self_mem_ae_restrict measurableSet_Ioi]
      with t h1 h2 h3
    rw [d2b_P_smul r v h3, h2, d2b_aform_smul S H _ _ _ _ h1]
    ring
  cont := by
    refine SeqContinuous.continuous fun vm v hv => ?_
    exact d2b_T_tendsto S H (B := ‖x‖) (fun _ => le_rfl) (fun _ => tendsto_const_nhds) hv

private theorem d2b_weak_bdd {xm : ℕ → d2b_X n} {x : d2b_X n}
    (h : ∀ y, Tendsto (fun m => inner ℝ (xm m) y) atTop (𝓝 (inner ℝ x y))) :
    ∃ B, ∀ m, ‖xm m‖ ≤ B := by
  have := banach_steinhaus (g := fun m => innerSL ℝ (xm m)) (fun y => by
    obtain ⟨C, hC⟩ := (h y).norm.bddAbove_range
    exact ⟨C, fun m => by simpa using hC ⟨m, rfl⟩⟩)
  obtain ⟨B, hB⟩ := this
  exact ⟨B, fun m => by simpa using hB m⟩

private theorem d2b_P_of_ae {x : d2b_X n} {a0 : Fin n → Fin 3 → ℝ} {β : ℝ → Fin n → Fin 3 → ℝ}
    (hc : d2b_cc x = a0) (hb : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), d2b_bb x t = β t)
    {t : ℝ} (ht : 0 < t) : d2b_P x t = cpath a0 β t := by
  ext i k
  unfold d2b_P cpath prim
  rw [hc]
  congr 1
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hb] with s hs
  rw [hs]

private theorem d2b_enrg_nonneg {p : Params} (S : Entropy p) {N : ℕ} (Ω : Set (E N))
    (e : ℕ → E N → ℝ)
    (De : ℕ → Fin N → E N → ℝ) (c : ℝ → Fin n → Fin 3 → ℝ) (t : ℝ) : 0 ≤ enrg S Ω e De c t := by
  unfold enrg h1sq
  exact Finset.sum_nonneg fun k _ => add_nonneg (integral_nonneg fun x => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)

private theorem d2b_energy_D {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam δ C : ℝ}
    (hE : ∀ (c0 : Fin n → Fin 3 → ℝ) (b : ℝ → Fin n → Fin 3 → ℝ), Continuous b →
      HasCompactSupport b →
        δ * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (cpath c0 b) t) - C ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
            aform S Ω fc fm fh J u0 e De lam Lam (cpath c0 b) (cpath c0 b t) (b t) t)
    {x : d2b_X n} (hx : x ∈ d2b_D n) :
    δ * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (d2b_P x) t) - C ≤
      d2b_T S Ω fc fm fh J u0 e De lam Lam x x := by
  obtain ⟨β, h1, h2, h3⟩ := hx
  obtain ⟨h4, h5⟩ := d2b_ae.1 h3
  let g : d2b_H n → Fin n → Fin 3 → ℝ := fun v i k => v (i, k)
  have hg : Continuous g := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact PiLp.continuous_apply 2 _ (i, k)
  have h := hE (g (β 0)) (g ∘ β) (hg.comp h1) (h2.comp_left (by ext i k; simp [g]))
  have hb : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), d2b_bb x t = (g ∘ β) t := by
    filter_upwards [h4, self_mem_ae_restrict measurableSet_Ioi] with t ht ht0
    ext i k
    simp only [d2b_bb, mem_Ioi.1 ht0, ite_true]
    rw [ht]
    rfl
  have hc : d2b_cc x = g (β 0) := by
    ext i k
    unfold d2b_cc
    rw [h5]
  have hP : ∀ t, 0 < t → d2b_P x t = cpath (g (β 0)) (g ∘ β) t := fun t ht =>
    d2b_P_of_ae hc hb ht
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [d2b_enrg_congr S Ω e De _ _ t (hP t ht)]
  · unfold d2b_T
    refine integral_congr_ae ?_
    filter_upwards [hb, self_mem_ae_restrict measurableSet_Ioi] with t ht ht0
    rw [ht, hP t ht0, d2b_aform_congr S Ω fc fm fh J J u0 e De lam Lam _ _ _ _ t (hP t ht0) rfl]

private theorem d2b_core {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam δ C ε : ℝ}
    (H : d2b_Data p Ω fc fm fh J u0 e De lam) (hδ : 0 < δ) (hε : 0 < ε)
    (hE : ∀ (c0 : Fin n → Fin 3 → ℝ) (b : ℝ → Fin n → Fin 3 → ℝ), Continuous b →
      HasCompactSupport b →
        δ * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (cpath c0 b) t) - C ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
            aform S Ω fc fm fh J u0 e De lam Lam (cpath c0 b) (cpath c0 b t) (b t) t) :
    ∃ x : d2b_X n, (∀ v, d2b_T S Ω fc fm fh J u0 e De lam Lam x v + ε * inner ℝ x v = 0) ∧
      δ * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (d2b_P x) t) + ε * ‖x‖ ^ 2 ≤ C ∧
      IntegrableOn (fun t => Real.exp (-lam * t) * enrg S Ω e De (d2b_P x) t) (Ioi (0 : ℝ)) := by
  let a : d2b_X n → d2b_X n →L[ℝ] ℝ := fun x => d2b_TL S Lam H x + ε • innerSL ℝ x
  have ha : ∀ x v, a x v = d2b_T S Ω fc fm fh J u0 e De lam Lam x v + ε * inner ℝ x v := by
    intro x v
    simp only [a, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rfl
  obtain ⟨x, hx⟩ := exists_zero a (d2b_D n) d2b_D_dense (by
    intro xm x hw v
    simp only [ha]
    obtain ⟨B, hB⟩ := d2b_weak_bdd hw
    exact (d2b_T_tendsto S H hB hw tendsto_const_nhds).add ((hw v).const_mul ε)) (C := C) hε (by
    intro x hx
    rw [ha, real_inner_self_eq_norm_sq]
    have h1 := d2b_energy_D S hE hx
    have h2 : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (d2b_P x) t :=
      integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (d2b_enrg_nonneg _ _ _ _ _ _)
    have h3 := mul_nonneg hδ.le h2
    linarith)
  obtain ⟨xm, hxm, hlim⟩ := mem_closure_iff_seq_limit.1 (d2b_D_dense x)
  obtain ⟨B, hB⟩ := hlim.norm.bddAbove_range
  have hB' : ∀ m, ‖xm m‖ ≤ B := fun m => hB ⟨m, rfl⟩
  have hw : ∀ y, Tendsto (fun m => inner ℝ (xm m) y) atTop (𝓝 (inner ℝ x y)) :=
    fun y => hlim.inner tendsto_const_nhds
  obtain ⟨hi, ht⟩ := enrg_tendsto S H.hΩb H.he H.hem H.hDem H.hlam (K := B)
    (cm := fun m => d2b_P (xm m)) (c := d2b_P x) (fun m => d2b_P_cont _) (d2b_P_cont _)
    (fun m t ht i k => (d2b_P_bound _ ht i k).trans
      (mul_le_mul_of_nonneg_right (hB' m) (by linarith)))
    (fun t ht => d2b_P_tendsto hw ht)
  have h1 := le_of_tendsto_of_tendsto' ((ht.const_mul δ).sub_const C)
    (d2b_T_tendsto S H hB' hw hlim) (fun m => d2b_energy_D S hE (hxm m))
  have h2 := hx x
  rw [ha, real_inner_self_eq_norm_sq] at h2
  exact ⟨x, fun v => by rw [← ha]; exact hx v, by linarith, hi⟩

/-- The total flux switched off at time `m`. -/
private noncomputable def d2b_Jc {N : ℕ} (J : ℝ → Fin N → E N → ℝ) (m : ℕ) (t : ℝ) (i : Fin N)
    (x : E N) : ℝ := if t < m then J t i x else 0

private theorem d2b_Jc_of_lt {N : ℕ} (J : ℝ → Fin N → E N → ℝ) {m : ℕ} {t : ℝ} (h : t < m) :
    d2b_Jc J m t = J t := by
  ext i x
  simp [d2b_Jc, h]

private theorem d2b_Jc_of_le {N : ℕ} (J : ℝ → Fin N → E N → ℝ) {m : ℕ} {t : ℝ} (h : (m : ℝ) ≤ t) :
    d2b_Jc J m t = 0 := by
  ext i x
  simp [d2b_Jc, not_lt.2 h]

private theorem d2b_Jc_ind {N : ℕ} (J : ℝ → Fin N → E N → ℝ) (m : ℕ) (i : Fin N) :
    (fun q : ℝ × E N => d2b_Jc J m q.1 i q.2) =
      (Iio (m : ℝ) ×ˢ (univ : Set (E N))).indicator (fun q : ℝ × E N => J q.1 i q.2) := by
  ext q
  by_cases h : q.1 < m <;> simp [d2b_Jc, h]

private theorem d2b_Jc_adm {N : ℕ} {Ω : Set (E N)} {J : ℝ → Fin N → E N → ℝ}
    (hJ : TotalFluxAdmissible Ω J) (m : ℕ) : TotalFluxAdmissible Ω (d2b_Jc J m) := by
  refine ⟨fun T hT i => ?_, ?_⟩
  · rw [d2b_Jc_ind]
    exact (hJ.1 T hT i).indicator (measurableSet_Iio.prod MeasurableSet.univ).nullMeasurableSet
  · filter_upwards [hJ.2] with t ht
    rcases lt_or_ge t (m : ℝ) with h | h
    · rw [d2b_Jc_of_lt J h]
      exact ht
    · rw [d2b_Jc_of_le J h]
      refine ⟨fun i => MemLp.zero, fun φ Dφ _ _ => ?_⟩
      simp

private theorem d2b_Jc_mem {N : ℕ} {Ω : Set (E N)} {J : ℝ → Fin N → E N → ℝ}
    (hJ : TotalFluxAdmissible Ω J) (m : ℕ) (i : Fin N) :
    MemLp (fun q : ℝ × E N => d2b_Jc J m q.1 i q.2) 2 (Qinf Ω) := by
  rw [d2b_Jc_ind, memLp_indicator_iff_restrict
    (measurableSet_Iio.prod MeasurableSet.univ).nullMeasurableSet, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iio]
  have h := hJ.1 (m + 1) (by positivity) i
  refine h.mono_measure (Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl)
  intro t ht
  exact ⟨ht.2, lt_trans (mem_Iio.1 ht.1) (by linarith)⟩

private theorem d2b_comb_meas {N : ℕ} {f : ℕ → E N → ℝ} (hf : ∀ k, Measurable (f k))
    {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) :
    Measurable (fun q : ℝ × E N => comb f (c q.1) k q.2) := by
  unfold comb
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h1 : Measurable (fun t => c t i k) :=
    ((continuous_apply k).comp ((continuous_apply i).comp hc)).measurable
  exact (h1.comp measurable_fst).mul ((hf i).comp measurable_snd)

private theorem d2b_st_meas {p : Params} (S : Entropy p) {N : ℕ} {e : ℕ → E N → ℝ}
    (hem : ∀ k, Measurable (e k)) {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) :
    Measurable (fun q : ℝ × E N => S.st e c k q.1 q.2) := by
  have h := d2b_comb_meas hem hc
  fin_cases k
  · exact S.U1_smooth.continuous.measurable.comp ((h 0).prodMk (h 1))
  · exact S.U2_smooth.continuous.measurable.comp ((h 0).prodMk (h 1))
  · exact contDiff_sp.continuous.measurable.comp (h 2)

private theorem d2b_dst_meas {p : Params} (S : Entropy p) {N : ℕ} {e : ℕ → E N → ℝ}
    {De : ℕ → Fin N → E N → ℝ} (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i))
    {c : ℝ → Fin n → Fin 3 → ℝ} (hc : Continuous c) (k : Fin 3) (i : Fin N) :
    Measurable (fun q : ℝ × E N => S.dst e De c k q.1 i q.2) := by
  have h := d2b_comb_meas hem hc
  have h' := d2b_comb_meas (f := fun m => De m i) (fun m => hDem m i) hc
  have hF : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F → Measurable (fun q : ℝ × E N =>
      fderiv ℝ F (comb e (c q.1) 0 q.2, comb e (c q.1) 1 q.2)
        (comb (fun m => De m i) (c q.1) 0 q.2, comb (fun m => De m i) (c q.1) 1 q.2)) := by
    intro F hF
    have h1 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ F z.1 z.2) :=
      ((hF.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    exact h1.measurable.comp (((h 0).prodMk (h 1)).prodMk ((h' 0).prodMk (h' 1)))
  fin_cases k
  · exact hF _ S.U1_smooth
  · exact hF _ S.U2_smooth
  · exact ((Real.measurable_exp.comp (h 2)).div
      ((Real.measurable_exp.comp (h 2)).const_add 1)).mul (h' 2)

private theorem d2b_slice_bound {N : ℕ} {Ω : Set (E N)} {f : ℝ × E N → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} {lam C : ℝ} (hlam : 0 < lam) (hg0 : ∀ t, 0 ≤ g t)
    (hi : ∀ t, 0 < t → MemLp (fun x => f (t, x)) 2 (volume.restrict Ω))
    (hle : ∀ t, 0 < t → ∫ x in Ω, f (t, x) ^ 2 ≤ g t)
    (hg : IntegrableOn (fun t => Real.exp (-lam * t) * g t) (Ioi (0 : ℝ)))
    (hC : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g t ≤ C) {T : ℝ} :
    MemLp f 2 (QT Ω T) ∧ ∫ q, f q ^ 2 ∂(QT Ω T) ≤ Real.exp (lam * T) * C := by
  have hs : Ioo (0 : ℝ) T ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hg' : IntegrableOn (fun t => Real.exp (lam * T) * (Real.exp (-lam * t) * g t))
      (Ioo (0 : ℝ) T) := (hg.mono_set hs).const_mul _
  have hpt : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫ x in Ω, f (t, x) ^ 2 ≤ Real.exp (lam * T) * (Real.exp (-lam * t) * g t) := by
    intro t ht
    refine (hle t ht.1).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (hg0 t) (Real.one_le_exp ?_)
    nlinarith [ht.2]
  have hm : AEStronglyMeasurable (fun t => ∫ x in Ω, f (t, x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((hf.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hint : Integrable (fun q => f q ^ 2) (QT Ω T) := by
    refine (integrable_prod_iff (hf.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      exact (hi t ht.1).integrable_sq
    · refine Integrable.mono' hg' ?_ ?_
      · simpa using hm
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        have : ∀ x, ‖f (t, x) ^ 2‖ = f (t, x) ^ 2 := fun x => Real.norm_of_nonneg (sq_nonneg _)
        simp_rw [this]
        rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
        exact hpt t ht
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hint, ?_⟩
  rw [integral_prod _ hint]
  calc ∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, f (t, x) ^ 2
      ≤ ∫ t in Ioo (0 : ℝ) T, Real.exp (lam * T) * (Real.exp (-lam * t) * g t) :=
        setIntegral_mono_on hint.integral_prod_left hg' measurableSet_Ioo hpt
    _ = Real.exp (lam * T) * ∫ t in Ioo (0 : ℝ) T, Real.exp (-lam * t) * g t :=
        integral_const_mul _ _
    _ ≤ Real.exp (lam * T) * C := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hC) (Real.exp_pos _).le
        exact setIntegral_mono_set hg (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (hg0 t))
          (ae_of_all _ hs)

private theorem d2b_eqn {N : ℕ} {p : Params} (S : Entropy p) {Ω : Set (E N)}
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} {J J' : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ}
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} {lam Lam C ε : ℝ} (hLam : 0 < Lam)
    (H : d2b_Data p Ω fc fm fh J' u0 e De lam) (hε : 0 < ε)
    {x : d2b_X n} (hx : ∀ v, d2b_T S Ω fc fm fh J' u0 e De lam Lam x v + ε * inner ℝ x v = 0)
    (hC : ε * ‖x‖ ^ 2 ≤ C) {T : ℝ} (hT : 0 < T) (hJJ : ∀ t < T, J' t = J t) (i : Fin n) (k : Fin 3)
    (x0 : ℝ) (b : ℝ → ℝ) (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) (h0 : prim x0 b T = 0) :
    |∫ t in Ioo (0 : ℝ) T, Real.exp (-lam * t) *
        ((lam * prim x0 b t - b t) * (∫ x' in Ω, (S.st e (d2b_P x) k t x' - u0 k x') * e i x') -
          prim x0 b t * gpair p Ω fc fm fh J (S.st e (d2b_P x)) (S.dst e De (d2b_P x)) k t (e i)
            (De i))| ≤
      Real.sqrt (C * ε) * (1 + 1 / Lam) *
        (|x0| + Real.sqrt (∫ t in Ioo (0 : ℝ) T, b t ^ 2)) := by
  classical
  set b' : ℝ → ℝ := (Ioo 0 T).indicator b with hb'
  have hres : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 T) = volume.restrict (Ioo 0 T) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]
  have hbm : MemLp b' 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hb', memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, hres]
    exact hb
  let a0 : Fin n → Fin 3 → ℝ := fun j l => if j = i ∧ l = k then x0 else 0
  let β : ℝ → Fin n → Fin 3 → ℝ := fun s j l => if j = i ∧ l = k then b' s else 0
  obtain ⟨v, -, hv2, hv3, hv4⟩ := d2b_exists_of_data a0 β (fun j l => by
    by_cases h : j = i ∧ l = k
    · simpa [β, h] using hbm
    · simp only [β, h, ite_false]; exact MemLp.zero)
  have hsum : ∀ F : Fin 3 → Fin n → ℝ, (∀ l j, ¬(j = i ∧ l = k) → F l j = 0) →
      ∑ l, ∑ j, F l j = F k i := by
    intro F hF
    rw [Finset.sum_eq_single k, Finset.sum_eq_single i]
    · exact fun j _ hj => hF _ _ (fun h => hj h.1)
    · simp
    · exact fun l _ hl => Finset.sum_eq_zero fun j _ => hF _ _ (fun h => hl h.2)
    · simp
  have hnorm : ‖v‖ ^ 2 = x0 ^ 2 + ∫ t in Ioo (0 : ℝ) T, b t ^ 2 := by
    rw [hv4]
    congr 1
    · rw [Finset.sum_comm, hsum (fun l j => a0 j l ^ 2) (fun l j h => by simp [a0, h])]
      simp [a0]
    · rw [Finset.sum_comm, hsum (fun l j => ∫ t in Ioi (0 : ℝ), β t j l ^ 2)
        (fun l j h => by simp [β, h])]
      have : ∀ t, β t i k ^ 2 = (Ioo 0 T).indicator (fun t => b t ^ 2) t := by
        intro t
        by_cases h : t ∈ Ioo 0 T <;> simp [β, b', h]
      simp_rw [this]
      rw [integral_indicator measurableSet_Ioo, hres]
  have hprim1 : ∀ t, t ∈ Ioo 0 T → prim x0 b' t = prim x0 b t := by
    intro t ht
    unfold prim
    congr 1
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp [b', hs.1, lt_of_le_of_lt hs.2 ht.2]
  have hprim2 : ∀ t, T ≤ t → prim x0 b' t = 0 := by
    intro t ht
    rw [← h0]
    unfold prim
    congr 1
    rw [intervalIntegral.integral_of_le (hT.le.trans ht), intervalIntegral.integral_of_le hT.le,
      hb', integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      integral_Ioc_eq_integral_Ioo]
    congr 2
    ext s
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.1, h.2.le.trans ht⟩
  have hcp : ∀ t j l, cpath a0 β t j l = if j = i ∧ l = k then prim x0 b' t else 0 := by
    intro t j l
    unfold cpath
    by_cases h : j = i ∧ l = k
    · simp [a0, β, h]
    · simp only [a0, β, h, ite_false]
      simp [prim]
  set Z : ℝ → ℝ := fun t => Real.exp (-lam * t) *
        ((lam * prim x0 b t - b t) * (∫ x' in Ω, (S.st e (d2b_P x) k t x' - u0 k x') * e i x') -
          prim x0 b t * gpair p Ω fc fm fh J (S.st e (d2b_P x)) (S.dst e De (d2b_P x)) k t (e i)
            (De i)) with hZ
  have hTv : d2b_T S Ω fc fm fh J' u0 e De lam Lam x v = wt Lam k * ∫ t in Ioo (0 : ℝ) T, Z t := by
    unfold d2b_T
    have e1 : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        aform S Ω fc fm fh J' u0 e De lam Lam (d2b_P x) (d2b_P v t) (d2b_bb v t) t =
        ∫ t in Ioi (0 : ℝ), (Ioo 0 T).indicator (fun t => wt Lam k * Z t) t := by
      refine integral_congr_ae ?_
      filter_upwards [H.hJt, hv2, self_mem_ae_restrict measurableSet_Ioi] with t h1 h2 h3
      rw [d2b_expand S H _ _ _ h1, h2, hv3 t h3, hsum]
      · rw [hcp]
        simp only [β, and_self, ite_true]
        by_cases h : t ∈ Ioo 0 T
        · rw [hprim1 t h, indicator_of_mem h, hZ]
          simp only [b', indicator_of_mem h]
          rw [d2b_gpair_congr Ω fc fm fh J' J _ _ k t _ _ (hJJ t h.2)]
          ring
        · have hTt : T ≤ t := by
            by_contra hh
            exact h ⟨h3, not_le.1 hh⟩
          rw [hprim2 t hTt, indicator_of_notMem h]
          simp only [b', indicator_of_notMem h]
          ring
      · intro l j h
        rw [hcp]
        simp [β, h]
    rw [e1, integral_indicator measurableSet_Ioo, hres, integral_const_mul]
  have hw : 0 < wt Lam k := by fin_cases k <;> simp [wt, hLam]
  have hw' : 1 / wt Lam k ≤ 1 + 1 / Lam := by
    have : 0 < 1 / Lam := by positivity
    fin_cases k <;> simp [wt] <;> linarith [one_div Lam]
  have h2 := hx v
  rw [hTv] at h2
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  set s := ∫ t in Ioo (0 : ℝ) T, b t ^ 2 with hs
  have hs0 : 0 ≤ s := integral_nonneg fun t => sq_nonneg _
  have hv5 : ‖v‖ ≤ |x0| + Real.sqrt s := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hnorm]
    nlinarith [Real.sq_sqrt hs0, sq_abs x0, mul_nonneg (abs_nonneg x0) (Real.sqrt_nonneg s)]
  have hx5 : ε * ‖x‖ ≤ Real.sqrt (C * ε) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have h3 : |wt Lam k * ∫ t in Ioo (0 : ℝ) T, Z t| ≤
      Real.sqrt (C * ε) * (|x0| + Real.sqrt s) := by
    rw [eq_neg_of_add_eq_zero_left h2, abs_neg, abs_mul, abs_of_pos hε]
    calc ε * |inner ℝ x v| ≤ ε * (‖x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hε.le
      _ = (ε * ‖x‖) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul hx5 hv5 (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_pos hw] at h3
  calc |∫ t in Ioo (0 : ℝ) T, Z t| = (1 / wt Lam k) * (wt Lam k * |∫ t in Ioo (0 : ℝ) T, Z t|) := by
        field_simp
    _ ≤ (1 + 1 / Lam) * (Real.sqrt (C * ε) * (|x0| + Real.sqrt s)) :=
        mul_le_mul hw' h3 (by positivity) (by positivity)
    _ = _ := by ring

private theorem exists_approx {N : ℕ} {p : Params} (S : Entropy p) (hK : p.Ordered) {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    (hs0 : ∀ᵐ x ∂(volume.restrict Ω), (u0 0 x, u0 1 x, u0 2 x) ∈ closedState)
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    (hem : ∀ k, Measurable (e k)) (hDem : ∀ k i, Measurable (De k i)) :
    ∃ lam u Du, ApproxSeq p Ω fc fm fh J u0 e De lam u Du := by
  obtain ⟨lam, Lam, δ, C, hlam, hLam, hδ, hE⟩ := energy_smooth S hΩo hΩb hf hu0 hs0
  have H : ∀ m : ℕ, d2b_Data p Ω fc fm fh (d2b_Jc J m) u0 e De lam := fun m =>
    ⟨hK, hΩo, hΩb, hf, d2b_Jc_mem hJ m, (d2b_Jc_adm hJ m).2.mono fun t ht => ht.1, hu0, he, hem,
      hDem, hlam⟩
  have hεp : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hcore := fun n : ℕ => d2b_core (n := n) (Lam := Lam) (C := C) S (H n) hδ (hεp n)
    (fun c0 b hb hc => hE e De he hem hDem (d2b_Jc J n) (d2b_Jc_adm hJ n) (d2b_Jc_mem hJ n) n c0 b
      hb hc)
  choose x hx hxC hxi using hcore
  have hI0 : ∀ n, 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (d2b_P (x n)) t :=
    fun n => integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (d2b_enrg_nonneg _ _ _ _ _ _)
  have hI1 : ∀ n, ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * enrg S Ω e De (d2b_P (x n)) t ≤
      C / δ := by
    intro n
    rw [le_div_iff₀ hδ]
    have := hxC n
    have h2 : 0 ≤ 1 / ((n : ℝ) + 1) * ‖x n‖ ^ 2 := by positivity
    linarith
  have hI2 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) * ‖x n‖ ^ 2 ≤ C := by
    intro n
    have := hxC n
    have h2 := mul_nonneg hδ.le (hI0 n)
    linarith
  have hh1 := fun (n : ℕ) (k : Fin 3) (t : ℝ) => d2b_st_h1 S hΩo hΩb he (d2b_P (x n)) k t
  refine ⟨lam, fun n => S.st e (d2b_P (x n)), fun n => S.dst e De (d2b_P (x n)), ?_⟩
  refine ⟨fun n t y => d2b_st_state S e _ t y,
    fun n k => (d2b_st_meas S hem (d2b_P_cont _) k).aestronglyMeasurable,
    fun n k i => (d2b_dst_meas S hem hDem (d2b_P_cont _) k i).aestronglyMeasurable,
    fun n k t _ => hh1 n k t, ?_, ?_⟩
  · intro T _
    refine ⟨Real.exp (lam * T) * (C / δ), fun n k => ⟨?_, fun i => ?_⟩⟩
    · refine d2b_slice_bound (f := fun q : ℝ × E N => S.st e (d2b_P (x n)) k q.1 q.2)
        (d2b_st_meas S hem (d2b_P_cont _) k) hlam
        (fun t => d2b_enrg_nonneg S Ω e De (d2b_P (x n)) t) (fun t _ => (hh1 n k t).1) ?_ (hxi n)
        (hI1 n)
      intro t _
      refine le_trans (le_add_of_nonneg_right ?_) (Finset.single_le_sum
        (f := fun k => h1sq Ω (S.st e (d2b_P (x n)) k t) (S.dst e De (d2b_P (x n)) k t))
        (fun k _ => ?_) (Finset.mem_univ k))
      · exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
      · exact add_nonneg (integral_nonneg fun x => sq_nonneg _)
          (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
    · refine d2b_slice_bound (f := fun q : ℝ × E N => S.dst e De (d2b_P (x n)) k q.1 i q.2)
        (d2b_dst_meas S hem hDem (d2b_P_cont _) k i) hlam
        (fun t => d2b_enrg_nonneg S Ω e De (d2b_P (x n)) t) (fun t _ => ((hh1 n k t).2 i).1) ?_
        (hxi n) (hI1 n)
      intro t _
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => h1sq Ω (S.st e (d2b_P (x n)) k t) (S.dst e De (d2b_P (x n)) k t))
        (fun k _ => ?_) (Finset.mem_univ k))
      · refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _))
        exact Finset.single_le_sum
          (f := fun i => ∫ y in Ω, S.dst e De (d2b_P (x n)) k t i y ^ 2)
          (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)
      · exact add_nonneg (integral_nonneg fun x => sq_nonneg _)
          (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
  · intro T hT i k
    refine ⟨fun n => Real.sqrt (C * (1 / ((n : ℝ) + 1))) * (1 + 1 / Lam), ?_, ?_⟩
    · have h1 : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
      have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).mul_const (1 + 1 / Lam)
      simpa using h2
    · filter_upwards [eventually_gt_atTop i, eventually_ge_atTop ⌈T⌉₊] with n hn hnT x0 b hb h0
      have hnT' : T ≤ n := (Nat.le_ceil T).trans (by exact_mod_cast hnT)
      exact d2b_eqn S hLam (H n) (hεp n) (hx n) (hI2 n) hT
        (fun t ht => d2b_Jc_of_lt J (ht.trans_le hnT')) ⟨i, hn⟩ k x0 b hb h0

end

/-! ### Weak limits -/

section

private theorem e1a_weak_family {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type*}
    [Finite K]
    (f : ℕ → K → α → ℝ) (hf : ∀ n κ, MemLp (f n κ) 2 μ) (R : ℝ)
    (hR : ∀ n κ, ∫ x, (f n κ x) ^ 2 ∂μ ≤ R) :
    ∃ (φ : ℕ → ℕ) (z : K → α → ℝ), StrictMono φ ∧ (∀ κ, MemLp (z κ) 2 μ) ∧
      ∀ κ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, f (φ n) κ x * g x ∂μ) atTop
        (𝓝 (∫ x, z κ x * g x ∂μ)) := by
  classical
  have := Fintype.ofFinite K
  have hin (a b : Lp ℝ 2 μ) : inner ℝ a b = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  let F : ℕ → PiLp 2 (fun _ : K => Lp ℝ 2 μ) := fun n => WithLp.toLp 2 (fun κ => (hf n κ).toLp)
  have hFn (n) : ‖F n‖ ^ 2 ≤ Fintype.card K * R := by
    rw [PiLp.norm_sq_eq_of_L2]
    have : ∀ κ ∈ (Finset.univ : Finset K), ‖(F n) κ‖ ^ 2 ≤ R := by
      intro κ _
      rw [← real_inner_self_eq_norm_sq, hin]
      refine le_trans (le_of_eq ?_) (hR n κ)
      refine integral_congr_ae ?_
      filter_upwards [(hf n κ).coeFn_toLp] with x hx
      change ((hf n κ).toLp : α → ℝ) x * ((hf n κ).toLp : α → ℝ) x = _
      rw [hx, sq]
    simpa using Finset.sum_le_card_nsmul _ _ _ this
  set B : ℝ := Fintype.card K * R + 1 with hB
  have hB1 : 1 ≤ B := by
    have := (sq_nonneg _).trans (hFn 0)
    linarith
  have hB0 : 0 < B := by linarith
  have hFB (n) : ‖B⁻¹ • F n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB0.le), ← div_eq_inv_mul, div_le_one hB0]
    refine abs_le_of_sq_le_sq' ?_ hB0.le |>.2
    have := hFn n
    nlinarith
  obtain ⟨φ, hφ, z, -, hz⟩ :=
    WeakSequentialCompactness.exists_subseq_tendsto_inner
      (𝕜 := ℝ) (fun n => B⁻¹ • F n) hFB
  refine ⟨φ, fun κ => ((B • z) κ : Lp ℝ 2 μ), hφ, fun κ => Lp.memLp _, fun κ g hg => ?_⟩
  have key (y : PiLp 2 (fun _ : K => Lp ℝ 2 μ)) :
      inner ℝ y (WithLp.toLp 2 (Pi.single κ (hg.toLp)) : PiLp 2 (fun _ : K => Lp ℝ 2 μ)) =
        ∫ x, (y κ : α → ℝ) x * g x ∂μ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single κ]
    · rw [hin]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      simp [hx]
    · intro b _ hb
      simp [hb]
    · simp
  have h1 := (hz (WithLp.toLp 2 (Pi.single κ (hg.toLp)))).const_mul B
  rw [← real_inner_smul_left, key] at h1
  refine h1.congr fun n => ?_
  rw [← real_inner_smul_left, smul_smul, mul_inv_cancel₀ hB0.ne', one_smul, key]
  refine integral_congr_ae ?_
  filter_upwards [(hf (φ n) κ).coeFn_toLp] with x hx
  change ((hf (φ n) κ).toLp : α → ℝ) x * g x = _
  rw [hx]

private theorem e1a_QT {N : ℕ} {Ω : Set (E N)} (T : ℝ) :
    QT Ω T = (Qinf Ω).restrict (Ioo (0 : ℝ) T ×ˢ univ) := by
  unfold QT Qinf
  rw [Measure.prod_restrict, Measure.prod_restrict,
    Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 1
  ext ⟨t, x⟩
  simp only [mem_prod, mem_Ioo, mem_inter_iff, mem_univ, mem_Ioi]
  tauto

private theorem e1a_weak_all {N : ℕ} {Ω : Set (E N)} (hΩ : MeasurableSet Ω) {K : Type*} [Finite K]
    (f : ℕ → K → ℝ × E N → ℝ) (hfm : ∀ n κ, AEStronglyMeasurable (f n κ) (Qinf Ω))
    (hb : ∀ T > 0, ∃ C : ℝ, ∀ n κ, MemLp (f n κ) 2 (QT Ω T) ∧ ∫ q, (f n κ q) ^ 2 ∂(QT Ω T) ≤ C) :
    ∃ (φ : ℕ → ℕ) (z : K → ℝ × E N → ℝ), StrictMono φ ∧ (∀ κ, ∀ T > 0, MemLp (z κ) 2 (QT Ω T)) ∧
      ∀ κ, ∀ T > 0, ∀ g, MemLp g 2 (QT Ω T) →
        Tendsto (fun n => ∫ q, f (φ n) κ q * g q ∂(QT Ω T)) atTop
          (𝓝 (∫ q, z κ q * g q ∂(QT Ω T))) := by
  classical
  have hb' : ∀ m : ℕ, ∃ C : ℝ, ∀ n κ, MemLp (f n κ) 2 (QT Ω (m + 1)) ∧
      ∫ q, (f n κ q) ^ 2 ∂(QT Ω (m + 1)) ≤ C := fun m => hb _ (by positivity)
  choose C hC using hb'
  let a : ℕ → ℝ := fun m => (1 / 2) ^ m / (1 + |C m|)
  have ha (m) : 0 < a m := by positivity
  let ρ : ℝ → ℝ := fun t => Real.sqrt (a ⌊t⌋₊)
  have hρ (t) : 0 < ρ t := Real.sqrt_pos.2 (ha _)
  have hρm : Measurable ρ := by
    have h1 : Measurable (fun m : ℕ => Real.sqrt (a m)) := measurable_from_top
    exact h1.comp Nat.measurable_floor
  have hρq : Measurable (fun q : ℝ × E N => ρ q.1) := hρm.comp measurable_fst
  -- the weighted bound
  have hlin (n κ) : ∫⁻ q, ENNReal.ofReal ((ρ q.1 * f n κ q) ^ 2) ∂(Qinf Ω) ≤ 2 := by
    have hpt : ∀ᵐ q ∂(Qinf Ω), ENNReal.ofReal ((ρ q.1 * f n κ q) ^ 2) ≤
        ∑' m : ℕ, (Ioo (0 : ℝ) (m + 1) ×ˢ (univ : Set (E N))).indicator
          (fun q => ENNReal.ofReal (a m) * ENNReal.ofReal ((f n κ q) ^ 2)) q := by
      have h0 : ∀ᵐ q ∂(Qinf Ω), q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (E N)) := by
        unfold Qinf
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hΩ)] with q hq
        exact ⟨hq.1, mem_univ _⟩
      filter_upwards [h0] with q hq
      refine le_trans ?_ (le_tsum _ ⌊q.1⌋₊)
      have hq0 : (0 : ℝ) < q.1 := hq.1
      rw [indicator_of_mem]
      · rw [← ENNReal.ofReal_mul (ha _).le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [mul_pow, Real.sq_sqrt (ha _).le]
      · exact ⟨⟨hq0, Nat.lt_floor_add_one _⟩, mem_univ _⟩
    refine (lintegral_mono_ae hpt).trans ?_
    have hm2 : AEMeasurable (fun q => ENNReal.ofReal ((f n κ q) ^ 2)) (Qinf Ω) :=
      ((hfm n κ).aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_tsum (fun m => (hm2.const_mul _).indicator
      (measurableSet_Ioo.prod MeasurableSet.univ))]
    have h2 : (2 : ℝ≥0∞) = ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geometric_two,
        tsum_geometric_two]
      simp
    refine le_trans ?_ h2.ge
    refine tsum_le_tsum fun m => ?_
    rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), ← e1a_QT,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal ((hC m n κ).1.integrable_sq)
        (Eventually.of_forall fun q => sq_nonneg _), ← ENNReal.ofReal_mul (ha m).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := (hC m n κ).2
    have h4 : (0 : ℝ) < 1 + |C m| := by positivity
    calc a m * _ ≤ a m * (1 + |C m|) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (ha m).le
          linarith [le_abs_self (C m)]
      _ = _ := div_mul_cancel₀ _ h4.ne'
  have hFm (n κ) : AEStronglyMeasurable (fun q : ℝ × E N => ρ q.1 * f n κ q) (Qinf Ω) :=
    hρq.aestronglyMeasurable.mul (hfm n κ)
  have hint (n κ) : Integrable (fun q : ℝ × E N => (ρ q.1 * f n κ q) ^ 2) (Qinf Ω) := by
    refine ⟨(hFm n κ).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _)]
    exact (hlin n κ).trans_lt (by simp)
  have hFL (n κ) : MemLp (fun q : ℝ × E N => ρ q.1 * f n κ q) 2 (Qinf Ω) :=
    (memLp_two_iff_integrable_sq (hFm n κ)).2 (hint n κ)
  obtain ⟨φ, z, hφ, hz, hlim⟩ := e1a_weak_family (fun n κ q => ρ q.1 * f n κ q) hFL 2 (by
    intro n κ
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _)
      ((hFm n κ).pow 2)]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hlin n κ))
  -- lower bound of the weight on `(0, T)`
  have hlow (T : ℝ) : ∃ r > 0, ∀ t, t < T → r ≤ ρ t := by
    obtain ⟨m0, -, hm0⟩ := Finset.exists_min_image (Finset.range (⌊T⌋₊ + 1)) a ⟨0, by simp⟩
    refine ⟨Real.sqrt (a m0), Real.sqrt_pos.2 (ha _), fun t ht => Real.sqrt_le_sqrt ?_⟩
    exact hm0 _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ht.le)))
  have hmemT (T : ℝ) : ∀ᵐ q ∂(QT Ω T), q.1 < T := by
    rw [e1a_QT]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    exact hq.1.2
  have hle (T : ℝ) : QT Ω T ≤ Qinf Ω := by
    rw [e1a_QT]
    exact Measure.restrict_le_self
  have hdiv (T : ℝ) (v : ℝ × E N → ℝ) (hv : MemLp v 2 (QT Ω T)) :
      MemLp (fun q => v q / ρ q.1) 2 (QT Ω T) := by
    obtain ⟨r, hr, hrT⟩ := hlow T
    refine (hv.const_mul r⁻¹).of_le
      ((hv.aestronglyMeasurable.aemeasurable.div hρq.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hmemT T] with q hq
    rw [norm_div, norm_mul, Real.norm_of_nonneg (hρ _).le, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hrT _ hq)) (norm_nonneg _)
  refine ⟨φ, fun κ q => z κ q / ρ q.1, hφ, fun κ T _ => hdiv T _ ((hz κ).mono_measure (hle T)),
    fun κ T _ g hg => ?_⟩
  have hS : MeasurableSet (Ioo (0 : ℝ) T ×ˢ (univ : Set (E N))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hG : MemLp ((Ioo (0 : ℝ) T ×ˢ (univ : Set (E N))).indicator (fun q => g q / ρ q.1)) 2
      (Qinf Ω) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, ← e1a_QT]
    exact hdiv T g hg
  have conv (v : ℝ × E N → ℝ) : ∫ q, v q * (Ioo (0 : ℝ) T ×ˢ (univ : Set (E N))).indicator
      (fun q => g q / ρ q.1) q ∂(Qinf Ω) = ∫ q, v q * (g q / ρ q.1) ∂(QT Ω T) := by
    rw [e1a_QT, ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (E N)) <;> simp [indicator, hq]
  have h1 := hlim κ _ hG
  rw [conv] at h1
  refine (h1.congr fun n => ?_).trans (le_of_eq ?_)
  · rw [conv]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := (hρ q.1).ne'
    change ρ q.1 * f (φ n) κ q * (g q / ρ q.1) = f (φ n) κ q * g q
    field_simp
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change z κ q * (g q / ρ q.1) = z κ q / ρ q.1 * g q
    ring

private theorem e1a_ae_Ioi {P : ℝ → Prop}
    (h : ∀ m : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (m + 1))), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), P t := by
  have hU : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioo (0 : ℝ) (m + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht => ⟨⌊t⌋₊, ht, Nat.lt_floor_add_one _⟩, fun ⟨_, ht, _⟩ => ht⟩
  rw [hU, ae_restrict_iUnion_iff]
  exact h

private theorem e1a_slice {N : ℕ} {Ω : Set (E N)} {T : ℝ} {f : ℝ × E N → ℝ}
    (hf : MemLp f 2 (QT Ω T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), MemLp (fun x => f (t, x)) 2 (volume.restrict Ω) := by
  have h1 := hf.integrable_sq.prod_right_ae
  have h2 := hf.aestronglyMeasurable.prodMk_left
  filter_upwards [h1, h2] with t ht1 ht2
  exact (memLp_two_iff_integrable_sq ht2).2 ht1

private theorem e1a_fub {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω) {T : ℝ}
    {v : ℝ × E N → ℝ} (hv : MemLp v 2 (QT Ω T)) {s : Set ℝ} (hs : MeasurableSet s)
    {ψ : E N → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fun q : ℝ × E N => s.indicator 1 q.1 * ψ q.2) 2 (QT Ω T) ∧
    Integrable (fun t => ∫ x in Ω, v (t, x) * ψ x) (volume.restrict (Ioo (0 : ℝ) T)) ∧
    ∫ q, v q * (s.indicator 1 q.1 * ψ q.2) ∂(QT Ω T) =
      ∫ t in Ioo (0 : ℝ) T, s.indicator 1 t * ∫ x in Ω, v (t, x) * ψ x := by
  have : Fact (volume Ω < ⊤) := ⟨hΩb.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm : Measurable (fun q : ℝ × E N => s.indicator (1 : ℝ → ℝ) q.1 * ψ q.2) :=
    ((measurable_one.indicator hs).comp measurable_fst).mul (hψ.measurable.comp measurable_snd)
  have hind (t : ℝ) : ‖s.indicator (1 : ℝ → ℝ) t‖ ≤ 1 := by
    by_cases h : t ∈ s <;> simp [h]
  have h1 : MemLp (fun q : ℝ × E N => s.indicator 1 q.1 * ψ q.2) 2 (QT Ω T) := by
    refine MemLp.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    calc _ ≤ 1 * B := mul_le_mul (hind _) (hB _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have h2 : MemLp (fun q : ℝ × E N => ψ q.2) 2 (QT Ω T) :=
    MemLp.of_bound (hψ.measurable.comp measurable_snd).aestronglyMeasurable B
      (Eventually.of_forall fun q => hB _)
  refine ⟨h1, (hv.integrable_mul h2).integral_prod_left, ?_⟩
  have h3 : Integrable (fun q : ℝ × E N => v q * (s.indicator 1 q.1 * ψ q.2)) (QT Ω T) :=
    hv.integrable_mul h1
  rw [integral_prod _ h3]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ∫ x in Ω, v (t, x) * (s.indicator 1 t * ψ x) =
    s.indicator 1 t * ∫ x in Ω, v (t, x) * ψ x
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change v (t, x) * (s.indicator 1 t * ψ x) = s.indicator 1 t * (v (t, x) * ψ x)
  ring

private theorem e1a_test_ae {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω) {T : ℝ}
    {v dv : ℝ × E N → ℝ} {vn dvn : ℕ → ℝ × E N → ℝ} (hv : MemLp v 2 (QT Ω T))
    (hdv : MemLp dv 2 (QT Ω T)) (hvn : ∀ n, MemLp (vn n) 2 (QT Ω T))
    (hdvn : ∀ n, MemLp (dvn n) 2 (QT Ω T))
    (hw : ∀ g, MemLp g 2 (QT Ω T) → Tendsto (fun n => ∫ q, vn n q * g q ∂(QT Ω T)) atTop
      (𝓝 (∫ q, v q * g q ∂(QT Ω T))))
    (hdw : ∀ g, MemLp g 2 (QT Ω T) → Tendsto (fun n => ∫ q, dvn n q * g q ∂(QT Ω T)) atTop
      (𝓝 (∫ q, dv q * g q ∂(QT Ω T))))
    {ψ φ : E N → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ)
    (h0 : ∀ n t, 0 < t → ∫ x in Ω, vn n (t, x) * ψ x = -∫ x in Ω, dvn n (t, x) * φ x) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∫ x in Ω, v (t, x) * ψ x = -∫ x in Ω, dv (t, x) * φ x := by
  have hA := (e1a_fub hΩb hv MeasurableSet.univ hψ hψc).2.1
  have hB := (e1a_fub hΩb hdv MeasurableSet.univ hφ hφc).2.1
  have hz : ∀ s : Set ℝ, MeasurableSet s → (volume.restrict (Ioo (0 : ℝ) T)) s < ⊤ →
      ∫ t in s, ((∫ x in Ω, v (t, x) * ψ x) + ∫ x in Ω, dv (t, x) * φ x)
        ∂(volume.restrict (Ioo (0 : ℝ) T)) = 0 := by
    intro s hs _
    obtain ⟨g1, -, e1⟩ := e1a_fub hΩb hv hs hψ hψc
    obtain ⟨g2, -, e2⟩ := e1a_fub hΩb hdv hs hφ hφc
    have hlim := (hw _ g1).add (hdw _ g2)
    have hzero (n) : (∫ q, vn n q * (s.indicator 1 q.1 * ψ q.2) ∂(QT Ω T)) +
        ∫ q, dvn n q * (s.indicator 1 q.1 * φ q.2) ∂(QT Ω T) = 0 := by
      obtain ⟨-, i1, e1⟩ := e1a_fub hΩb (hvn n) hs hψ hψc
      obtain ⟨-, i2, e2⟩ := e1a_fub hΩb (hdvn n) hs hφ hφc
      rw [e1, e2, eq_neg_iff_add_eq_zero.symm, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [h0 n t ht.1]
      ring
    have hz2 := tendsto_nhds_unique (hlim.congr hzero) tendsto_const_nhds
    rw [e1, e2] at hz2
    rw [← integral_indicator hs]
    have hind (F : ℝ → ℝ) (hF : Integrable F (volume.restrict (Ioo (0 : ℝ) T))) :
        Integrable (fun t => s.indicator (1 : ℝ → ℝ) t * F t)
          (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine (hF.indicator hs).congr (Eventually.of_forall fun t => ?_)
      by_cases h : t ∈ s <;> simp [h]
    refine Eq.trans ?_ hz2
    rw [← integral_add (hind _ hA) (hind _ hB)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ s <;> simp [h]
  filter_upwards [(hA.add hB).ae_eq_zero_of_forall_setIntegral_eq_zero hz] with t ht
  have : (∫ x in Ω, v (t, x) * ψ x) + ∫ x in Ω, dv (t, x) * φ x = 0 := ht
  linarith

private theorem e1a_weakderiv_ae {N : ℕ} {Ω : Set (E N)} (hΩb : Bornology.IsBounded Ω) (i : Fin N)
    {v dv : ℝ × E N → ℝ} {vn dvn : ℕ → ℝ × E N → ℝ} (hv : ∀ T > 0, MemLp v 2 (QT Ω T))
    (hdv : ∀ T > 0, MemLp dv 2 (QT Ω T)) (hvn : ∀ n, ∀ T > 0, MemLp (vn n) 2 (QT Ω T))
    (hdvn : ∀ n, ∀ T > 0, MemLp (dvn n) 2 (QT Ω T))
    (hw : ∀ T > 0, ∀ g, MemLp g 2 (QT Ω T) →
      Tendsto (fun n => ∫ q, vn n q * g q ∂(QT Ω T)) atTop (𝓝 (∫ q, v q * g q ∂(QT Ω T))))
    (hdw : ∀ T > 0, ∀ g, MemLp g 2 (QT Ω T) →
      Tendsto (fun n => ∫ q, dvn n q * g q ∂(QT Ω T)) atTop (𝓝 (∫ q, dv q * g q ∂(QT Ω T))))
    (h0 : ∀ n t, 0 < t → IsWeakPartialDerivOn Ω i (fun x => vn n (t, x)) (fun x => dvn n (t, x))) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (fun x => v (t, x)) 2 (volume.restrict Ω) ∧
      MemLp (fun x => dv (t, x)) 2 (volume.restrict Ω) ∧
      IsWeakPartialDerivOn Ω i (fun x => v (t, x)) (fun x => dv (t, x)) := by
  classical
  have : Fact (volume Ω < ⊤) := ⟨hΩb.measure_lt_top⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsep : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) :=
    Lp.SecondCountableTopology
  have hpc {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ) : Continuous (partialDeriv i φ) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hps {φ : E N → ℝ} (h : IsTestFunctionOn Ω φ) : HasCompactSupport (partialDeriv i φ) :=
    (h.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E N →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (by simp)
  have hLp {ψ : E N → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ) :
      MemLp ψ 2 (volume.restrict Ω) := (h1.memLp_of_hasCompactSupport h2).restrict Ω
  let Φ : {φ : E N → ℝ // IsTestFunctionOn Ω φ} →
      Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω) := fun φ =>
    ((hLp (hpc φ.2) (hps φ.2)).toLp, (hLp φ.2.1.continuous φ.2.2.1).toLp)
  obtain ⟨D, hDs, hDc, hDd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range Φ)).exists_countable_dense_subset
  have hsl : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      MemLp (fun x => v (t, x)) 2 (volume.restrict Ω) ∧
      MemLp (fun x => dv (t, x)) 2 (volume.restrict Ω) :=
    e1a_ae_Ioi fun m => (e1a_slice (hv _ (by positivity))).and (e1a_slice (hdv _ (by positivity)))
  have hall : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ D, ∀ φ, Φ φ = y →
      ∫ x in Ω, v (t, x) * partialDeriv i φ x = -∫ x in Ω, dv (t, x) * φ.1 x := by
    rw [ae_ball_iff hDc]
    intro y hy
    obtain ⟨φ0, hφ0⟩ := hDs hy
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∫ x in Ω, v (t, x) * partialDeriv i φ0 x = -∫ x in Ω, dv (t, x) * φ0.1 x :=
      e1a_ae_Ioi fun m => e1a_test_ae hΩb (hv _ (by positivity)) (hdv _ (by positivity))
        (fun n => hvn n _ (by positivity)) (fun n => hdvn n _ (by positivity))
        (hw _ (by positivity)) (hdw _ (by positivity)) (hpc φ0.2) (hps φ0.2) φ0.2.1.continuous
        φ0.2.2.1 (fun n t ht => h0 n t ht φ0 φ0.2)
    filter_upwards [h1] with t ht φ hφ
    have he := hφ.trans hφ0.symm
    have e1 := (MemLp.toLp_eq_toLp_iff (hLp (hpc φ.2) (hps φ.2))
      (hLp (hpc φ0.2) (hps φ0.2))).1 (congrArg Prod.fst he)
    have e2 := (MemLp.toLp_eq_toLp_iff (hLp φ.2.1.continuous φ.2.2.1)
      (hLp φ0.2.1.continuous φ0.2.2.1)).1 (congrArg Prod.snd he)
    calc _ = ∫ x in Ω, v (t, x) * partialDeriv i φ0 x := by
          refine integral_congr_ae ?_
          filter_upwards [e1] with x hx
          rw [hx]
      _ = _ := ht
      _ = _ := by
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [e2] with x hx
          rw [hx]
  filter_upwards [hsl, hall] with t ht hD
  refine ⟨ht.1, ht.2, fun φ hφ => ?_⟩
  have hin (a : Lp ℝ 2 (volume.restrict Ω)) {f g : E N → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
      (hg : MemLp g 2 (volume.restrict Ω)) (ha : a = hf.toLp) :
      inner ℝ a hg.toLp = ∫ x in Ω, f x * g x := by
    subst ha
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  have hcl : IsClosed {y : Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω) |
      inner ℝ ht.1.toLp y.1 + inner ℝ ht.2.toLp y.2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : D ⊆ {y : Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω) |
      inner ℝ ht.1.toLp y.1 + inner ℝ ht.2.toLp y.2 = 0} := by
    intro y hy
    obtain ⟨φ0, hφ0⟩ := hDs hy
    have h1 := hD y hy φ0 hφ0
    rw [← hφ0]
    change inner ℝ ht.1.toLp (hLp (hpc φ0.2) (hps φ0.2)).toLp +
      inner ℝ ht.2.toLp (hLp φ0.2.1.continuous φ0.2.2.1).toLp = 0
    rw [hin _ ht.1 _ rfl, hin _ ht.2 _ rfl, h1]
    ring
  have h1 := (closure_minimal hsub hcl) (hDd (mem_range_self ⟨φ, hφ⟩))
  change inner ℝ ht.1.toLp (hLp (hpc hφ) (hps hφ)).toLp +
    inner ℝ ht.2.toLp (hLp hφ.1.continuous hφ.2.1).toLp = 0 at h1
  rw [hin _ ht.1 _ rfl, hin _ ht.2 _ rfl] at h1
  linarith

private theorem ApproxSeq.subseq {N : ℕ} {p : Params} {Ω : Set (E N)} {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    {lam : ℝ} {u : ℕ → Fin 3 → ℝ → E N → ℝ} {Du : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam u Du) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ApproxSeq p Ω fc fm fh J u0 e De lam (fun n => u (φ n)) (fun n => Du (φ n)) where
  state n := h.state (φ n)
  meas n := h.meas (φ n)
  dmeas n := h.dmeas (φ n)
  h1 n := h.h1 (φ n)
  bound T hT := by
    obtain ⟨C, hC⟩ := h.bound T hT
    exact ⟨C, fun n => hC (φ n)⟩
  eqn T hT i k := by
    obtain ⟨r, hr, hn⟩ := h.eqn T hT i k
    exact ⟨fun n => r (φ n), hr.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually hn⟩

private theorem exists_weakConv {N : ℕ} {p : Params} {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    {J : ℝ → Fin N → E N → ℝ} {u0 : Fin 3 → E N → ℝ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun) :
    ∃ (φ : ℕ → ℕ) (u : Fin 3 → ℝ → E N → ℝ) (Du : Fin 3 → ℝ → Fin N → E N → ℝ), StrictMono φ ∧
      WeakConv Ω (fun n => un (φ n)) (fun n => Dun (φ n)) u Du := by
  let f : ℕ → Fin 3 × Option (Fin N) → ℝ × E N → ℝ := fun n κ q =>
    κ.2.elim (un n κ.1 q.1 q.2) (fun i => Dun n κ.1 q.1 i q.2)
  obtain ⟨φ, z, hφ, hz, hlim⟩ := e1a_weak_all (Ω := Ω) hΩo.measurableSet f (by
    rintro n ⟨k, _ | i⟩
    · exact h.meas n k
    · exact h.dmeas n k i) (by
    intro T hT
    obtain ⟨C, hC⟩ := h.bound T hT
    refine ⟨C, ?_⟩
    rintro n ⟨k, _ | i⟩
    · exact (hC n k).1
    · exact (hC n k).2 i)
  refine ⟨φ, fun k t x => z (k, none) (t, x), fun k t i x => z (k, some i) (t, x), hφ,
    ⟨fun T hT k => ⟨hz (k, none) T hT, fun i => hz (k, some i) T hT⟩, ?_,
      fun T hT k g hg => ⟨hlim (k, none) T hT g hg, fun i => hlim (k, some i) T hT g hg⟩⟩⟩
  rw [ae_all_iff]
  intro k
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      MemLp (fun x => z (k, none) (t, x)) 2 (volume.restrict Ω) :=
    e1a_ae_Ioi fun m => e1a_slice (hz _ _ (by positivity))
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin N,
      MemLp (fun x => z (k, none) (t, x)) 2 (volume.restrict Ω) ∧
      MemLp (fun x => z (k, some i) (t, x)) 2 (volume.restrict Ω) ∧
      IsWeakPartialDerivOn Ω i (fun x => z (k, none) (t, x)) (fun x => z (k, some i) (t, x)) := by
    rw [ae_all_iff]
    intro i
    refine e1a_weakderiv_ae hΩb i (hz _) (hz _)
      (vn := fun n => f (φ n) (k, none)) (dvn := fun n => f (φ n) (k, some i)) ?_ ?_
      (hlim _) (hlim _) (fun n t ht => ((h.h1 (φ n) k t ht).2 i).2)
    · intro n T hT
      obtain ⟨C, hC⟩ := h.bound T hT
      exact (hC (φ n) k).1.1
    · intro n T hT
      obtain ⟨C, hC⟩ := h.bound T hT
      exact ((hC (φ n) k).2 i).1
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1, fun i => (ht2 i).2⟩

end

/-! ### Compactness in time of the moments -/

section

private theorem e1b_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hin {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      inner ℝ ha.toLp hb.toLp = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  have hn {a : α → ℝ} (ha : MemLp a 2 μ) : ‖ha.toLp‖ = Real.sqrt (∫ x, a x ^ 2 ∂μ) := by
    rw [norm_eq_sqrt_real_inner, hin ha ha]
    simp only [sq]
  have := abs_real_inner_le_norm hf.toLp hg.toLp
  rwa [hin, hn, hn] at this

private theorem e1b_cs_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h1 := e1b_cs hf hg
  have h2 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul h2] at h1
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs, Real.sq_sqrt (mul_nonneg h2 h3)] at h4

private theorem e1b_pair {N : ℕ} {Ω : Set (E N)} {T : ℝ} {F : ℝ × E N → ℝ} (hF : MemLp F 2 (QT Ω T))
    {g : E N → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun t => ∫ x in Ω, F (t, x) * g x) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    ∫ t in Ioo (0 : ℝ) T, (∫ x in Ω, F (t, x) * g x) ^ 2 ≤
      (∫ q, F q ^ 2 ∂(QT Ω T)) * ∫ x in Ω, g x ^ 2 := by
  have hm : AEStronglyMeasurable (fun q : ℝ × E N => F q * g q.2) (QT Ω T) :=
    hF.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_snd)
  have hmG : AEStronglyMeasurable (fun t => ∫ x in Ω, F (t, x) * g x)
      (volume.restrict (Ioo (0 : ℝ) T)) := hm.integral_prod_right'
  have hs : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      MemLp (fun x => F (t, x)) 2 (volume.restrict Ω) := by
    filter_upwards [hF.integrable_sq.prod_right_ae, hF.aestronglyMeasurable.prodMk_left]
      with t ht1 ht2
    exact (memLp_two_iff_integrable_sq ht2).2 ht1
  have hle : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), (∫ x in Ω, F (t, x) * g x) ^ 2 ≤
      (∫ x in Ω, F (t, x) ^ 2) * ∫ x in Ω, g x ^ 2 := by
    filter_upwards [hs] with t ht
    exact e1b_cs_sq ht hg
  have hi : Integrable (fun t => (∫ x in Ω, F (t, x) ^ 2) * ∫ x in Ω, g x ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := hF.integrable_sq.integral_prod_left.mul_const _
  have hsq : Integrable (fun t => (∫ x in Ω, F (t, x) * g x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hi.mono' (hmG.pow 2) ?_
    filter_upwards [hle] with t ht
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hmG).2 hsq, ?_⟩
  rw [integral_prod _ hF.integrable_sq, ← integral_mul_const]
  exact integral_mono_ae hsq hi hle

private theorem e1b_tensor {N : ℕ} {Ω : Set (E N)} {T : ℝ} {a : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : E N → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun q : ℝ × E N => a q.1 * g q.2) 2 (QT Ω T) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × E N => a q.1 * g q.2) (QT Ω T) :=
    (ha.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  rw [memLp_two_iff_integrable_sq hm]
  refine (ha.integrable_sq.mul_prod hg.integrable_sq).congr (Eventually.of_forall fun q => ?_)
  change a q.1 ^ 2 * g q.2 ^ 2 = (a q.1 * g q.2) ^ 2
  ring

private theorem e1b_fub {N : ℕ} {Ω : Set (E N)} {T : ℝ} {F : ℝ × E N → ℝ} (hF : MemLp F 2 (QT Ω T))
    {a : ℝ → ℝ} (ha : MemLp a 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : E N → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ∫ q, F q * (a q.1 * g q.2) ∂(QT Ω T) =
      ∫ t in Ioo (0 : ℝ) T, a t * ∫ x in Ω, F (t, x) * g x := by
  have h1 : Integrable (fun q : ℝ × E N => F q * (a q.1 * g q.2)) (QT Ω T) :=
    hF.integrable_mul (e1b_tensor ha hg)
  rw [integral_prod _ h1]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ∫ x in Ω, F (t, x) * (a t * g x) = a t * ∫ x in Ω, F (t, x) * g x
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change F (t, x) * (a t * g x) = a t * (F (t, x) * g x)
  ring

private theorem e1b_gp {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    (he : ∀ k, IsH1 Ω (e k) (De k))
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun) (k : Fin 3) (i : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∀ n, MemLp (fun t => gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i)) 2
        (volume.restrict (Ioo (0 : ℝ) T)) ∧
      ∫ t in Ioo (0 : ℝ) T, gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i) ^ 2 ≤ C := by
  have : Fact (volume Ω < ⊤) := ⟨hΩb.measure_lt_top⟩
  obtain ⟨Cb, hCb⟩ := h.bound T hT
  obtain ⟨Cf, hCf0, hCf⟩ := flux_bound p hK
  obtain ⟨Cr, hCr0, hCr⟩ := reac_bound hf
  have hs (n) (q : ℝ × E N) : (un n 0 q.1 q.2, un n 1 q.1 q.2, un n 2 q.1 q.2) ∈ closedState :=
    h.state n q.1 q.2
  have hFl (n) (l : Fin N) : MemLp (fun q : ℝ × E N => FluxAt p J (un n) (Dun n) k q.1 l q.2) 2
      (QT Ω T) := flux_memLp p hK k (Eventually.of_forall (hs n))
      (hCb n 0).1.1.aestronglyMeasurable (hCb n 1).1.1.aestronglyMeasurable
      (hCb n 2).1.1.aestronglyMeasurable ((hCb n 0).2 l).1 ((hCb n 1).2 l).1 ((hCb n 2).2 l).1
      (hJ.1 T hT l)
  have hRe (n) : MemLp (fun q : ℝ × E N => ReacAt fc fm fh (un n) k q.1 q.2) 2 (QT Ω T) :=
    reac_memLp hf k (Eventually.of_forall (hs n)) (hCb n 0).1.1.aestronglyMeasurable
      (hCb n 1).1.1.aestronglyMeasurable (hCb n 2).1.1
  let A : Fin N → ℝ := fun l => 4 * Cf ^ 2 * (Cb + Cb + Cb + ∫ q, (J q.1 l q.2) ^ 2 ∂(QT Ω T))
  have hA (n) (l : Fin N) : ∫ q, (FluxAt p J (un n) (Dun n) k q.1 l q.2) ^ 2 ∂(QT Ω T) ≤ A l := by
    have i0 := ((hCb n 0).2 l).1.integrable_sq
    have i1 := ((hCb n 1).2 l).1.integrable_sq
    have i2 := ((hCb n 2).2 l).1.integrable_sq
    have i3 := (hJ.1 T hT l).integrable_sq
    calc _ ≤ ∫ q, 4 * Cf ^ 2 * ((((Dun n 0 q.1 l q.2) ^ 2 + (Dun n 1 q.1 l q.2) ^ 2) +
            (Dun n 2 q.1 l q.2) ^ 2) + (J q.1 l q.2) ^ 2) ∂(QT Ω T) := by
          refine integral_mono (hFl n l).integrable_sq
            ((((i0.add i1).add i2).add i3).const_mul _) fun q => ?_
          change FluxAt p J (un n) (Dun n) k q.1 l q.2 ^ 2 ≤ _
          have h1 := hCf k _ _ _ (Dun n 0 q.1 l q.2) (Dun n 1 q.1 l q.2) (Dun n 2 q.1 l q.2)
            (J q.1 l q.2) (hs n q)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          refine h2.trans ?_
          rw [mul_pow, mul_comm 4, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs (Dun n 0 q.1 l q.2), ← sq_abs (Dun n 1 q.1 l q.2),
            ← sq_abs (Dun n 2 q.1 l q.2), ← sq_abs (J q.1 l q.2)]
          generalize |Dun n 0 q.1 l q.2| = a
          generalize |Dun n 1 q.1 l q.2| = b
          generalize |Dun n 2 q.1 l q.2| = c
          generalize |J q.1 l q.2| = d
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
            sq_nonneg (b - d), sq_nonneg (c - d)]
      _ = 4 * Cf ^ 2 * (((∫ q, (Dun n 0 q.1 l q.2) ^ 2 ∂(QT Ω T)) +
            ∫ q, (Dun n 1 q.1 l q.2) ^ 2 ∂(QT Ω T)) + (∫ q, (Dun n 2 q.1 l q.2) ^ 2 ∂(QT Ω T)) +
            ∫ q, (J q.1 l q.2) ^ 2 ∂(QT Ω T)) := by
          have i01 : Integrable (fun q : ℝ × E N => (Dun n 0 q.1 l q.2) ^ 2 +
            (Dun n 1 q.1 l q.2) ^ 2) (QT Ω T) := i0.add i1
          have i012 : Integrable (fun q : ℝ × E N => (Dun n 0 q.1 l q.2) ^ 2 +
            (Dun n 1 q.1 l q.2) ^ 2 + (Dun n 2 q.1 l q.2) ^ 2) (QT Ω T) := i01.add i2
          rw [integral_const_mul, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1]
      _ ≤ A l := by
          have h0 := ((hCb n 0).2 l).2
          have h1 := ((hCb n 1).2 l).2
          have h2 := ((hCb n 2).2 l).2
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  let B : ℝ := 2 * Cr ^ 2 * ((QT Ω T).real univ + Cb)
  have hB (n) : ∫ q, (ReacAt fc fm fh (un n) k q.1 q.2) ^ 2 ∂(QT Ω T) ≤ B := by
    have i0 := (hCb n 2).1.1.integrable_sq
    calc _ ≤ ∫ q, 2 * Cr ^ 2 * (1 + (un n 2 q.1 q.2) ^ 2) ∂(QT Ω T) := by
          refine integral_mono (hRe n).integrable_sq
            (((integrable_const 1).add i0).const_mul _) fun q => ?_
          change ReacAt fc fm fh (un n) k q.1 q.2 ^ 2 ≤ _
          have h1 := hCr k _ _ _ (hs n q)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          refine h2.trans ?_
          rw [mul_pow, mul_comm 2, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [sq_nonneg (1 - un n 2 q.1 q.2)]
      _ = 2 * Cr ^ 2 * ((QT Ω T).real univ + ∫ q, (un n 2 q.1 q.2) ^ 2 ∂(QT Ω T)) := by
          rw [integral_const_mul, integral_add (integrable_const 1) i0]
          simp
      _ ≤ B := by
          have := (hCb n 2).1.2
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  refine ⟨2 * (N * ∑ l, A l * ∫ x in Ω, De i l x ^ 2) + 2 * (B * ∫ x in Ω, e i x ^ 2),
    fun n => ?_⟩
  have hP (l : Fin N) := e1b_pair (hFl n l) ((he i).2 l).1
  have hR := e1b_pair (hRe n) (he i).1
  let P : Fin N → ℝ → ℝ := fun l t => ∫ x in Ω, FluxAt p J (un n) (Dun n) k t l x * De i l x
  let R : ℝ → ℝ := fun t => ∫ x in Ω, ReacAt fc fm fh (un n) k t x * e i x
  have hPm (l) : MemLp (P l) 2 (volume.restrict (Ioo (0 : ℝ) T)) := (hP l).1
  have hRm : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) := hR.1
  have hsl : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ l,
      MemLp (fun x => FluxAt p J (un n) (Dun n) k t l x) 2 (volume.restrict Ω) := by
    rw [ae_all_iff]
    intro l
    filter_upwards [(hFl n l).integrable_sq.prod_right_ae,
      (hFl n l).aestronglyMeasurable.prodMk_left] with t ht1 ht2
    exact (memLp_two_iff_integrable_sq ht2).2 ht1
  have heq : (fun t => -(∑ l, P l t) + R t) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i) := by
    filter_upwards [hsl] with t ht
    unfold gpair
    have hi (l) : Integrable (fun x => FluxAt p J (un n) (Dun n) k t l x * De i l x)
      (volume.restrict Ω) := (ht l).integrable_mul ((he i).2 l).1
    rw [integral_finsetSum _ fun l _ => hi l]
  have hsum : MemLp (fun t => ∑ l, P l t) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    memLp_finsetSum _ fun l _ => hPm l
  have htot : MemLp (fun t => -(∑ l, P l t) + R t) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    hsum.neg.add hRm
  refine ⟨htot.ae_eq heq, ?_⟩
  have hPi (l) : Integrable (fun t => P l t ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hPm l).integrable_sq
  calc ∫ t in Ioo (0 : ℝ) T, gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i) ^ 2
      = ∫ t in Ioo (0 : ℝ) T, (-(∑ l, P l t) + R t) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [heq] with t ht
        rw [ht]
    _ ≤ ∫ t in Ioo (0 : ℝ) T, (2 * (N * ∑ l, P l t ^ 2) + 2 * R t ^ 2) := by
        refine integral_mono htot.integrable_sq
          ((((integrable_finsetSum _ fun l _ => hPi l).const_mul _).const_mul _).add
            (hRm.integrable_sq.const_mul _)) fun t => ?_
        have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
          (f := fun l => P l t)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        change (-(∑ l, P l t) + R t) ^ 2 ≤ 2 * (N * ∑ l, P l t ^ 2) + 2 * R t ^ 2
        nlinarith [sq_nonneg ((∑ l, P l t) + R t)]
    _ = 2 * (N * ∑ l, ∫ t in Ioo (0 : ℝ) T, P l t ^ 2) + 2 * ∫ t in Ioo (0 : ℝ) T, R t ^ 2 := by
        rw [integral_add (((integrable_finsetSum _ fun l _ => hPi l).const_mul _).const_mul _)
          (hRm.integrable_sq.const_mul _), integral_const_mul, integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun l _ => hPi l]
    _ ≤ _ := by
        have h1 : ∑ l, ∫ t in Ioo (0 : ℝ) T, P l t ^ 2 ≤
            ∑ l, A l * ∫ x in Ω, De i l x ^ 2 := by
          refine Finset.sum_le_sum fun l _ => (hP l).2.trans ?_
          exact mul_le_mul_of_nonneg_right (hA n l) (integral_nonneg fun _ => sq_nonneg _)
        have h2 : ∫ t in Ioo (0 : ℝ) T, R t ^ 2 ≤ B * ∫ x in Ω, e i x ^ 2 :=
          hR.2.trans (mul_le_mul_of_nonneg_right (hB n) (integral_nonneg fun _ => sq_nonneg _))
        have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have h4 := mul_le_mul_of_nonneg_left h1 h3
        linarith

private theorem e1b_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {β a : α → ℝ} {M : ℝ}
    (hβ : AEStronglyMeasurable β μ) (hM : ∀ᵐ x ∂μ, |β x| ≤ M) (ha : MemLp a 2 μ) :
    MemLp (fun x => β x * a x) 2 μ ∧ ∫ x, (β x * a x) ^ 2 ∂μ ≤ M ^ 2 * ∫ x, a x ^ 2 ∂μ := by
  have h1 : MemLp (fun x => β x * a x) 2 μ := by
    refine ha.of_le_mul (c := M) (hβ.mul ha.aestronglyMeasurable) ?_
    filter_upwards [hM] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨h1, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae h1.integrable_sq (ha.integrable_sq.const_mul _) ?_
  filter_upwards [hM] with x hx
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

private theorem e1b_ind {T1 t : ℝ} (ht : t ≤ T1) (f : ℝ → ℝ) :
    ∫ s in Ioo (0 : ℝ) t, f s =
      ∫ s in Ioo (0 : ℝ) T1, (Ioo (0 : ℝ) t).indicator 1 s * f s := by
  have h1 : (fun s => (Ioo (0 : ℝ) t).indicator (1 : ℝ → ℝ) s * f s) =
      (Ioo (0 : ℝ) t).indicator f := by
    ext s
    by_cases h : s ∈ Ioo (0 : ℝ) t <;> simp [h]
  rw [h1, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht)]

private theorem e1b_prim {T1 : ℝ} {b : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T1) :
    prim 0 b t = ∫ s in Ioo (0 : ℝ) T1, (Ioo (0 : ℝ) t).indicator 1 s * b s := by
  unfold prim
  rw [zero_add, intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo, e1b_ind ht]

private theorem e1b_prim_meas {T1 : ℝ} (hT1 : 0 < T1) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo (0 : ℝ) T1)) :
    AEStronglyMeasurable (prim 0 b) (volume.restrict (Ioo (0 : ℝ) T1)) := by
  have h1 : IntegrableOn b (uIcc (0 : ℝ) T1) := by
    rw [uIcc_of_le hT1.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hb
  have h2 := intervalIntegral.continuousOn_primitive_interval h1
  rw [uIcc_of_le hT1.le] at h2
  have h3 : ContinuousOn (prim 0 b) (Ioo (0 : ℝ) T1) := by
    unfold prim
    exact continuousOn_const.add (h2.mono Ioo_subset_Icc_self)
  exact h3.aestronglyMeasurable measurableSet_Ioo

private theorem e1b_ae_slice {N : ℕ} {Ω : Set (E N)} {T : ℝ} {F : ℝ × E N → ℝ}
    (hF : MemLp F 2 (QT Ω T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), MemLp (fun x => F (t, x)) 2 (volume.restrict Ω) := by
  filter_upwards [hF.integrable_sq.prod_right_ae, hF.aestronglyMeasurable.prodMk_left]
    with t ht1 ht2
  exact (memLp_two_iff_integrable_sq ht2).2 ht1

private theorem time_compact {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du)
    (k : Fin 3) (i : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T, (∫ x in Ω, (un n k t x - u k t x) * e i x) ^ 2) atTop
      (𝓝 0) := by
  classical
  have _ := hΩo
  have : Fact (volume Ω < ⊤) := ⟨hΩb.measure_lt_top⟩
  have hT1 : 0 < T + 1 := by linarith
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (T + 1)) with hν
  obtain ⟨Cb, hCb⟩ := h.bound (T + 1) hT1
  obtain ⟨Cg, hCg⟩ := e1b_gp hK hΩb hf hJ he h k i hT1
  obtain ⟨r, hr, hreq⟩ := h.eqn (T + 1) hT1 i k
  let gp : ℕ → ℝ → ℝ := fun n t => gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i)
  -- the pairings
  have hun (n) : MemLp (fun q : ℝ × E N => un n k q.1 q.2) 2 (QT Ω (T + 1)) := (hCb n k).1.1
  have hu : MemLp (fun q : ℝ × E N => u k q.1 q.2) 2 (QT Ω (T + 1)) := (hw.mem _ hT1 k).1
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have hu0' : MemLp (fun q : ℝ × E N => u0 k q.2) 2 (QT Ω (T + 1)) := by
    simpa using e1b_tensor hone (hu0 k)
  have hF (n) : MemLp (fun q : ℝ × E N => un n k q.1 q.2 - u k q.1 q.2) 2 (QT Ω (T + 1)) :=
    (hun n).sub hu
  have hF0 : MemLp (fun q : ℝ × E N => u k q.1 q.2 - u0 k q.2) 2 (QT Ω (T + 1)) := hu.sub hu0'
  let d : ℕ → ℝ → ℝ := fun n t => ∫ x in Ω, (un n k t x - u k t x) * e i x
  let c : ℝ → ℝ := fun t => ∫ x in Ω, (u k t x - u0 k x) * e i x
  let a : ℕ → ℝ → ℝ := fun n t => ∫ x in Ω, (un n k t x - u0 k x) * e i x
  have hd (n) : MemLp (d n) 2 ν := (e1b_pair (hF n) (he i).1).1
  have hc : MemLp c 2 ν := (e1b_pair hF0 (he i).1).1
  have had (n) : a n =ᵐ[ν] fun t => d n t + c t := by
    filter_upwards [e1b_ae_slice (hF n), e1b_ae_slice hF0] with t h1 h2
    have i1 : Integrable (fun x => (un n k t x - u k t x) * e i x) (volume.restrict Ω) :=
      h1.integrable_mul (he i).1
    have i2 : Integrable (fun x => (u k t x - u0 k x) * e i x) (volume.restrict Ω) :=
      h2.integrable_mul (he i).1
    change ∫ x in Ω, (un n k t x - u0 k x) * e i x =
      (∫ x in Ω, (un n k t x - u k t x) * e i x) + ∫ x in Ω, (u k t x - u0 k x) * e i x
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (un n k t x - u0 k x) * e i x =
      (un n k t x - u k t x) * e i x + (u k t x - u0 k x) * e i x
    ring
  have ha (n) : MemLp (a n) 2 ν := ((hd n).add hc).ae_eq (had n).symm
  -- bounds
  let D : ℝ := (2 * Cb + 2 * ∫ q, (u k q.1 q.2) ^ 2 ∂(QT Ω (T + 1))) * ∫ x in Ω, e i x ^ 2
  have hdD (n) : ∫ t, d n t ^ 2 ∂ν ≤ D := by
    refine (e1b_pair (hF n) (he i).1).2.trans
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
    calc _ ≤ ∫ q, (2 * (un n k q.1 q.2) ^ 2 + 2 * (u k q.1 q.2) ^ 2) ∂(QT Ω (T + 1)) := by
          refine integral_mono (hF n).integrable_sq
            (((hun n).integrable_sq.const_mul _).add (hu.integrable_sq.const_mul _)) fun q => ?_
          change (un n k q.1 q.2 - u k q.1 q.2) ^ 2 ≤
            2 * (un n k q.1 q.2) ^ 2 + 2 * (u k q.1 q.2) ^ 2
          nlinarith [sq_nonneg (un n k q.1 q.2 + u k q.1 q.2)]
      _ = 2 * (∫ q, (un n k q.1 q.2) ^ 2 ∂(QT Ω (T + 1))) +
            2 * ∫ q, (u k q.1 q.2) ^ 2 ∂(QT Ω (T + 1)) := by
          rw [integral_add ((hun n).integrable_sq.const_mul _) (hu.integrable_sq.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith [(hCb n k).1.2]
  have hD0 : 0 ≤ D := (integral_nonneg fun _ => sq_nonneg _).trans (hdD 0)
  let Ka : ℝ := 2 * D + 2 * ∫ t, c t ^ 2 ∂ν
  have haK (n) : ∫ t, a n t ^ 2 ∂ν ≤ Ka := by
    calc ∫ t, a n t ^ 2 ∂ν = ∫ t, (d n t + c t) ^ 2 ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [had n] with t ht
          rw [ht]
      _ ≤ ∫ t, (2 * d n t ^ 2 + 2 * c t ^ 2) ∂ν := by
          refine integral_mono ((hd n).add hc).integrable_sq
            (((hd n).integrable_sq.const_mul _).add (hc.integrable_sq.const_mul _)) fun t => ?_
          change (d n t + c t) ^ 2 ≤ 2 * d n t ^ 2 + 2 * c t ^ 2
          nlinarith [sq_nonneg (d n t - c t)]
      _ = 2 * (∫ t, d n t ^ 2 ∂ν) + 2 * ∫ t, c t ^ 2 ∂ν := by
          rw [integral_add ((hd n).integrable_sq.const_mul _) (hc.integrable_sq.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith [hdD n]
  -- weak convergence of the pairings
  have hweak {α : ℝ → ℝ} (hα : MemLp α 2 ν) :
      Tendsto (fun n => ∫ t, α t * d n t ∂ν) atTop (𝓝 0) := by
    have h1 := (hw.weak _ hT1 k _ (e1b_tensor hα (he i).1)).1
    have h2 := h1.sub_const (∫ q, u k q.1 q.2 * (α q.1 * e i q.2) ∂(QT Ω (T + 1)))
    rw [sub_self] at h2
    refine h2.congr fun n => ?_
    have h3 := e1b_fub (hF n) hα (he i).1
    have i1 : Integrable (fun q : ℝ × E N => un n k q.1 q.2 * (α q.1 * e i q.2))
      (QT Ω (T + 1)) := (hun n).integrable_mul (e1b_tensor hα (he i).1)
    have i2 : Integrable (fun q : ℝ × E N => u k q.1 q.2 * (α q.1 * e i q.2))
      (QT Ω (T + 1)) := hu.integrable_mul (e1b_tensor hα (he i).1)
    rw [← integral_sub i1 i2]
    refine Eq.trans ?_ h3
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change un n k q.1 q.2 * (α q.1 * e i q.2) - u k q.1 q.2 * (α q.1 * e i q.2) =
      (un n k q.1 q.2 - u k q.1 q.2) * (α q.1 * e i q.2)
    ring
  -- cutoffs
  let I1 : ℝ → ℝ := (Ioo (0 : ℝ) T).indicator 1
  let I2 : ℝ → ℝ := (Ici T).indicator 1
  have hindb (S : Set ℝ) (t : ℝ) : |S.indicator (1 : ℝ → ℝ) t| ≤ 1 := by
    by_cases h : t ∈ S <;> simp [h]
  have hI1m : Measurable I1 := measurable_one.indicator measurableSet_Ioo
  have hI2m : Measurable I2 := measurable_one.indicator measurableSet_Ici
  have hI2L : MemLp I2 2 ν := MemLp.of_bound hI2m.aestronglyMeasurable 1
    (Eventually.of_forall fun t => hindb _ t)
  have hI1L : MemLp I1 2 ν := MemLp.of_bound hI1m.aestronglyMeasurable 1
    (Eventually.of_forall fun t => hindb _ t)
  let χ : ℕ → ℝ := fun n => ∫ t, I1 t * d n t ∂ν
  have hχ : Tendsto χ atTop (𝓝 0) := hweak hI1L
  let b : ℕ → ℝ → ℝ := fun n t => I1 t * d n t - χ n * I2 t
  have hI1d (n) : MemLp (fun t => I1 t * d n t) 2 ν :=
    (e1b_bdd hI1m.aestronglyMeasurable (Eventually.of_forall fun t => hindb _ t) (hd n)).1
  have hb (n) : MemLp (b n) 2 ν := (hI1d n).sub (hI2L.const_mul (χ n))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, ∀ n, |χ n| ≤ X := by
    obtain ⟨X, hX⟩ := (hχ.norm.bddAbove_range)
    exact ⟨X, fun n => hX ⟨n, rfl⟩⟩
  let Kb : ℝ := 2 * D + 2 * X ^ 2 * ν.real univ
  have hbK (n) : ∫ t, b n t ^ 2 ∂ν ≤ Kb := by
    calc ∫ t, b n t ^ 2 ∂ν ≤ ∫ t, (2 * d n t ^ 2 + 2 * X ^ 2) ∂ν := by
          refine integral_mono (hb n).integrable_sq
            (((hd n).integrable_sq.const_mul _).add (integrable_const _)) fun t => ?_
          change (I1 t * d n t - χ n * I2 t) ^ 2 ≤ 2 * d n t ^ 2 + 2 * X ^ 2
          have h1 : (I1 t * d n t) ^ 2 ≤ d n t ^ 2 := by
            rw [mul_pow, ← sq_abs (I1 t)]
            have := pow_le_pow_left₀ (abs_nonneg _) (hindb (Ioo (0 : ℝ) T) t) 2
            change |I1 t| ^ 2 ≤ 1 ^ 2 at this
            nlinarith [sq_nonneg (d n t)]
          have h2 : (χ n * I2 t) ^ 2 ≤ X ^ 2 := by
            rw [← sq_abs, abs_mul]
            have h3 : |χ n| * |I2 t| ≤ X * 1 :=
              mul_le_mul (hX n) (hindb _ t) (abs_nonneg _) ((abs_nonneg _).trans (hX n))
            calc _ ≤ (X * 1) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
              _ = _ := by ring
          nlinarith [sq_nonneg (I1 t * d n t + χ n * I2 t)]
      _ = 2 * (∫ t, d n t ^ 2 ∂ν) + 2 * X ^ 2 * ν.real univ := by
          rw [integral_add ((hd n).integrable_sq.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real univ)]
      _ ≤ _ := by linarith [hdD n]
  -- the primitive
  let P : ℕ → ℝ → ℝ := fun n => prim 0 (b n)
  have hPind (n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T + 1) : P n t =
      (∫ s, (Ioo (0 : ℝ) t).indicator 1 s * I1 s * d n s ∂ν) -
        χ n * ∫ s, (Ioo (0 : ℝ) t).indicator 1 s * I2 s ∂ν := by
    have h0 : AEStronglyMeasurable ((Ioo (0 : ℝ) t).indicator (1 : ℝ → ℝ)) ν :=
      (measurable_one.indicator measurableSet_Ioo).aestronglyMeasurable
    have i1 : Integrable (fun s => (Ioo (0 : ℝ) t).indicator 1 s * (I1 s * d n s)) ν :=
      (e1b_bdd h0 (Eventually.of_forall fun t => hindb _ t) (hI1d n)).1.integrable (by norm_num)
    have i2 : Integrable (fun s => (Ioo (0 : ℝ) t).indicator 1 s * I2 s) ν :=
      (e1b_bdd h0 (Eventually.of_forall fun t => hindb _ t) hI2L).1.integrable (by norm_num)
    change prim 0 (b n) t = _
    rw [e1b_prim ht0 ht, ← integral_const_mul]
    have i3 : Integrable (fun s => (Ioo (0 : ℝ) t).indicator 1 s * I1 s * d n s) ν :=
      i1.congr (Eventually.of_forall fun s => (mul_assoc _ _ _).symm)
    rw [← integral_sub i3 (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (Ioo (0 : ℝ) t).indicator 1 s * (I1 s * d n s - χ n * I2 s) =
      (Ioo (0 : ℝ) t).indicator 1 s * I1 s * d n s - χ n * ((Ioo (0 : ℝ) t).indicator 1 s * I2 s)
    ring
  have hPend (n) : P n (T + 1) = 0 := by
    rw [hPind n hT1.le le_rfl]
    have e1 : ∫ s, (Ioo (0 : ℝ) (T + 1)).indicator 1 s * I1 s * d n s ∂ν = χ n := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [hs]
    have e2 : ∫ s, (Ioo (0 : ℝ) (T + 1)).indicator 1 s * I2 s ∂ν = 1 := by
      have : ∫ s, (Ioo (0 : ℝ) (T + 1)).indicator 1 s * I2 s ∂ν = ∫ s, I2 s ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        simp [hs]
      rw [this, integral_indicator_one measurableSet_Ici, hν, measureReal_restrict_apply
        measurableSet_Ici]
      have : Ici T ∩ Ioo 0 (T + 1) = Ico T (T + 1) := by
        ext s
        simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hT.trans_le h.1, h.2⟩⟩
      rw [this]
      simp
    rw [e1, e2]
    ring
  have hPlim {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
      Tendsto (fun n => P n t) atTop (𝓝 0) := by
    have h0 : AEStronglyMeasurable ((Ioo (0 : ℝ) t).indicator (1 : ℝ → ℝ)) ν :=
      (measurable_one.indicator measurableSet_Ioo).aestronglyMeasurable
    have h1 := (hweak (e1b_bdd h0 (Eventually.of_forall fun t => hindb _ t) hI1L).1).sub
      (hχ.mul_const (∫ s, (Ioo (0 : ℝ) t).indicator 1 s * I2 s ∂ν))
    rw [zero_mul, sub_zero] at h1
    exact h1.congr fun n => (hPind n ht0 ht).symm
  have hPm (n) : AEStronglyMeasurable (P n) ν :=
    e1b_prim_meas hT1 ((hb n).integrable (by norm_num))
  let BP : ℝ := Real.sqrt (ν.real univ) * Real.sqrt Kb
  have hPB (n) : ∀ᵐ t ∂ν, |P n t| ≤ BP := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change |prim 0 (b n) t| ≤ _
    rw [e1b_prim ht.1.le ht.2.le]
    have h0 : MemLp ((Ioo (0 : ℝ) t).indicator (1 : ℝ → ℝ)) 2 ν :=
      MemLp.of_bound (measurable_one.indicator measurableSet_Ioo).aestronglyMeasurable 1
        (Eventually.of_forall fun t => hindb _ t)
    refine (e1b_cs h0 (hb n)).trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_le_sqrt (hbK n)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
          refine integral_mono h0.integrable_sq (integrable_const _) fun s => ?_
          change (Ioo (0 : ℝ) t).indicator (1 : ℝ → ℝ) s ^ 2 ≤ 1
          rw [← sq_abs]
          have := pow_le_pow_left₀ (abs_nonneg _) (hindb (Ioo (0 : ℝ) t) s) 2
          simpa using this
      _ = _ := by simp
  have hPL (n) : MemLp (P n) 2 ν := MemLp.of_bound (hPm n) BP (hPB n)
  have hP2 : Tendsto (fun n => ∫ t, P n t ^ 2 ∂ν) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n t => P n t ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => BP ^ 2) (fun n => (hPm n).pow 2) (integrable_const _)
      (fun n => by
        filter_upwards [hPB n] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa using (hPlim ht.1.le ht.2.le).pow 2)
    simpa using h1
  -- the exponential weight
  let Ex : ℝ → ℝ := fun t => Real.exp (-lam * t)
  let M : ℝ := Real.exp (|lam| * (T + 1))
  have hExm : AEStronglyMeasurable Ex ν :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hExM : ∀ᵐ t ∂ν, |Ex t| ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
  have hExL : ∀ᵐ t ∂ν, M⁻¹ ≤ Ex t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    have : lam * t ≤ |lam| * (T + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self lam) ht.1.le).trans
        (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _))
    linarith
  have hM0 : 0 < M := Real.exp_pos _
  -- the four error terms
  have hgp (n) : MemLp (gp n) 2 ν := (hCg n).1
  let A : ℕ → ℝ → ℝ := fun n t => Ex t * (lam * a n t - gp n t)
  have hlg (n) : MemLp (fun t => lam * a n t - gp n t) 2 ν := ((ha n).const_mul lam).sub (hgp n)
  have hA (n) : MemLp (A n) 2 ν := (e1b_bdd hExm hExM (hlg n)).1
  let KA : ℝ := M ^ 2 * (2 * lam ^ 2 * Ka + 2 * Cg)
  have hAK (n) : ∫ t, A n t ^ 2 ∂ν ≤ KA := by
    refine (e1b_bdd hExm hExM (hlg n)).2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc _ ≤ ∫ t, (2 * lam ^ 2 * a n t ^ 2 + 2 * gp n t ^ 2) ∂ν := by
          refine integral_mono (hlg n).integrable_sq
            (((ha n).integrable_sq.const_mul _).add ((hgp n).integrable_sq.const_mul _))
            fun t => ?_
          change (lam * a n t - gp n t) ^ 2 ≤ 2 * lam ^ 2 * a n t ^ 2 + 2 * gp n t ^ 2
          nlinarith [sq_nonneg (lam * a n t + gp n t)]
      _ = 2 * lam ^ 2 * (∫ t, a n t ^ 2 ∂ν) + 2 * ∫ t, gp n t ^ 2 ∂ν := by
          rw [integral_add ((ha n).integrable_sq.const_mul _)
            ((hgp n).integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left (haK n) (by positivity : 0 ≤ 2 * lam ^ 2)
          have h2 : ∫ t, gp n t ^ 2 ∂ν ≤ Cg := (hCg n).2
          linarith
  have hEI2 : MemLp (fun t => Ex t * I2 t) 2 ν := (e1b_bdd hExm hExM hI2L).1
  have hEI1c : MemLp (fun t => Ex t * (I1 t * c t)) 2 ν := (e1b_bdd hExm hExM
    (e1b_bdd hI1m.aestronglyMeasurable (Eventually.of_forall fun t => hindb _ t) hc).1).1
  have hEI1d (n) : MemLp (fun t => Ex t * (I1 t * d n t)) 2 ν := (e1b_bdd hExm hExM (hI1d n)).1
  have t1 : Tendsto (fun n => Real.sqrt (∫ t, P n t ^ 2 ∂ν) * Real.sqrt KA) atTop (𝓝 0) := by
    have := (hP2.sqrt).mul_const (Real.sqrt KA)
    simpa using this
  have t2 : Tendsto (fun n => |r n| * Real.sqrt Kb) atTop (𝓝 0) := by
    have := (hr.abs).mul_const (Real.sqrt Kb)
    simpa using this
  have t3 : Tendsto (fun n => |∫ t, Ex t * (I1 t * c t) * d n t ∂ν|) atTop (𝓝 0) := by
    simpa using (hweak hEI1c).abs
  have t4 : Tendsto (fun n => |χ n| * (Real.sqrt (∫ t, (Ex t * I2 t) ^ 2 ∂ν) * Real.sqrt Ka)) atTop
      (𝓝 0) := by
    have := (hχ.abs).mul_const (Real.sqrt (∫ t, (Ex t * I2 t) ^ 2 ∂ν) * Real.sqrt Ka)
    simpa using this
  have hbound : ∀ᶠ n in atTop, ∫ t in Ioo (0 : ℝ) T, d n t ^ 2 ≤
      M * (Real.sqrt (∫ t, P n t ^ 2 ∂ν) * Real.sqrt KA + |r n| * Real.sqrt Kb +
        |∫ t, Ex t * (I1 t * c t) * d n t ∂ν| +
        |χ n| * (Real.sqrt (∫ t, (Ex t * I2 t) ^ 2 ∂ν) * Real.sqrt Ka)) := by
    filter_upwards [hreq] with n hn
    have hn1 := hn 0 (b n) (hb n) (hPend n)
    rw [abs_zero, zero_add] at hn1
    have iPA : Integrable (fun t => P n t * A n t) ν := (hPL n).integrable_mul (hA n)
    have iba : Integrable (fun t => Ex t * (I1 t * d n t) * a n t) ν :=
      (hEI1d n).integrable_mul (ha n)
    have iIa : Integrable (fun t => Ex t * I2 t * a n t) ν := hEI2.integrable_mul (ha n)
    have icd : Integrable (fun t => Ex t * (I1 t * c t) * d n t) ν :=
      hEI1c.integrable_mul (hd n)
    have idd : Integrable (fun t => Ex t * (I1 t * d n t) * d n t) ν :=
      (hEI1d n).integrable_mul (hd n)
    have key1 : ∫ t, Ex t * ((lam * P n t - b n t) * a n t - P n t * gp n t) ∂ν =
        (∫ t, P n t * A n t ∂ν) - (∫ t, Ex t * (I1 t * d n t) * a n t ∂ν) +
          χ n * ∫ t, Ex t * I2 t * a n t ∂ν := by
      have iPb : Integrable (fun t => P n t * A n t - Ex t * (I1 t * d n t) * a n t) ν :=
        iPA.sub iba
      rw [← integral_const_mul, ← integral_sub iPA iba, ← integral_add iPb (iIa.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change Ex t * ((lam * P n t - (I1 t * d n t - χ n * I2 t)) * a n t - P n t * gp n t) =
        P n t * (Ex t * (lam * a n t - gp n t)) - Ex t * (I1 t * d n t) * a n t +
          χ n * (Ex t * I2 t * a n t)
      ring
    have key2 : ∫ t, Ex t * (I1 t * d n t) * a n t ∂ν =
        (∫ t, Ex t * (I1 t * d n t) * d n t ∂ν) + ∫ t, Ex t * (I1 t * c t) * d n t ∂ν := by
      rw [← integral_add idd icd]
      refine integral_congr_ae ?_
      filter_upwards [had n] with t ht
      rw [ht]
      ring
    have hn2 : |∫ t, Ex t * ((lam * P n t - b n t) * a n t - P n t * gp n t) ∂ν| ≤
        |r n| * Real.sqrt Kb := by
      refine hn1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbK n)) (abs_nonneg _)
    have b1 : |∫ t, P n t * A n t ∂ν| ≤ Real.sqrt (∫ t, P n t ^ 2 ∂ν) * Real.sqrt KA :=
      (e1b_cs (hPL n) (hA n)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hAK n)) (Real.sqrt_nonneg _))
    have b4 : |χ n * ∫ t, Ex t * I2 t * a n t ∂ν| ≤
        |χ n| * (Real.sqrt (∫ t, (Ex t * I2 t) ^ 2 ∂ν) * Real.sqrt Ka) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((e1b_cs hEI2 (ha n)).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (haK n)) (Real.sqrt_nonneg _)
    have hZ : ∫ t, Ex t * (I1 t * d n t) * d n t ∂ν ≤
        Real.sqrt (∫ t, P n t ^ 2 ∂ν) * Real.sqrt KA + |r n| * Real.sqrt Kb +
        |∫ t, Ex t * (I1 t * c t) * d n t ∂ν| +
        |χ n| * (Real.sqrt (∫ t, (Ex t * I2 t) ^ 2 ∂ν) * Real.sqrt Ka) := by
      rw [key1, key2] at hn2
      have a1 := (abs_le.1 hn2).1
      have a2 := (abs_le.1 b1).2
      have a3 := (abs_le.1 b4).2
      have a4 := neg_abs_le (∫ t, Ex t * (I1 t * c t) * d n t ∂ν)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ hM0.le)
    rw [e1b_ind (by linarith : T ≤ T + 1) (fun t => d n t ^ 2), ← integral_const_mul]
    have i5 : Integrable (fun t => (Ioo (0 : ℝ) T).indicator 1 t * d n t ^ 2) ν := by
      refine ((hI1d n).integrable_mul (hd n)).congr (Eventually.of_forall fun t => ?_)
      change I1 t * d n t * d n t = I1 t * d n t ^ 2
      ring
    refine integral_mono_ae i5 (idd.const_mul M) ?_
    filter_upwards [hExL] with t ht
    change I1 t * d n t ^ 2 ≤ M * (Ex t * (I1 t * d n t) * d n t)
    have h1 : 1 ≤ M * Ex t := by
      have := mul_le_mul_of_nonneg_left ht hM0.le
      rwa [mul_inv_cancel₀ hM0.ne'] at this
    have h2 : 0 ≤ I1 t * d n t ^ 2 := by
      refine mul_nonneg ?_ (sq_nonneg _)
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    calc _ = 1 * (I1 t * d n t ^ 2) := (one_mul _).symm
      _ ≤ M * Ex t * (I1 t * d n t ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hlim0 := (((t1.add t2).add t3).add t4).const_mul M
  simp only [add_zero, mul_zero] at hlim0
  exact squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) hbound
    hlim0

end

/-! ### Convergence almost everywhere -/

section

/-- Cauchy–Schwarz for real `L²` functions, squared form. -/
private theorem e1c_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun x => |f x|) (g := fun x => |g x|)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hf.abs) (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  have h2 : |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x| * |g x| ∂μ := by
    simpa only [abs_mul] using abs_integral_le_integral_abs (μ := μ) (f := fun x => f x * g x)
  have h3 := h2.trans h
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at h4

private theorem e1c_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {B : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hB : ∫ x, f x ^ 2 ∂μ ≤ B) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤ 2 * B + 2 * ∫ x, g x ^ 2 ∂μ := by
  calc ∫ x, (f x - g x) ^ 2 ∂μ ≤ ∫ x, (2 * f x ^ 2 + 2 * g x ^ 2) ∂μ :=
        integral_mono (hf.sub hg).integrable_sq
          ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2)) fun x => by
            simp only
            nlinarith [sq_nonneg (f x + g x)]
    _ = 2 * ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, g x ^ 2 ∂μ := by
        rw [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-- Strong convergence on compact subsets. -/
private theorem e1c_local {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De)
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du)
    {K : Set (E N)} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) (k : Fin 3) {T : ℝ} (hT : 0 < T) :
    Integrable (fun q : ℝ × E N => (un 0 k q.1 q.2 - u k q.1 q.2) ^ 2) (QT K T) ∧
    (∀ n, Integrable (fun q : ℝ × E N => (un n k q.1 q.2 - u k q.1 q.2) ^ 2) (QT K T)) ∧
    Tendsto (fun n => ∫ q, (un n k q.1 q.2 - u k q.1 q.2) ^ 2 ∂(QT K T)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨B, hB⟩ := h.bound T hT
  have hu := hw.mem T hT k
  have hle : QT K T ≤ QT Ω T := by
    rw [QT, QT, Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono le_rfl hKΩ) le_rfl
  have hd : ∀ n, MemLp (fun q : ℝ × E N => un n k q.1 q.2 - u k q.1 q.2) 2 (QT Ω T) :=
    fun n => (hB n k).1.1.sub hu.1
  have hDd : ∀ n i, MemLp (fun q : ℝ × E N => Dun n k q.1 i q.2 - Du k q.1 i q.2) 2 (QT Ω T) :=
    fun n i => ((hB n k).2 i).1.sub (hu.2 i)
  have hdK : ∀ n, Integrable (fun q : ℝ × E N => (un n k q.1 q.2 - u k q.1 q.2) ^ 2) (QT K T) :=
    fun n => ((hd n).mono_measure hle).integrable_sq
  refine ⟨hdK 0, hdK, ?_⟩
  set R : ℝ := (2 * B + 2 * ∫ q, u k q.1 q.2 ^ 2 ∂(QT Ω T)) +
    ∑ i, (2 * B + 2 * ∫ q, Du k q.1 i q.2 ^ 2 ∂(QT Ω T)) with hR
  have hHi : ∀ n, IntegrableOn (fun t => h1sq Ω (fun x => un n k t x - u k t x)
      (fun i x => Dun n k t i x - Du k t i x)) (Ioo (0 : ℝ) T) := by
    intro n
    exact (hd n).integrable_sq.integral_prod_left.add
      (integrable_finsetSum _ fun i _ => (hDd n i).integrable_sq.integral_prod_left)
  have hH : ∀ n, ∫ t in Ioo (0 : ℝ) T, h1sq Ω (fun x => un n k t x - u k t x)
      (fun i x => Dun n k t i x - Du k t i x) ≤ R := by
    intro n
    have i1 : IntegrableOn (fun t => ∫ x in Ω, (un n k t x - u k t x) ^ 2) (Ioo (0 : ℝ) T) :=
      (hd n).integrable_sq.integral_prod_left
    have i2 : ∀ i, IntegrableOn (fun t => ∫ x in Ω, (Dun n k t i x - Du k t i x) ^ 2)
        (Ioo (0 : ℝ) T) := fun i => (hDd n i).integrable_sq.integral_prod_left
    simp only [h1sq]
    rw [integral_add i1 (integrable_finsetSum _ fun i _ => i2 i),
      integral_finsetSum _ (fun i _ => i2 i)]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · have := e1c_sub_sq (hB n k).1.1 hu.1 (hB n k).1.2
      rwa [integral_prod _ (hd n).integrable_sq] at this
    · have := e1c_sub_sq ((hB n k).2 i).1 (hu.2 i) ((hB n k).2 i).2
      rwa [integral_prod _ (hDd n i).integrable_sq] at this
  have hR0 : 0 ≤ R := le_trans (setIntegral_nonneg measurableSet_Ioo fun t _ =>
    add_nonneg (integral_nonneg fun x => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)) (hH 0)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (integral_nonneg fun q => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨M, C, hC0, hC⟩ := ehrling hΩo hΩb he hKc hKΩ (η := ε / (2 * (R + 1))) (by positivity)
  have hlim : Tendsto (fun n => C * ∑ j ∈ Finset.range M,
      ∫ t in Ioo (0 : ℝ) T, (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.range M) fun j _ =>
      time_compact hK hΩo hΩb hf hJ hu0 he.1 h hw k j hT).const_mul C
    simpa using this
  filter_upwards [(tendsto_order.1 hlim).2 (ε / 2) (by positivity)] with n hn
  have hpi : ∀ j, IntegrableOn (fun t => (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2)
      (Ioo (0 : ℝ) T) := by
    intro j
    have hej : MemLp (fun q : ℝ × E N => e j q.2) 2 (QT Ω T) := (he.1 j).1.comp_snd _
    have h1 : Integrable (fun q : ℝ × E N => (un n k q.1 q.2 - u k q.1 q.2) * e j q.2) (QT Ω T) :=
      (hd n).integrable_mul hej
    have h2 := h1.integral_prod_left.aestronglyMeasurable
    refine Integrable.mono' ((hd n).integrable_sq.integral_prod_left.mul_const
      (∫ x in Ω, e j x ^ 2)) (h2.pow 2) ?_
    have hs : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
        MemLp (fun x => un n k t x - u k t x) 2 (volume.restrict Ω) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hw.h1,
        ae_restrict_mem measurableSet_Ioo] with t ht ht0
      exact (h.h1 n k t ht0.1).1.sub (ht k).1
    filter_upwards [hs] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact e1c_cs ht (he.1 j).1
  have hmain : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∫ x in K, (un n k t x - u k t x) ^ 2 ≤
        ε / (2 * (R + 1)) * h1sq Ω (fun x => un n k t x - u k t x)
          (fun i x => Dun n k t i x - Du k t i x) +
        C * ∑ j ∈ Finset.range M, (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hw.h1,
      ae_restrict_mem measurableSet_Ioo] with t ht ht0
    exact hC _ _ (isH1_sub hΩo (h.h1 n k t ht0.1) (ht k))
  have hsi : IntegrableOn (fun t => ∑ j ∈ Finset.range M,
      (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2) (Ioo (0 : ℝ) T) :=
    integrable_finsetSum _ fun j _ => hpi j
  have h5 := integral_mono_ae (hdK n).integral_prod_left
    (((hHi n).const_mul (ε / (2 * (R + 1)))).add (hsi.const_mul C)) hmain
  rw [integral_prod _ (hdK n)]
  refine lt_of_le_of_lt h5 ?_
  have h6 : ∫ t in Ioo (0 : ℝ) T, (ε / (2 * (R + 1)) * h1sq Ω (fun x => un n k t x - u k t x)
          (fun i x => Dun n k t i x - Du k t i x) +
        C * ∑ j ∈ Finset.range M, (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2) =
      ε / (2 * (R + 1)) * (∫ t in Ioo (0 : ℝ) T, h1sq Ω (fun x => un n k t x - u k t x)
          (fun i x => Dun n k t i x - Du k t i x)) +
        C * ∑ j ∈ Finset.range M,
          ∫ t in Ioo (0 : ℝ) T, (∫ x in Ω, (un n k t x - u k t x) * e j x) ^ 2 := by
    rw [integral_add ((hHi n).const_mul _) (hsi.const_mul C), integral_const_mul,
      integral_const_mul, integral_finsetSum _ (fun j _ => hpi j)]
  refine lt_of_eq_of_lt h6 ?_
  have h7 : ε / (2 * (R + 1)) * (∫ t in Ioo (0 : ℝ) T, h1sq Ω (fun x => un n k t x - u k t x)
          (fun i x => Dun n k t i x - Du k t i x)) ≤ ε / 2 := by
    calc _ ≤ ε / (2 * (R + 1)) * R := mul_le_mul_of_nonneg_left (hH n) (by positivity)
      _ ≤ ε / (2 * (R + 1)) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  linarith

private theorem exists_ae_subseq {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De)
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ q ∂(Qinf Ω), ∀ k,
      Tendsto (fun n => un (φ n) k q.1 q.2) atTop (𝓝 (u k q.1 q.2)) := by
  obtain ⟨F, hFc, hFΩ, hFU, hFm⟩ := hΩo.exists_iUnion_isClosed
  have hFk : ∀ m, IsCompact (F m) := fun m =>
    Metric.isCompact_of_isClosed_isBounded (hFc m) (hΩb.subset (hFΩ m))
  have hT : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  have hloc := fun (m : ℕ) (k : Fin 3) =>
    e1c_local hK hΩo hΩb hf hJ hu0 he h hw (hFk m) (hFΩ m) k (hT m)
  set D : ℕ → ℝ × E N → ℝ := fun n q => ∑ k, (un n k q.1 q.2 - u k q.1 q.2) ^ 2 with hD
  have hDi : ∀ m n, Integrable (D n) (QT (F m) (m + 1)) := fun m n =>
    integrable_finsetSum _ fun k _ => (hloc m k).2.1 n
  have hDl : ∀ m : ℕ, Tendsto (fun n => ∫ q, D n q ∂(QT (F m) (m + 1))) atTop (𝓝 0) := by
    intro m
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hloc m k).2.2
    simp only [Finset.sum_const_zero] at h1
    refine h1.congr fun n => ?_
    rw [hD, integral_finsetSum _ fun k _ => (hloc m k).2.1 n]
  obtain ⟨φ, hφ, hφI⟩ := extraction_forall_of_eventually'
    (P := fun m n => ∫ q, D n q ∂(QT (F m) (m + 1)) ≤ (1 / 2 : ℝ) ^ m) fun m => by
      have := (tendsto_order.1 (hDl m)).2 ((1 / 2 : ℝ) ^ m) (by positivity)
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 this
      exact ⟨n0, fun n hn => (hn0 n hn).le⟩
  refine ⟨φ, hφ, ?_⟩
  have hcov : (Ioi (0 : ℝ)) ×ˢ Ω = ⋃ m : ℕ, (Ioo (0 : ℝ) (m + 1)) ×ˢ F m := by
    ext ⟨t, x⟩
    simp only [mem_prod, mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨ht, hx⟩
      rw [← hFU] at hx
      obtain ⟨m1, hm1⟩ := mem_iUnion.1 hx
      obtain ⟨m2, hm2⟩ := exists_nat_gt t
      refine ⟨max m1 m2, ⟨ht, ?_⟩, hFm (le_max_left _ _) hm1⟩
      have : (m2 : ℝ) ≤ ((max m1 m2 : ℕ) : ℝ) := by exact_mod_cast le_max_right m1 m2
      linarith
    · rintro ⟨m, ⟨ht, -⟩, hx⟩
      exact ⟨ht, hFΩ m hx⟩
  rw [Qinf, Measure.prod_restrict, hcov, ae_restrict_iUnion_iff]
  intro m0
  rw [← Measure.prod_restrict]
  have hmono : ∀ m ≥ m0, QT (F m0) (m0 + 1) ≤ QT (F m) (m + 1) := by
    intro m hm
    rw [QT, QT, Measure.prod_restrict, Measure.prod_restrict]
    refine Measure.restrict_mono (Set.prod_mono (Ioo_subset_Ioo_right ?_) (hFm hm)) le_rfl
    have : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hDnn : ∀ n q, 0 ≤ D n q := fun n q => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hlin : ∀ m, ∫⁻ q, ENNReal.ofReal (D (φ (m + m0)) q) ∂(QT (F m0) (m0 + 1)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + m0)) := by
    intro m
    calc _ ≤ ∫⁻ q, ENNReal.ofReal (D (φ (m + m0)) q) ∂(QT (F (m + m0)) ((m + m0 : ℕ) + 1)) :=
          lintegral_mono' (hmono _ (Nat.le_add_left _ _)) le_rfl
      _ = ENNReal.ofReal (∫ q, D (φ (m + m0)) q ∂(QT (F (m + m0)) ((m + m0 : ℕ) + 1))) :=
          (ofReal_integral_eq_lintegral_ofReal (hDi _ _)
            (Eventually.of_forall (hDnn _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hφI (m + m0))
  have hmeas : ∀ m, AEMeasurable (fun q => ENNReal.ofReal (D (φ (m + m0)) q))
      (QT (F m0) (m0 + 1)) := fun m => (hDi m0 _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsum : ∫⁻ q, ∑' m, ENNReal.ofReal (D (φ (m + m0)) q) ∂(QT (F m0) (m0 + 1)) ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlin)
    have hsm : Summable fun m : ℕ => (1 / 2 : ℝ) ^ (m + m0) :=
      (summable_nat_add_iff m0).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum] with q hq k
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq.ne
  have h2 : Tendsto (fun m => D (φ (m + m0)) q) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h3
    refine h3.congr fun m => ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (hDnn _ _)
  have h4 : Tendsto (fun m => D (φ m) q) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat m0).1 h2
  have h5 : Tendsto (fun m => (un (φ m) k q.1 q.2 - u k q.1 q.2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun m => sq_nonneg _) (fun m =>
      Finset.single_le_sum (f := fun k => (un (φ m) k q.1 q.2 - u k q.1 q.2) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k)) h4
  have h6 : Tendsto (fun m => un (φ m) k q.1 q.2 - u k q.1 q.2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h7 := h5.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h7
    exact h7
  simpa using h6.add_const (u k q.1 q.2)

end

/-! ### Passage to the limit in the equations -/

section

private theorem e2_im {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

/-- Cauchy–Schwarz for real `L²` functions. -/
private theorem e2_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (e1c_cs hf hg)

/-- Products of a.e. convergent bounded sequences and weakly convergent bounded sequences. -/
private theorem e2_sw {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℕ → α → ℝ} {c0 : α → ℝ}
    {v : ℕ → α → ℝ} {v0 g : α → ℝ} {C B : ℝ}
    (hcm : ∀ n, AEStronglyMeasurable (c n) μ) (hc0 : AEStronglyMeasurable c0 μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |c n x| ≤ C) (hb0 : ∀ᵐ x ∂μ, |c0 x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 (c0 x)))
    (hv : ∀ n, MemLp (v n) 2 μ)
    (hvb : ∀ n, ∫ x, v n x ^ 2 ∂μ ≤ B)
    (hw : ∀ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, v n x * g x ∂μ) atTop
      (𝓝 (∫ x, v0 x * g x ∂μ)))
    (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, c n x * v n x * g x ∂μ) atTop (𝓝 (∫ x, c0 x * v0 x * g x ∂μ)) := by
  have hC : ∀ {f : α → ℝ}, AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, |f x| ≤ 2 * C) →
      MemLp (fun x => f x * g x) 2 μ := by
    intro f hf hfb
    refine MemLp.of_le_mul (c := 2 * C) hg (hf.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hfb] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hcg : MemLp (fun x => c0 x * g x) 2 μ := hC hc0 (by
    filter_upwards [hb0] with x hx
    linarith [abs_nonneg (c0 x)])
  have hdm : ∀ n, MemLp (fun x => (c n x - c0 x) * g x) 2 μ := fun n =>
    hC ((hcm n).sub hc0) (by
      filter_upwards [hb n, hb0] with x hx hx0
      have := abs_sub (c n x) (c0 x)
      linarith)
  have h1 : Tendsto (fun n => ∫ x, ((c n x - c0 x) * g x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * C) ^ 2 * g x ^ 2)
      (fun n => (hdm n).integrable_sq.aestronglyMeasurable) (hg.integrable_sq.const_mul _)
      (fun n => ?_) ?_
    · filter_upwards [hb n, hb0] with x hx hx0
      have h3 : |c n x - c0 x| ≤ 2 * C := by
        have := abs_sub (c n x) (c0 x)
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    · filter_upwards [hlim] with x hx
      have h4 : Tendsto (fun n => ((c n x - c0 x) * g x) ^ 2) atTop
          (𝓝 (((c0 x - c0 x) * g x) ^ 2)) := ((hx.sub_const _).mul_const _).pow 2
      simpa using h4
  have h2 : Tendsto (fun n => ∫ x, v n x * ((c n x - c0 x) * g x) ∂μ) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n => Real.sqrt B * Real.sqrt (∫ x, ((c n x - c0 x) * g x) ^ 2 ∂μ))
        atTop (𝓝 0) := by
      have := (h1.sqrt).const_mul (Real.sqrt B)
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) h5
    rw [Real.norm_eq_abs]
    refine (e2_cs (hv n) (hdm n)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hvb n)) (Real.sqrt_nonneg _)
  have h6 := h2.add (hw _ hcg)
  rw [zero_add] at h6
  have e0 : ∫ x, v0 x * (c0 x * g x) ∂μ = ∫ x, c0 x * v0 x * g x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e0] at h6
  refine h6.congr fun n => ?_
  rw [← integral_add (e2_im (hv n) (hdm n)) (e2_im (hv n) hcg)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

private theorem e2_flux_lin (p : Params) (k : Fin 3) (a b h da db dh j : ℝ) :
    Flux p k a b h da db dh j = Flux p k a b h 1 0 0 0 * da + Flux p k a b h 0 1 0 0 * db +
      Flux p k a b h 0 0 1 0 * dh + Flux p k a b h 0 0 0 1 * j := by
  fin_cases k <;> simp [Flux, Params.fluxC, Params.fluxM, Params.gradPressureC,
    Params.gradPressureM] <;> ring

private theorem e2_closed : IsClosed closedState := by
  rw [← closure_openState]
  exact isClosed_closure

private theorem e2_qt_ac {N : ℕ} (Ω : Set (E N)) (T : ℝ) : QT Ω T ≪ Qinf Ω :=
  Measure.AbsolutelyContinuous.prod
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
    Measure.AbsolutelyContinuous.rfl

private theorem e2_coef_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Params) (hK : p.Ordered) (k : Fin 3) {a b h : α → ℝ}
    (hs : ∀ᵐ x ∂μ, (a x, b x, h x) ∈ closedState) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hh : AEStronglyMeasurable h μ) (x y z w : ℝ) :
    AEStronglyMeasurable (fun q => Flux p k (a q) (b q) (h q) x y z w) μ :=
  (flux_memLp p hK k hs ha hb hh (memLp_const x) (memLp_const y) (memLp_const z)
    (memLp_const w)).aestronglyMeasurable

private theorem e2_coef_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Params) (hK : p.Ordered) (k : Fin 3) {a b h v g : α → ℝ}
    (hs : ∀ᵐ x ∂μ, (a x, b x, h x) ∈ closedState) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hh : AEStronglyMeasurable h μ) (x y z w : ℝ)
    (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun q => Flux p k (a q) (b q) (h q) x y z w * v q * g q) μ := by
  obtain ⟨C, hC0, hC⟩ := flux_bound p hK
  have hm := e2_coef_memLp p hK k hs ha hb hh x y z w
  have h1 : MemLp (fun q => Flux p k (a q) (b q) (h q) x y z w * v q) 2 μ := by
    refine MemLp.of_le_mul (c := C * (|x| + |y| + |z| + |w|)) hv
      (hm.mul hv.aestronglyMeasurable) ?_
    filter_upwards [hs] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC k _ _ _ x y z w hq) (abs_nonneg _)
  exact e2_im h1 hg

private theorem e2_term {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Params) (hK : p.Ordered) (k : Fin 3) {a b h : ℕ → α → ℝ} {a0 b0 h0 : α → ℝ}
    (hs : ∀ n x, (a n x, b n x, h n x) ∈ closedState)
    (hs0 : ∀ᵐ x ∂μ, (a0 x, b0 x, h0 x) ∈ closedState)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ) (ha0 : AEStronglyMeasurable a0 μ)
    (hb0 : AEStronglyMeasurable b0 μ) (hh0 : AEStronglyMeasurable h0 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (a0 x)) ∧
      Tendsto (fun n => b n x) atTop (𝓝 (b0 x)) ∧ Tendsto (fun n => h n x) atTop (𝓝 (h0 x)))
    (x y z w : ℝ) {v : ℕ → α → ℝ} {v0 g : α → ℝ} {B : ℝ} (hv : ∀ n, MemLp (v n) 2 μ)
    (hvb : ∀ n, ∫ q, v n q ^ 2 ∂μ ≤ B)
    (hw : ∀ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, v n x * g x ∂μ) atTop
      (𝓝 (∫ x, v0 x * g x ∂μ))) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ q, Flux p k (a n q) (b n q) (h n q) x y z w * v n q * g q ∂μ) atTop
      (𝓝 (∫ q, Flux p k (a0 q) (b0 q) (h0 q) x y z w * v0 q * g q ∂μ)) := by
  obtain ⟨C, hC0, hC⟩ := flux_bound p hK
  refine e2_sw (C := C * (|x| + |y| + |z| + |w|)) (B := B) (fun n => ?_) ?_ (fun n => ?_) ?_ ?_ hv
    hvb hw hg
  · exact e2_coef_memLp p hK k (Eventually.of_forall (hs n)) (ha n) (hb n) (hh n) x y z w
  · exact e2_coef_memLp p hK k hs0 ha0 hb0 hh0 x y z w
  · exact Eventually.of_forall fun q => hC k _ _ _ x y z w (hs n q)
  · filter_upwards [hs0] with q hq
    exact hC k _ _ _ x y z w hq
  · filter_upwards [hlim, hs0] with q hq hq'
    exact flux_tendsto p k (v := fun n => (a n q, b n q, h n q)) (fun n => hs n q) hq'
      (hq.1.prodMk_nhds (hq.2.1.prodMk_nhds hq.2.2))
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

private theorem e2_split {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Params) (hK : p.Ordered) (k : Fin 3) {a b h v0 v1 v2 v3 g : α → ℝ}
    (hs : ∀ᵐ x ∂μ, (a x, b x, h x) ∈ closedState) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hh : AEStronglyMeasurable h μ)
    (h0 : MemLp v0 2 μ) (h1 : MemLp v1 2 μ) (h2 : MemLp v2 2 μ) (h3 : MemLp v3 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ q, Flux p k (a q) (b q) (h q) (v0 q) (v1 q) (v2 q) (v3 q) * g q ∂μ =
        ((∫ q, Flux p k (a q) (b q) (h q) 1 0 0 0 * v0 q * g q ∂μ) +
        (∫ q, Flux p k (a q) (b q) (h q) 0 1 0 0 * v1 q * g q ∂μ)) +
        (∫ q, Flux p k (a q) (b q) (h q) 0 0 1 0 * v2 q * g q ∂μ) +
        ∫ q, Flux p k (a q) (b q) (h q) 0 0 0 1 * v3 q * g q ∂μ := by
  have i0 := e2_coef_int p hK k hs ha hb hh 1 0 0 0 h0 hg
  have i1 := e2_coef_int p hK k hs ha hb hh 0 1 0 0 h1 hg
  have i2 := e2_coef_int p hK k hs ha hb hh 0 0 1 0 h2 hg
  have i3 := e2_coef_int p hK k hs ha hb hh 0 0 0 1 h3 hg
  have i01 : Integrable (fun q => Flux p k (a q) (b q) (h q) 1 0 0 0 * v0 q * g q +
      Flux p k (a q) (b q) (h q) 0 1 0 0 * v1 q * g q) μ := i0.add i1
  have i012 : Integrable (fun q => Flux p k (a q) (b q) (h q) 1 0 0 0 * v0 q * g q +
      Flux p k (a q) (b q) (h q) 0 1 0 0 * v1 q * g q +
      Flux p k (a q) (b q) (h q) 0 0 1 0 * v2 q * g q) μ := i01.add i2
  rw [← integral_add i0 i1, ← integral_add i01 i2, ← integral_add i012 i3]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  rw [e2_flux_lin]
  ring

private theorem e2_flux_gen {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Params) (hK : p.Ordered) (k : Fin 3) {a b h : ℕ → α → ℝ} {a0 b0 h0 : α → ℝ}
    (hs : ∀ n x, (a n x, b n x, h n x) ∈ closedState)
    (hs0 : ∀ᵐ x ∂μ, (a0 x, b0 x, h0 x) ∈ closedState)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ) (ha0 : AEStronglyMeasurable a0 μ)
    (hb0 : AEStronglyMeasurable b0 μ) (hh0 : AEStronglyMeasurable h0 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (a0 x)) ∧
      Tendsto (fun n => b n x) atTop (𝓝 (b0 x)) ∧ Tendsto (fun n => h n x) atTop (𝓝 (h0 x)))
    {v0 v1 v2 : ℕ → α → ℝ} {w0 w1 w2 j g : α → ℝ} {B : ℝ}
    (hv0 : ∀ n, MemLp (v0 n) 2 μ) (hv1 : ∀ n, MemLp (v1 n) 2 μ) (hv2 : ∀ n, MemLp (v2 n) 2 μ)
    (hvb0 : ∀ n, ∫ q, v0 n q ^ 2 ∂μ ≤ B) (hvb1 : ∀ n, ∫ q, v1 n q ^ 2 ∂μ ≤ B)
    (hvb2 : ∀ n, ∫ q, v2 n q ^ 2 ∂μ ≤ B)
    (hw0 : MemLp w0 2 μ) (hw1 : MemLp w1 2 μ) (hw2 : MemLp w2 2 μ) (hj : MemLp j 2 μ)
    (hl0 : ∀ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, v0 n x * g x ∂μ) atTop
      (𝓝 (∫ x, w0 x * g x ∂μ)))
    (hl1 : ∀ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, v1 n x * g x ∂μ) atTop
      (𝓝 (∫ x, w1 x * g x ∂μ)))
    (hl2 : ∀ g, MemLp g 2 μ → Tendsto (fun n => ∫ x, v2 n x * g x ∂μ) atTop
      (𝓝 (∫ x, w2 x * g x ∂μ))) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ q, Flux p k (a n q) (b n q) (h n q) (v0 n q) (v1 n q) (v2 n q) (j q) *
      g q ∂μ) atTop
      (𝓝 (∫ q, Flux p k (a0 q) (b0 q) (h0 q) (w0 q) (w1 q) (w2 q) (j q) * g q ∂μ)) := by
  have t0 := e2_term p hK k hs hs0 ha hb hh ha0 hb0 hh0 hlim 1 0 0 0 hv0 hvb0 hl0 hg
  have t1 := e2_term p hK k hs hs0 ha hb hh ha0 hb0 hh0 hlim 0 1 0 0 hv1 hvb1 hl1 hg
  have t2 := e2_term p hK k hs hs0 ha hb hh ha0 hb0 hh0 hlim 0 0 1 0 hv2 hvb2 hl2 hg
  have t3 := e2_term p hK k hs hs0 ha hb hh ha0 hb0 hh0 hlim 0 0 0 1 (v := fun _ => j) (v0 := j)
    (fun _ => hj) (fun _ => le_rfl) (fun g hg => tendsto_const_nhds) hg
  have hsum := ((t0.add t1).add t2).add t3
  rw [e2_split p hK k hs0 ha0 hb0 hh0 hw0 hw1 hw2 hj hg]
  refine hsum.congr fun n => ?_
  exact (e2_split p hK k (Eventually.of_forall (hs n)) (ha n) (hb n) (hh n) (hv0 n) (hv1 n) (hv2 n)
    hj hg).symm

/-- Weak convergence of the fluxes. -/
private theorem e2_flux {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    [IsFiniteMeasure (volume.restrict Ω)] {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du)
    (hae : ∀ᵐ q ∂(Qinf Ω), ∀ k, Tendsto (fun n => un n k q.1 q.2) atTop (𝓝 (u k q.1 q.2)))
    (hst : ∀ᵐ q ∂(Qinf Ω), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState)
    {T : ℝ} (hT : 0 < T) (k : Fin 3) (i : Fin N) {g : ℝ × E N → ℝ} (hg : MemLp g 2 (QT Ω T)) :
    Tendsto (fun n => ∫ q, FluxAt p J (un n) (Dun n) k q.1 i q.2 * g q ∂(QT Ω T)) atTop
      (𝓝 (∫ q, FluxAt p J u Du k q.1 i q.2 * g q ∂(QT Ω T))) := by
  have hae' : ∀ᵐ q ∂(QT Ω T), ∀ k, Tendsto (fun n => un n k q.1 q.2) atTop (𝓝 (u k q.1 q.2)) :=
    (e2_qt_ac Ω T).ae_le hae
  have hst' : ∀ᵐ q ∂(QT Ω T), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState :=
    (e2_qt_ac Ω T).ae_le hst
  obtain ⟨B, hB⟩ := h.bound T hT
  have hum : ∀ n l, AEStronglyMeasurable (fun q : ℝ × E N => un n l q.1 q.2) (QT Ω T) :=
    fun n l => (hB n l).1.1.aestronglyMeasurable
  have hum0 : ∀ l, AEStronglyMeasurable (fun q : ℝ × E N => u l q.1 q.2) (QT Ω T) :=
    fun l => (hw.mem T hT l).1.aestronglyMeasurable
  have hlim : ∀ᵐ q ∂(QT Ω T), Tendsto (fun n => un n 0 q.1 q.2) atTop (𝓝 (u 0 q.1 q.2)) ∧
      Tendsto (fun n => un n 1 q.1 q.2) atTop (𝓝 (u 1 q.1 q.2)) ∧
      Tendsto (fun n => un n 2 q.1 q.2) atTop (𝓝 (u 2 q.1 q.2)) := by
    filter_upwards [hae'] with q hq
    exact ⟨hq 0, hq 1, hq 2⟩
  have m0 := hw.mem T hT 0
  have m1 := hw.mem T hT 1
  have m2 := hw.mem T hT 2
  have b0 := fun n => (hB n 0).2 i
  have b1 := fun n => (hB n 1).2 i
  have b2 := fun n => (hB n 2).2 i
  have w0 := fun g hg => (hw.weak T hT 0 g hg).2 i
  have w1 := fun g hg => (hw.weak T hT 1 g hg).2 i
  have w2 := fun g hg => (hw.weak T hT 2 g hg).2 i
  have hj := hJ.1 T hT i
  have key := e2_flux_gen (μ := QT Ω T) p hK k (a := fun n q => un n 0 q.1 q.2)
    (b := fun n q => un n 1 q.1 q.2) (h := fun n q => un n 2 q.1 q.2)
    (a0 := fun q => u 0 q.1 q.2) (b0 := fun q => u 1 q.1 q.2) (h0 := fun q => u 2 q.1 q.2)
    (v0 := fun n q => Dun n 0 q.1 i q.2) (v1 := fun n q => Dun n 1 q.1 i q.2)
    (v2 := fun n q => Dun n 2 q.1 i q.2) (w0 := fun q => Du 0 q.1 i q.2)
    (w1 := fun q => Du 1 q.1 i q.2) (w2 := fun q => Du 2 q.1 i q.2) (j := fun q => J q.1 i q.2)
    (g := g) (B := B)
    (fun n q => h.state n q.1 q.2) hst' (fun n => hum n 0)
    (fun n => hum n 1) (fun n => hum n 2) (hum0 0) (hum0 1) (hum0 2) hlim
    (fun n => (b0 n).1) (fun n => (b1 n).1) (fun n => (b2 n).1)
    (fun n => (b0 n).2) (fun n => (b1 n).2) (fun n => (b2 n).2)
    (m0.2 i) (m1.2 i) (m2.2 i) hj w0 w1 w2 hg
  simpa only [FluxAt] using key

/-- Weak convergence of the reactions. -/
private theorem e2_reac {N : ℕ} {p : Params} {Ω : Set (E N)}
    [IsFiniteMeasure (volume.restrict Ω)] {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ}
    {u0 : Fin 3 → E N → ℝ} {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ}
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du)
    (hae : ∀ᵐ q ∂(Qinf Ω), ∀ k, Tendsto (fun n => un n k q.1 q.2) atTop (𝓝 (u k q.1 q.2)))
    (hst : ∀ᵐ q ∂(Qinf Ω), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState)
    {T : ℝ} (hT : 0 < T) (k : Fin 3) {g : ℝ × E N → ℝ} (hg : MemLp g 2 (QT Ω T)) :
    Tendsto (fun n => ∫ q, ReacAt fc fm fh (un n) k q.1 q.2 * g q ∂(QT Ω T)) atTop
      (𝓝 (∫ q, ReacAt fc fm fh u k q.1 q.2 * g q ∂(QT Ω T))) := by
  have hae' : ∀ᵐ q ∂(QT Ω T), ∀ k, Tendsto (fun n => un n k q.1 q.2) atTop (𝓝 (u k q.1 q.2)) :=
    (e2_qt_ac Ω T).ae_le hae
  have hst' : ∀ᵐ q ∂(QT Ω T), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState :=
    (e2_qt_ac Ω T).ae_le hst
  obtain ⟨C, hC0, hC⟩ := reac_bound hf
  obtain ⟨B, hB⟩ := h.bound T hT
  have hum : ∀ n l, AEStronglyMeasurable (fun q : ℝ × E N => un n l q.1 q.2) (QT Ω T) :=
    fun n l => (hB n l).1.1.aestronglyMeasurable
  have hum0 : ∀ l, AEStronglyMeasurable (fun q : ℝ × E N => u l q.1 q.2) (QT Ω T) :=
    fun l => (hw.mem T hT l).1.aestronglyMeasurable
  have h1 : MemLp (fun _ : ℝ × E N => (1 : ℝ)) 2 (QT Ω T) := memLp_const 1
  have hv : ∀ n, MemLp (fun q : ℝ × E N => 1 + un n 2 q.1 q.2) 2 (QT Ω T) :=
    fun n => h1.add (hB n 2).1.1
  have hv0 : MemLp (fun q : ℝ × E N => 1 + u 2 q.1 q.2) 2 (QT Ω T) := h1.add (hw.mem T hT 2).1
  have main := e2_sw (μ := QT Ω T) (g := g) (C := C)
    (B := ∫ _q : ℝ × E N, (2 : ℝ) ∂(QT Ω T) + 2 * B)
    (c := fun n q => ReacAt fc fm fh (un n) k q.1 q.2 * (1 + un n 2 q.1 q.2)⁻¹)
    (c0 := fun q => ReacAt fc fm fh u k q.1 q.2 * (1 + u 2 q.1 q.2)⁻¹)
    (v := fun n q => 1 + un n 2 q.1 q.2) (v0 := fun q => 1 + u 2 q.1 q.2) ?_ ?_ ?_ ?_ ?_ hv ?_ ?_ hg
  · have e0 : ∫ q, ReacAt fc fm fh u k q.1 q.2 * (1 + u 2 q.1 q.2)⁻¹ * (1 + u 2 q.1 q.2) * g q
        ∂(QT Ω T) = ∫ q, ReacAt fc fm fh u k q.1 q.2 * g q ∂(QT Ω T) := by
      refine integral_congr_ae ?_
      filter_upwards [hst'] with q hq
      have : 0 ≤ u 2 q.1 q.2 := hq.2.2.2
      rw [inv_mul_cancel_right₀ (by positivity)]
    rw [e0] at main
    refine main.congr fun n => integral_congr_ae (Eventually.of_forall fun q => ?_)
    have : 0 ≤ un n 2 q.1 q.2 := (h.state n q.1 q.2).2.2.2
    simp only
    rw [inv_mul_cancel_right₀ (by positivity)]
  · intro n
    exact (reac_memLp hf k (Eventually.of_forall fun q => h.state n q.1 q.2) (hum n 0) (hum n 1)
      (hB n 2).1.1).aestronglyMeasurable.mul
      ((hv n).aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable)
  · exact (reac_memLp hf k hst' (hum0 0) (hum0 1) (hw.mem T hT 2).1).aestronglyMeasurable.mul
      (hv0.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable)
  · intro n
    refine Eventually.of_forall fun q => ?_
    have h2 : 0 ≤ un n 2 q.1 q.2 := (h.state n q.1 q.2).2.2.2
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 1 + un n 2 q.1 q.2),
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hC k _ _ _ (h.state n q.1 q.2)
  · filter_upwards [hst'] with q hq
    have h2 : 0 ≤ u 2 q.1 q.2 := hq.2.2.2
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 1 + u 2 q.1 q.2),
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hC k _ _ _ hq
  · filter_upwards [hae', hst'] with q hq hq'
    have h2 : 0 ≤ u 2 q.1 q.2 := hq'.2.2.2
    refine Tendsto.mul ?_ (((hq 2).const_add 1).inv₀ (by positivity))
    exact reac_tendsto hf k (v := fun n => (un n 0 q.1 q.2, un n 1 q.1 q.2, un n 2 q.1 q.2))
      (fun n => h.state n q.1 q.2) hq' ((hq 0).prodMk_nhds ((hq 1).prodMk_nhds (hq 2)))
  · intro n
    have h3 := (hB n 2).1.2
    have h4 := (hB n 2).1.1.integrable_sq
    calc ∫ q, (1 + un n 2 q.1 q.2) ^ 2 ∂(QT Ω T)
        ≤ ∫ q, (2 + 2 * un n 2 q.1 q.2 ^ 2) ∂(QT Ω T) :=
          integral_mono (hv n).integrable_sq ((integrable_const 2).add (h4.const_mul 2))
            fun q => by
              simp only
              nlinarith [sq_nonneg (1 - un n 2 q.1 q.2)]
      _ = ∫ _q : ℝ × E N, (2 : ℝ) ∂(QT Ω T) + 2 * ∫ q, un n 2 q.1 q.2 ^ 2 ∂(QT Ω T) := by
          rw [integral_add (integrable_const 2) (h4.const_mul 2), integral_const_mul]
      _ ≤ _ := by linarith
  · intro g' hg'
    have h5 := (hw.weak T hT 2 g' hg').1.const_add (∫ q, 1 * g' q ∂(QT Ω T))
    have e1 : ∀ f : ℝ × E N → ℝ, MemLp f 2 (QT Ω T) → ∫ q, (1 + f q) * g' q ∂(QT Ω T) =
        ∫ q, 1 * g' q ∂(QT Ω T) + ∫ q, f q * g' q ∂(QT Ω T) := by
      intro f hf'
      rw [← integral_add (e2_im h1 hg') (e2_im hf' hg')]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [e1 _ (hw.mem T hT 2).1]
    exact h5.congr fun n => (e1 _ (hB n 2).1.1).symm

private theorem e2_time_memLp {N : ℕ} {Ω : Set (E N)} [IsFiniteMeasure (volume.restrict Ω)] {T : ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) {f : E N → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun q : ℝ × E N => φ q.1 * f q.2) 2 (QT Ω T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
    hφ.continuousOn
  have hf2 : MemLp (fun q : ℝ × E N => f q.2) 2 (QT Ω T) := hf.comp_snd _
  have hφm : AEStronglyMeasurable (fun q : ℝ × E N => φ q.1) (QT Ω T) :=
    (hφ.comp continuous_fst).aestronglyMeasurable
  have hI : ∀ᵐ q ∂(QT Ω T), q.1 ∈ Ioo (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  refine MemLp.of_le_mul (c := C) hf2 (hφm.mul hf2.aestronglyMeasurable) ?_
  filter_upwards [hI] with q hq
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (Ioo_subset_Icc_self hq)) (norm_nonneg _)

private theorem e2_fub {N : ℕ} {Ω : Set (E N)} [IsFiniteMeasure (volume.restrict Ω)] {T : ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) {f : E N → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {w : ℝ → E N → ℝ} (hw : MemLp (fun q : ℝ × E N => w q.1 q.2) 2 (QT Ω T)) :
    IntegrableOn (fun t => φ t * ∫ x in Ω, w t x * f x) (Ioo (0 : ℝ) T) ∧
      ∫ t in Ioo (0 : ℝ) T, φ t * ∫ x in Ω, w t x * f x =
        ∫ q, w q.1 q.2 * (φ q.1 * f q.2) ∂(QT Ω T) := by
  have hi : Integrable (fun q : ℝ × E N => w q.1 q.2 * (φ q.1 * f q.2)) (QT Ω T) :=
    e2_im hw (e2_time_memLp hφ hf)
  have he : ∀ t, ∫ x in Ω, w t x * (φ t * f x) = φ t * ∫ x in Ω, w t x * f x := by
    intro t
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  constructor
  · exact (hi.integral_prod_left).congr (Eventually.of_forall he)
  · rw [integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall fun t => (he t).symm)

private theorem e2_slice {N : ℕ} {Ω : Set (E N)} [IsFiniteMeasure (volume.restrict Ω)] {T : ℝ}
    {f : E N → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {w : ℝ → E N → ℝ} (hw : MemLp (fun q : ℝ × E N => w q.1 q.2) 2 (QT Ω T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Integrable (fun x => w t x * f x) (volume.restrict Ω) := by
  have hf2 : MemLp (fun q : ℝ × E N => f q.2) 2 (QT Ω T) := hf.comp_snd _
  exact (e2_im hw hf2).prod_right_ae

private theorem e2_gpair_int {N : ℕ} {p : Params} {Ω : Set (E N)}
    [IsFiniteMeasure (volume.restrict Ω)] {fc fm fh : ℝ × ℝ × ℝ → ℝ}
    {J : ℝ → Fin N → E N → ℝ} {v : Fin 3 → ℝ → E N → ℝ} {Dv : Fin 3 → ℝ → Fin N → E N → ℝ}
    {T : ℝ} (k : Fin 3)
    (hF : ∀ i, MemLp (fun q : ℝ × E N => FluxAt p J v Dv k q.1 i q.2) 2 (QT Ω T))
    (hR : MemLp (fun q : ℝ × E N => ReacAt fc fm fh v k q.1 q.2) 2 (QT Ω T))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {f : E N → ℝ} {Df : Fin N → E N → ℝ} (hf : IsH1 Ω f Df) :
    IntegrableOn (fun t => φ t * gpair p Ω fc fm fh J v Dv k t f Df) (Ioo (0 : ℝ) T) ∧
    ∫ t in Ioo (0 : ℝ) T, φ t * gpair p Ω fc fm fh J v Dv k t f Df =
      -(∑ i, ∫ q, FluxAt p J v Dv k q.1 i q.2 * (φ q.1 * Df i q.2) ∂(QT Ω T)) +
        ∫ q, ReacAt fc fm fh v k q.1 q.2 * (φ q.1 * f q.2) ∂(QT Ω T) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      -(∑ i, φ t * ∫ x in Ω, FluxAt p J v Dv k t i x * Df i x) +
        φ t * ∫ x in Ω, ReacAt fc fm fh v k t x * f x =
      φ t * gpair p Ω fc fm fh J v Dv k t f Df := by
    have h1 := ae_all_iff.2 fun i => e2_slice (w := fun t x => FluxAt p J v Dv k t i x)
      (hf.2 i).1 (hF i)
    filter_upwards [h1] with t ht
    rw [gpair, integral_finsetSum _ (fun i _ => ht i), ← Finset.mul_sum]
    ring
  have i1 : ∀ i, _ := fun i => e2_fub hφ (hf.2 i).1 (w := fun t x => FluxAt p J v Dv k t i x) (hF i)
  have i2 := e2_fub hφ hf.1 (w := fun t x => ReacAt fc fm fh v k t x) hR
  have i3 : IntegrableOn (fun t => -(∑ i, φ t * ∫ x in Ω, FluxAt p J v Dv k t i x * Df i x))
      (Ioo (0 : ℝ) T) := (integrable_finsetSum _ fun i _ => (i1 i).1).neg
  refine ⟨(i3.add i2.1).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add i3 i2.1, integral_neg,
    integral_finsetSum _ (fun i _ => (i1 i).1), i2.2]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (i1 i).2

private theorem e2_prim {lam : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    prim (ψ 0) (fun s => Real.exp (lam * s) * (lam * ψ s + deriv ψ s)) t =
      Real.exp (lam * t) * ψ t := by
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (lam * s) * ψ s)
      (Real.exp (lam * s) * (lam * ψ s + deriv ψ s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    have h2 : HasDerivAt ψ (deriv ψ s) s :=
      ((hψ.differentiable (by simp)) s).hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hc : Continuous (fun s => Real.exp (lam * s) * (lam * ψ s + deriv ψ s)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hψ.continuous).add (hψ.continuous_deriv (by simp)))
  rw [prim, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp

private theorem e2_deriv_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {T : ℝ} (hψT : ∀ t ≥ T, ψ t = 0) :
    ∀ t ≥ T, deriv ψ t = 0 := by
  have hc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have h1 : EqOn (deriv ψ) (fun _ => 0) (Ioi T) := by
    intro t ht
    have : ψ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hψT s (le_of_lt hs)
    rw [this.deriv_eq]
    simp
  have h2 := h1.closure hc continuous_const
  rw [closure_Ioi] at h2
  exact fun t ht => h2 ht

private theorem e2_Ioi {f : ℝ → ℝ} {T : ℝ} (hf : ∀ t ≥ T, f t = 0) :
    ∫ t in Ioi (0 : ℝ), f t = ∫ t in Ioo (0 : ℝ) T, f t :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
    fun t ht => hf t (not_lt.1 fun h => ht.2 ⟨ht.1, h⟩)

private theorem limitSol_of_conv {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : ∀ k, IsH1 Ω (e k) (De k))
    {lam : ℝ} {un : ℕ → Fin 3 → ℝ → E N → ℝ} {Dun : ℕ → Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : ApproxSeq p Ω fc fm fh J u0 e De lam un Dun)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ} (hw : WeakConv Ω un Dun u Du)
    (hae : ∀ᵐ q ∂(Qinf Ω), ∀ k, Tendsto (fun n => un n k q.1 q.2) atTop (𝓝 (u k q.1 q.2))) :
    LimitSol p Ω fc fm fh J u0 e De u Du := by
  have _ := hΩo
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hst : ∀ᵐ q ∂(Qinf Ω), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState := by
    filter_upwards [hae] with q hq
    exact e2_closed.mem_of_tendsto ((hq 0).prodMk_nhds ((hq 1).prodMk_nhds (hq 2)))
      (Eventually.of_forall fun n => h.state n q.1 q.2)
  refine ⟨hst, hw.mem, hw.h1, ?_⟩
  intro i k ψ hψ T hT hψT
  have hd0 := e2_deriv_zero hψ hψT
  have hψc : Continuous ψ := hψ.continuous
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := h.bound T hT
  have hei := he i
  -- the two sides
  have hu0T : MemLp (fun q : ℝ × E N => u0 k q.2) 2 (QT Ω T) := (hu0 k).comp_snd _
  have hfl := fun j => e2_flux hK hJ h hw hae hst hT k j
    (e2_time_memLp (T := T) hψc (hei.2 j).1)
  have hre := e2_reac hf h hw hae hst hT k (e2_time_memLp (T := T) hψc hei.1)
  have hFm : ∀ (v : Fin 3 → ℝ → E N → ℝ) (Dv : Fin 3 → ℝ → Fin N → E N → ℝ),
      (∀ᵐ q ∂(QT Ω T), (v 0 q.1 q.2, v 1 q.1 q.2, v 2 q.1 q.2) ∈ closedState) →
      (∀ l, MemLp (fun q : ℝ × E N => v l q.1 q.2) 2 (QT Ω T)) →
      (∀ l j, MemLp (fun q : ℝ × E N => Dv l q.1 j q.2) 2 (QT Ω T)) →
      (∀ j, MemLp (fun q : ℝ × E N => FluxAt p J v Dv k q.1 j q.2) 2 (QT Ω T)) ∧
        MemLp (fun q : ℝ × E N => ReacAt fc fm fh v k q.1 q.2) 2 (QT Ω T) := by
    intro v Dv hs hv hDv
    refine ⟨fun j => ?_, ?_⟩
    · exact flux_memLp p hK k hs (hv 0).aestronglyMeasurable (hv 1).aestronglyMeasurable
        (hv 2).aestronglyMeasurable (hDv 0 j) (hDv 1 j) (hDv 2 j) (hJ.1 T hT j)
    · exact reac_memLp hf k hs (hv 0).aestronglyMeasurable (hv 1).aestronglyMeasurable (hv 2)
  have hst' : ∀ᵐ q ∂(QT Ω T), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState :=
    (e2_qt_ac Ω T).ae_le hst
  have mu := hFm u Du hst' (fun l => (hw.mem T hT l).1) (fun l j => (hw.mem T hT l).2 j)
  have mn := fun n => hFm (un n) (Dun n) (Eventually.of_forall fun q => h.state n q.1 q.2)
    (fun l => (hB n l).1.1) (fun l j => ((hB n l).2 j).1)
  have Gu := e2_gpair_int (p := p) (J := J) k mu.1 mu.2 hψc hei
  have Gn := fun n => e2_gpair_int (p := p) (J := J) k (mn n).1 (mn n).2 hψc hei
  have hsum : Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T,
      ψ t * gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i)) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) T, ψ t * gpair p Ω fc fm fh J u Du k t (e i) (De i))) := by
    rw [Gu.2]
    refine ((tendsto_finsetSum _ fun j _ => hfl j).neg.add hre).congr fun n => ?_
    exact (Gn n).2.symm
  have Au := e2_fub hdc hei.1 (w := fun t x => u k t x - u0 k x) ((hw.mem T hT k).1.sub hu0T)
  have An := fun n => e2_fub hdc hei.1 (w := fun t x => un n k t x - u0 k x)
    ((hB n k).1.1.sub hu0T)
  have hg1 := e2_time_memLp (T := T) hdc hei.1
  have hsub : ∀ f : ℝ × E N → ℝ, MemLp f 2 (QT Ω T) →
      ∫ q, (f q - u0 k q.2) * (deriv ψ q.1 * e i q.2) ∂(QT Ω T) =
        ∫ q, f q * (deriv ψ q.1 * e i q.2) ∂(QT Ω T) -
          ∫ q, u0 k q.2 * (deriv ψ q.1 * e i q.2) ∂(QT Ω T) := by
    intro f hf'
    rw [← integral_sub (e2_im hf' hg1) (e2_im hu0T hg1)]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hA : Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T,
      deriv ψ t * ∫ x in Ω, (un n k t x - u0 k x) * e i x) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) T, deriv ψ t * ∫ x in Ω, (u k t x - u0 k x) * e i x)) := by
    rw [Au.2, hsub _ (hw.mem T hT k).1]
    refine ((hw.weak T hT k _ hg1).1.sub_const _).congr fun n => ?_
    rw [(An n).2, hsub _ (hB n k).1.1]
  -- the residual tends to zero
  obtain ⟨r, hr, hrn⟩ := h.eqn T hT i k
  set b : ℝ → ℝ := fun s => Real.exp (lam * s) * (lam * ψ s + deriv ψ s) with hb
  have hbc : Continuous b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hψc).add hdc)
  have hbm : MemLp b 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
      hbc.continuousOn
    refine MemLp.of_bound hbc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  have hbT : prim (ψ 0) b T = 0 := by
    rw [hb, e2_prim hψ, hψT T le_rfl, mul_zero]
  have hres : Tendsto (fun n => -(∫ t in Ioo (0 : ℝ) T,
      deriv ψ t * ∫ x in Ω, (un n k t x - u0 k x) * e i x) -
      ∫ t in Ioo (0 : ℝ) T, ψ t * gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun n => r n * (|ψ 0| + Real.sqrt (∫ t in Ioo (0 : ℝ) T, b t ^ 2))) atTop
        (𝓝 0) := by
      simpa using hr.mul_const (|ψ 0| + Real.sqrt (∫ t in Ioo (0 : ℝ) T, b t ^ 2))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hrn] with n hn
    have h1 := hn (ψ 0) b hbm hbT
    have hneg : IntegrableOn (fun t => -(deriv ψ t * ∫ x in Ω, (un n k t x - u0 k x) * e i x))
        (Ioo (0 : ℝ) T) := (An n).1.neg
    rw [Real.norm_eq_abs, ← integral_neg, ← integral_sub hneg (Gn n).1]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h2 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add]
      simp
    simp only [hb]
    rw [e2_prim hψ]
    generalize (∫ x in Ω, (un n k t x - u0 k x) * e i x) = A
    generalize gpair p Ω fc fm fh J (un n) (Dun n) k t (e i) (De i) = G
    linear_combination (deriv ψ t * A + ψ t * G) * h2
  have hlim := tendsto_nhds_unique hres (hA.neg.sub hsum)
  rw [e2_Ioi (T := T) (fun t ht => by rw [hd0 t ht, zero_mul]),
    e2_Ioi (T := T) (fun t ht => by rw [hψT t ht, zero_mul])]
  linarith

end

/-! ### The equations in integrated form -/

section

private theorem f1_ae_Ioi {P : ℝ → Prop}
    (h : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), P t := by
  have e : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨n, ht, _⟩
      exact ht
  rw [e, ae_restrict_iUnion_iff]
  exact fun n => h _ (by positivity)

private theorem f1_slice {N : ℕ} {Ω : Set (E N)} {f : ℝ → E N → ℝ}
    (h : ∀ T > 0, MemLp (fun q : ℝ × E N => f q.1 q.2) 2 (QT Ω T)) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (f t) 2 (volume.restrict Ω) := by
  refine f1_ae_Ioi fun T hT => ?_
  have h1 := (h T hT).integrable_sq.prod_right_ae
  have h2 := (h T hT).aestronglyMeasurable.prodMk_left
  filter_upwards [h1, h2] with t ht1 ht2
  exact (memLp_two_iff_integrable_sq ht2).2 ht1

private theorem f1_swap {T : ℝ} {g θ : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T))
    (hθ : IntegrableOn θ (Ioo 0 T)) :
    ∫ t in Ioo 0 T, (∫ s in Ioo t T, θ s) * g t =
      ∫ s in Ioo 0 T, θ s * ∫ t in Ioo 0 s, g t := by
  have hi : Integrable (Function.uncurry fun t s : ℝ =>
      (Ioi t).indicator (fun s => g t * θ s) s)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    have h1 := (Integrable.mul_prod hg hθ).indicator
      (measurableSet_lt (measurable_fst (α := ℝ) (β := ℝ)) (measurable_snd (α := ℝ) (β := ℝ)))
    refine h1.congr (Eventually.of_forall fun q => ?_)
    by_cases hq : q.1 < q.2
    · simp [Function.uncurry, indicator, hq]
    · simp [Function.uncurry, indicator, hq]
  have hsw := integral_integral_swap hi
  have e1 : ∫ t in Ioo 0 T, (∫ s in Ioo t T, θ s) * g t =
      ∫ t in Ioo 0 T, ∫ s in Ioo 0 T, (Ioi t).indicator (fun s => g t * θ s) s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [setIntegral_indicator measurableSet_Ioi, integral_const_mul]
    have : Ioo 0 T ∩ Ioi t = Ioo t T := by
      ext s
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨ht.1.trans h1, h2⟩, h1⟩
    rw [this, mul_comm]
  have e2 : ∫ s in Ioo 0 T, θ s * ∫ t in Ioo 0 s, g t =
      ∫ s in Ioo 0 T, ∫ t in Ioo 0 T, (Ioi t).indicator (fun s => g t * θ s) s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h1 : (fun t => (Ioi t).indicator (fun s => g t * θ s) s) =
        (Iio s).indicator fun t => g t * θ s := by
      funext t
      by_cases h : t < s
      · simp [indicator, h]
      · simp [indicator, h]
    rw [h1, setIntegral_indicator measurableSet_Iio, integral_mul_const]
    have : Ioo 0 T ∩ Iio s = Ioo 0 s := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hs.2⟩, h2⟩
    rw [this, mul_comm]
  rw [e1, e2, hsw]

private theorem f1_prim_integrable {T : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) :
    IntegrableOn (fun t => ∫ s in Ioo 0 t, g s) (Ioo 0 T) := by
  have hg' : IntegrableOn g (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hg
  have h1 := intervalIntegral.continuousOn_primitive hg'
  have h2 : ContinuousOn (fun t => ∫ s in Ioo 0 t, g s) (Icc 0 T) :=
    h1.congr fun t _ => (integral_Ioc_eq_integral_Ioo (f := g)).symm
  exact (h2.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- The fundamental lemma in time. -/
private theorem f1_time {q g : ℝ → ℝ} (hq : ∀ T > 0, IntegrableOn q (Ioo 0 T))
    (hg : ∀ T > 0, IntegrableOn g (Ioo 0 T))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∀ T > 0, (∀ t ≥ T, ψ t = 0) →
      -(∫ t in Ioi (0 : ℝ), deriv ψ t * q t) = ∫ t in Ioi (0 : ℝ), ψ t * g t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), q t = ∫ s in Ioo 0 t, g s := by
  have hloc : LocallyIntegrableOn (fun t => q t - ∫ s in Ioo 0 t, g s) (Ioi 0) volume := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    refine ⟨Ioo 0 (x + 1), ?_, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx0 (by linarith))
    · exact (hq _ (by linarith)).sub (f1_prim_integrable (hg _ (by linarith)))
  have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [key] with t ht h0
    exact sub_eq_zero.1 (ht h0)
  intro θ hθ hθc hθs
  obtain ⟨R, hR⟩ := hθc.isCompact.bddAbove
  set T : ℝ := max R 0 + 1 with hTdef
  have hT : 0 < T := by have := le_max_right R 0; linarith
  have hθT : ∀ t, T ≤ t → θ t = 0 := by
    intro t ht
    by_contra hne
    have := hR (subset_tsupport θ hne)
    have := le_max_left R 0
    linarith
  have hθ0 : ∀ t, t ≤ 0 → θ t = 0 := by
    intro t ht
    by_contra hne
    exact absurd (hθs (subset_tsupport θ hne)) (not_lt.2 ht)
  have hc := hθ.continuous
  set ψ : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, θ s) - ∫ s in (0 : ℝ)..T, θ s with hψ
  have hd : ∀ t, HasDerivAt ψ (θ t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub_const _
  have hde : deriv ψ = θ := funext fun t => (hd t).deriv
  have hψs : ContDiff ℝ ∞ ψ := by
    rw [contDiff_infty_iff_deriv, hde]
    exact ⟨fun t => (hd t).differentiableAt, hθ⟩
  have hψT : ∀ t ≥ T, ψ t = 0 := by
    intro t ht
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 T) (hc.intervalIntegrable (μ := volume) T t)
    have h2 : ∫ s in T..t, θ s = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hθT s hs.1.le
    simp only [hψ]
    linarith
  have hw := h ψ hψs T hT hψT
  rw [hde] at hw
  have cut : ∀ f : ℝ → ℝ, (∀ t, T ≤ t → f t = 0) →
      ∫ t in Ioi (0 : ℝ), f t = ∫ t in Ioo 0 T, f t := by
    intro f hf
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      ?_)
    intro t ht
    refine hf t (not_lt.1 fun h' => ht.2 ⟨ht.1, h'⟩)
  rw [cut _ fun t ht => by simp [hθT t ht], cut _ fun t ht => by simp [hψT t ht]] at hw
  have hθi : IntegrableOn θ (Ioo 0 T) := (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have e3 : ∫ t in Ioo 0 T, ψ t * g t = -∫ s in Ioo 0 T, θ s * ∫ t in Ioo 0 s, g t := by
    rw [← f1_swap (hg T hT) hθi, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t T)
    have h2 : ∫ s in t..T, θ s = ∫ s in Ioo t T, θ s := by
      rw [intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]
    have h3 : ψ t = -∫ s in Ioo t T, θ s := by
      simp only [hψ]
      linarith
    change ψ t * g t = -((∫ s in Ioo t T, θ s) * g t)
    rw [h3, neg_mul]
  rw [e3] at hw
  have hbd : ∃ C, ∀ t, ‖θ t‖ ≤ C := hc.bounded_above_of_compact_support hθc
  obtain ⟨C, hC⟩ := hbd
  have i1 : IntegrableOn (fun t => θ t * q t) (Ioo 0 T) :=
    (hq T hT).bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hC)
  have i2 : IntegrableOn (fun t => θ t * ∫ s in Ioo 0 t, g s) (Ioo 0 T) :=
    (f1_prim_integrable (hg T hT)).bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hC)
  have e4 : ∫ t, θ t • (q t - ∫ s in Ioo 0 t, g s) =
      ∫ t in Ioo 0 T, θ t • (q t - ∫ s in Ioo 0 t, g s) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have : θ t = 0 := by
      rcases le_or_gt t 0 with h0 | h0
      · exact hθ0 t h0
      · exact hθT t (not_lt.1 fun h' => ht ⟨h0, h'⟩)
    simp [this]
  rw [e4]
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub i1 i2]
  linarith

/-- Cauchy–Schwarz for the pairing with an `L²` field. -/
private theorem f1_cs {N : ℕ} {Ω : Set (E N)} {R φ : E N → ℝ} {F Dφ : Fin N → E N → ℝ}
    (hR : MemLp R 2 (volume.restrict Ω)) (hF : ∀ i, MemLp (F i) 2 (volume.restrict Ω))
    (hφ : MemLp φ 2 (volume.restrict Ω)) (hDφ : ∀ i, MemLp (Dφ i) 2 (volume.restrict Ω)) :
    |-(∫ x in Ω, ∑ i, F i x * Dφ i x) + ∫ x in Ω, R x * φ x| ≤
      Real.sqrt ((∫ x in Ω, R x ^ 2) + ∑ i, ∫ x in Ω, F i x ^ 2) * Real.sqrt (h1sq Ω φ Dφ) := by
  set S := (∫ x in Ω, R x ^ 2) + ∑ i, ∫ x in Ω, F i x ^ 2 with hS
  set G := -(∫ x in Ω, ∑ i, F i x * Dφ i x) + ∫ x in Ω, R x * φ x with hG
  have hS0 : 0 ≤ S := add_nonneg (integral_nonneg fun x => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
  have sq2 : ∀ {f g : E N → ℝ}, MemLp f 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ x in Ω, f x ^ 2) + 2 * s * (∫ x in Ω, f x * g x) +
        ∫ x in Ω, g x ^ 2 := by
    intro f g hf hg s
    have h1 : ∫ x in Ω, (s * f x + g x) ^ 2 = s ^ 2 * (∫ x in Ω, f x ^ 2) +
        2 * s * (∫ x in Ω, f x * g x) + ∫ x in Ω, g x ^ 2 := by
      have e : ∀ x, (s * f x + g x) ^ 2 = s ^ 2 * f x ^ 2 + 2 * s * (f x * g x) + g x ^ 2 := by
        intro x; ring
      simp only [e]
      have a1 := hf.integrable_sq.const_mul (s ^ 2)
      have a2 := (hf.integrable_mul hg).const_mul (2 * s)
      have a3 := hg.integrable_sq
      rw [integral_add (by exact a1.add a2) a3, integral_add a1 (by exact a2),
        integral_const_mul, integral_const_mul]
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have hsum : ∫ x in Ω, ∑ i, F i x * Dφ i x = ∑ i, ∫ x in Ω, F i x * Dφ i x :=
    integral_finsetSum _ fun i _ => (hF i).integrable_mul (hDφ i)
  have hdisc : ∀ s : ℝ, 0 ≤ S * (s * s) + (2 * G) * s + h1sq Ω φ Dφ := by
    intro s
    have h0 := sq2 hR hφ s
    have h1 : 0 ≤ ∑ i, (s ^ 2 * (∫ x in Ω, F i x ^ 2) + 2 * (-s) * (∫ x in Ω, F i x * Dφ i x) +
        ∫ x in Ω, Dφ i x ^ 2) := Finset.sum_nonneg fun i _ => by
      have := sq2 (hF i) (hDφ i) (-s)
      simpa using this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    rw [hS, hG, h1sq, hsum]
    nlinarith
  have hd := discrim_le_zero hdisc
  unfold discrim at hd
  rw [← Real.sqrt_mul hS0]
  refine Real.abs_le_sqrt ?_
  nlinarith

/-- The integrated form of the equations, with one null set of times for all test functions. -/
private theorem integrated_identity {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    (_hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : LimitSol p Ω fc fm fh J u0 e De u Du) :
    ∃ M : ℝ → ℝ, (∀ t, 0 ≤ M t) ∧ (∀ T > 0, MemLp M 2 (volume.restrict (Ioo (0 : ℝ) T))) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k φ Dφ, IsH1 Ω φ Dφ →
        |gpair p Ω fc fm fh J u Du k t φ Dφ| ≤ M t * Real.sqrt (h1sq Ω φ Dφ)) ∧
      (∀ k φ Dφ, IsH1 Ω φ Dφ → ∀ T > 0,
        IntegrableOn (fun t => gpair p Ω fc fm fh J u Du k t φ Dφ) (Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k φ Dφ, IsH1 Ω φ Dφ →
        ∫ x in Ω, (u k t x - u0 k x) * φ x =
          ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ Dφ := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hsT : ∀ T : ℝ, ∀ᵐ q ∂(QT Ω T), (u 0 q.1 q.2, u 1 q.1 q.2, u 2 q.1 q.2) ∈ closedState := by
    intro T
    refine ae_mono ?_ h.state
    rw [QT, Qinf, Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Ioo_subset_Ioi_self le_rfl) le_rfl
  have hF : ∀ T > 0, ∀ k i, MemLp (fun q : ℝ × E N => FluxAt p J u Du k q.1 i q.2) 2 (QT Ω T) :=
    fun T hT k i => flux_memLp p hK k (hsT T) (h.mem T hT 0).1.aestronglyMeasurable
      (h.mem T hT 1).1.aestronglyMeasurable (h.mem T hT 2).1.aestronglyMeasurable
      ((h.mem T hT 0).2 i) ((h.mem T hT 1).2 i) ((h.mem T hT 2).2 i) (hJ.1 T hT i)
  have hR : ∀ T > 0, ∀ k, MemLp (fun q : ℝ × E N => ReacAt fc fm fh u k q.1 q.2) 2 (QT Ω T) :=
    fun T hT k => reac_memLp hf k (hsT T) (h.mem T hT 0).1.aestronglyMeasurable
      (h.mem T hT 1).1.aestronglyMeasurable (h.mem T hT 2).1
  have sF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k i,
      MemLp (FluxAt p J u Du k t i) 2 (volume.restrict Ω) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro i
    exact f1_slice (f := fun t => FluxAt p J u Du k t i) fun T hT => hF T hT k i
  have sR : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k,
      MemLp (ReacAt fc fm fh u k t) 2 (volume.restrict Ω) := by
    rw [ae_all_iff]; intro k
    exact f1_slice (f := fun t => ReacAt fc fm fh u k t) fun T hT => hR T hT k
  set A : Fin 3 → ℝ → ℝ := fun k t => (∫ x in Ω, ReacAt fc fm fh u k t x ^ 2) +
    ∑ i, ∫ x in Ω, FluxAt p J u Du k t i x ^ 2 with hA
  have hA0 : ∀ k t, 0 ≤ A k t := fun k t => add_nonneg (integral_nonneg fun x => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
  have hAi : ∀ T > 0, ∀ k, IntegrableOn (A k) (Ioo 0 T) := fun T hT k =>
    ((hR T hT k).integrable_sq.integral_prod_left).add
      (integrable_finsetSum _ fun i _ => (hF T hT k i).integrable_sq.integral_prod_left)
  set M : ℝ → ℝ := fun t => Real.sqrt (∑ k, A k t) with hM
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ),
      MemLp φ 2 (volume.restrict Ω) → (∀ i, MemLp (Dφ i) 2 (volume.restrict Ω)) →
        |gpair p Ω fc fm fh J u Du k t φ Dφ| ≤ M t * Real.sqrt (h1sq Ω φ Dφ) := by
    filter_upwards [sF, sR] with t h1 h2 k φ Dφ hφ hDφ
    refine (f1_cs (h2 k) (h1 k) hφ hDφ).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact Finset.single_le_sum (f := fun k => A k t) (fun k _ => hA0 k t) (Finset.mem_univ k)
  have hMm : ∀ T > 0, MemLp M 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    intro T hT
    have hs : IntegrableOn (fun t => ∑ k, A k t) (Ioo 0 T) :=
      integrable_finsetSum _ fun k _ => hAi T hT k
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable)).2 ?_
    refine hs.congr (Eventually.of_forall fun t => ?_)
    exact (Real.sq_sqrt (Finset.sum_nonneg fun k _ => hA0 k t)).symm
  have hsnd : ∀ T : ℝ, ∀ {f : E N → ℝ}, MemLp f 2 (volume.restrict Ω) →
      MemLp (fun q : ℝ × E N => f q.2) 2 (QT Ω T) := fun T f hf => hf.comp_snd _
  have hgi : ∀ k (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ), MemLp φ 2 (volume.restrict Ω) →
      (∀ i, MemLp (Dφ i) 2 (volume.restrict Ω)) → ∀ T > 0,
        IntegrableOn (fun t => gpair p Ω fc fm fh J u Du k t φ Dφ) (Ioo 0 T) := by
    intro k φ Dφ hφ hDφ T hT
    have i1 : Integrable (fun q : ℝ × E N => ∑ i, FluxAt p J u Du k q.1 i q.2 * Dφ i q.2)
        (QT Ω T) := integrable_finsetSum _ fun i _ => (hF T hT k i).integrable_mul (hsnd T (hDφ i))
    have i2 : Integrable (fun q : ℝ × E N => ReacAt fc fm fh u k q.1 q.2 * φ q.2) (QT Ω T) :=
      (hR T hT k).integrable_mul (hsnd T hφ)
    exact i1.integral_prod_left.neg.add i2.integral_prod_left
  have hqi : ∀ k (φ : E N → ℝ), MemLp φ 2 (volume.restrict Ω) → ∀ T > 0,
      IntegrableOn (fun t => ∫ x in Ω, (u k t x - u0 k x) * φ x) (Ioo 0 T) := by
    intro k φ hφ T hT
    have i1 : Integrable (fun q : ℝ × E N => (u k q.1 q.2 - u0 k q.2) * φ q.2) (QT Ω T) :=
      ((h.mem T hT k).1.sub (hsnd T (hu0 k))).integrable_mul (hsnd T hφ)
    exact i1.integral_prod_left
  have hfam : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i k,
      ∫ x in Ω, (u k t x - u0 k x) * e i x =
        ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s (e i) (De i) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro k
    exact f1_time (hqi k (e i) (he.1 i).1)
      (hgi k (e i) (De i) (he.1 i).1 fun j => ((he.1 i).2 j).1) (h.weak i k)
  refine ⟨M, fun t => Real.sqrt_nonneg _, hMm, ?_, ?_, ?_⟩
  · filter_upwards [hbound] with t ht k φ Dφ hφ
    exact ht k φ Dφ hφ.1 fun i => (hφ.2 i).1
  · intro k φ Dφ hφ T hT
    exact hgi k φ Dφ hφ.1 (fun i => (hφ.2 i).1) T hT
  · filter_upwards [hfam, h.h1, ae_restrict_mem measurableSet_Ioi] with t ht hut ht0 k φ Dφ hφ
    have ht0' : (0 : ℝ) < t := ht0
    have hMi : IntegrableOn M (Ioo 0 t) := (hMm t ht0').integrable (by norm_num)
    set v : E N → ℝ := fun x => u k t x - u0 k x with hv
    have hvm : MemLp v 2 (volume.restrict Ω) := (hut k).1.sub (hu0 k)
    set a : ℝ := Real.sqrt ((∫ x in Ω, v x ^ 2) + ∑ i : Fin N, ∫ x in Ω, (0 : ℝ) ^ 2) +
      ∫ s in Ioo (0 : ℝ) t, M s with ha
    have ha0 : 0 ≤ a := add_nonneg (Real.sqrt_nonneg _)
      (integral_nonneg fun s => Real.sqrt_nonneg _)
    set d : ℝ := (∫ x in Ω, v x * φ x) -
      ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ Dφ with hd
    have hdle : ∀ ε > 0, |d| ≤ a * Real.sqrt ε := by
      intro ε hε
      obtain ⟨m, hm⟩ := he.2 φ Dφ hφ ε hε
      have hem := he.1 m
      set φ' : E N → ℝ := fun x => φ x - e m x with hφ'
      set Dφ' : Fin N → E N → ℝ := fun i x => Dφ i x - De m i x with hDφ'
      have m1 : MemLp φ' 2 (volume.restrict Ω) := hφ.1.sub hem.1
      have m2 : ∀ i, MemLp (Dφ' i) 2 (volume.restrict Ω) := fun i =>
        (hφ.2 i).1.sub (hem.2 i).1
      have c1 : |∫ x in Ω, v x * φ' x| ≤
          Real.sqrt ((∫ x in Ω, v x ^ 2) + ∑ i : Fin N, ∫ x in Ω, (0 : ℝ) ^ 2) * Real.sqrt ε := by
        have := f1_cs (F := fun _ _ => 0) hvm (fun i => MemLp.zero') m1 m2
        simp only [zero_mul, Finset.sum_const_zero, integral_zero, neg_zero, zero_add] at this
        refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.le) (Real.sqrt_nonneg _))
      have hlin : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)),
          gpair p Ω fc fm fh J u Du k s φ Dφ - gpair p Ω fc fm fh J u Du k s (e m) (De m) =
            gpair p Ω fc fm fh J u Du k s φ' Dφ' := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self sF,
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self sR] with s h1 h2
        have j1 : ∀ {D : Fin N → E N → ℝ}, (∀ i, MemLp (D i) 2 (volume.restrict Ω)) →
            Integrable (fun x => ∑ i, FluxAt p J u Du k s i x * D i x) (volume.restrict Ω) :=
          fun hD => integrable_finsetSum _ fun i _ => (h1 k i).integrable_mul (hD i)
        have j2 : ∀ {f : E N → ℝ}, MemLp f 2 (volume.restrict Ω) →
            Integrable (fun x => ReacAt fc fm fh u k s x * f x) (volume.restrict Ω) :=
          fun hf => (h2 k).integrable_mul hf
        have k1 := integral_sub (j1 fun i => (hφ.2 i).1) (j1 fun i => (hem.2 i).1)
        have k2 := integral_sub (j2 hφ.1) (j2 hem.1)
        have k3 : ∫ x in Ω, ∑ i, FluxAt p J u Du k s i x * Dφ' i x =
            ∫ x in Ω, ((∑ i, FluxAt p J u Du k s i x * Dφ i x) -
              ∑ i, FluxAt p J u Du k s i x * De m i x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hDφ', mul_sub, Finset.sum_sub_distrib]
        have k4 : ∫ x in Ω, ReacAt fc fm fh u k s x * φ' x =
            ∫ x in Ω, (ReacAt fc fm fh u k s x * φ x - ReacAt fc fm fh u k s x * e m x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hφ', mul_sub]
        unfold gpair
        rw [k3, k4, k1, k2]
        ring
      have g1 := hgi k φ Dφ hφ.1 (fun i => (hφ.2 i).1) t ht0'
      have g2 := hgi k (e m) (De m) hem.1 (fun i => (hem.2 i).1) t ht0'
      have e1 : (∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ Dφ) -
          ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s (e m) (De m) =
          ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ' Dφ' := by
        rw [← integral_sub g1 g2]
        exact integral_congr_ae hlin
      have c2 : |∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ' Dφ'| ≤
          (∫ s in Ioo (0 : ℝ) t, M s) * Real.sqrt ε := by
        rw [← integral_mul_const, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hMi.mul_const _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hbound] with s hs
        rw [Real.norm_eq_abs]
        exact (hs k φ' Dφ' m1 m2).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.le) (Real.sqrt_nonneg _))
      have e2 : (∫ x in Ω, v x * φ x) - ∫ x in Ω, v x * e m x = ∫ x in Ω, v x * φ' x := by
        rw [← integral_sub (f := fun x => v x * φ x) (g := fun x => v x * e m x)
          (hvm.integrable_mul hφ.1) (hvm.integrable_mul hem.1)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hφ', mul_sub]
      have e3 : d = (∫ x in Ω, v x * φ' x) -
          ∫ s in Ioo (0 : ℝ) t, gpair p Ω fc fm fh J u Du k s φ' Dφ' := by
        have := ht m k
        rw [← e1, ← e2, hd]
        linarith
      rw [e3, ha, add_mul]
      exact (abs_sub _ _).trans (add_le_add c1 c2)
    have hlim : Tendsto (fun ε : ℝ => a * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => a * Real.sqrt ε) (𝓝 0) (𝓝 (a * Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).const_mul a
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hd0 : |d| ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hdle ε hε)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hd0)

end

/-! ### The initial trace -/

section

private theorem f2_deriv_le {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0)
    (h0 : f 0 = g 0) (h : ∀ d > 0, f d ≤ g d) : f' ≤ g' := by
  have h1 := hf.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ)
    (fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
  have h2 := hg.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ)
    (fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : (0 : ℝ) < d := hd
  simp only [slope_def_field, h0, sub_zero]
  have := h d hd'
  gcongr

private theorem f2_hasDerivAt_id_mul {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) :
    HasDerivAt (fun d => d * φ d) (φ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : d ≠ 0 := hd
  simp only [slope_def_field, zero_mul, sub_zero]
  field_simp

private theorem f2_ii {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private theorem f2_real {n P Q : ℝ → ℝ} (hn : LocallyIntegrable n volume)
    (hP : LocallyIntegrable P volume) (hQ : LocallyIntegrable Q volume) {S : Set ℝ}
    (hS : ∀ᵐ t, 0 < t → t ∈ S)
    (hst : ∀ s ∈ S, ∀ t ∈ S, 0 < s → s < t →
      |n t - n s| ≤ (∫ r in s..t, Q r) + (t - s) * ((P t + P s) / 2)) :
    ∃ S' : Set ℝ, (∀ᵐ t, t ∈ S') ∧ ∀ a ∈ S', ∀ b ∈ S', 0 < a → a < b →
      |n b - n a| ≤ (∫ r in a..b, Q r) + ∫ r in a..b, P r := by
  refine ⟨{x | ∀ c, HasDerivAt (fun x => ∫ t in c..x, n t) (n x) x},
    _root_.LocallyIntegrable.ae_hasDerivAt_integral hn, ?_⟩
  intro a ha b hb ha0 hab
  have hni := f2_ii hn
  have hPi := f2_ii hP
  have hQi := f2_ii hQ
  set K : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, Q r with hKdef
  have hKc : Continuous K := intervalIntegral.continuous_primitive hQi 0
  have hKi : ∀ a b, IntervalIntegrable K volume a b := fun a b => hKc.intervalIntegrable a b
  set R : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, P r with hRdef
  have hRc : Continuous R := intervalIntegral.continuous_primitive hPi 0
  have hshift : ∀ c : ℝ, HasDerivAt (fun d : ℝ => c + d) 1 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add c
  have hG1 : HasDerivAt (fun d => (∫ t in b..(b + d), n t) - ∫ t in a..(a + d), n t)
      (n b - n a) 0 := by
    have h1 : HasDerivAt (fun x => ∫ t in b..x, n t) (n b) (b + 0) := by simpa using hb b
    have h2 : HasDerivAt (fun x => ∫ t in a..x, n t) (n a) (a + 0) := by simpa using ha a
    have h4 := (h1.comp (0 : ℝ) (hshift b)).fun_sub (h2.comp (0 : ℝ) (hshift a))
    simpa only [Function.comp_def, mul_one] using h4
  have hKd : ∀ c x, HasDerivAt (fun x => ∫ t in c..x, K t) (K x) x := fun c x =>
    intervalIntegral.integral_hasDerivAt_right (hKi c x)
      (hKc.stronglyMeasurableAtFilter _ _) hKc.continuousAt
  have hφc : Continuous (fun d => ((R (b + d) - R (a + d)) + (R b - R a)) / 2) := by fun_prop
  have hG2 : HasDerivAt (fun d => ((∫ t in b..(b + d), K t) - ∫ t in a..(a + d), K t) +
      d * (((R (b + d) - R (a + d)) + (R b - R a)) / 2)) ((K b - K a) + (R b - R a)) 0 := by
    have h1 : HasDerivAt (fun x => ∫ t in b..x, K t) (K b) (b + 0) := by simpa using hKd b b
    have h2 : HasDerivAt (fun x => ∫ t in a..x, K t) (K a) (a + 0) := by simpa using hKd a a
    have h3 := f2_hasDerivAt_id_mul (hφc.continuousAt (x := 0))
    have h4 := ((h1.comp (0 : ℝ) (hshift b)).fun_sub (h2.comp (0 : ℝ) (hshift a))).fun_add h3
    simp only [Function.comp_def, mul_one, add_zero] at h4
    convert h4 using 1
    ring
  have key : ∀ d > 0, |(∫ t in b..(b + d), n t) - ∫ t in a..(a + d), n t| ≤
      ((∫ t in b..(b + d), K t) - ∫ t in a..(a + d), K t) +
      d * (((R (b + d) - R (a + d)) + (R b - R a)) / 2) := by
    intro d hd
    have shift : ∀ {f : ℝ → ℝ}, (∀ a b, IntervalIntegrable f volume a b) →
        (∫ t in a..b, (f (t + d) - f t)) =
          (∫ t in b..(b + d), f t) - ∫ t in a..(a + d), f t := by
      intro f hf
      have hfs : IntervalIntegrable (fun t => f (t + d)) volume a b := by
        simpa using (hf (a + d) (b + d)).comp_add_right d
      rw [intervalIntegral.integral_sub hfs (hf a b), intervalIntegral.integral_comp_add_right]
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hf a (a + d))
        (hf (a + d) (b + d))
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b (b + d))
      linarith
    have hsh : ∀ {f : ℝ → ℝ}, (∀ a b, IntervalIntegrable f volume a b) →
        IntervalIntegrable (fun t => f (t + d)) volume a b := by
      intro f hf
      simpa using (hf (a + d) (b + d)).comp_add_right d
    rw [← shift hni, ← shift hKi]
    have hRab : ∀ x y, ∫ t in x..y, P t = R y - R x := by
      intro x y
      have := intervalIntegral.integral_add_adjacent_intervals (hPi 0 x) (hPi x y)
      simp only [hRdef]; linarith
    have hPint : ∫ t in a..b, d * ((P (t + d) + P t) / 2) =
        d * (((R (b + d) - R (a + d)) + (R b - R a)) / 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_add (hsh hPi) (hPi a b),
        intervalIntegral.integral_comp_add_right, hRab, hRab]
    rw [← hPint, ← intervalIntegral.integral_add ((hsh hKi).sub (hKi a b))
      ((((hsh hPi).add (hPi a b)).div_const 2).const_mul d)]
    have hae : ∀ᵐ t, t ∈ Ioc a b → ‖n (t + d) - n t‖ ≤
        (K (t + d) - K t) + d * ((P (t + d) + P t) / 2) := by
      have hS2 : ∀ᵐ t, 0 < t + d → t + d ∈ S :=
        (measurePreserving_add_right volume d).quasiMeasurePreserving.ae hS
      filter_upwards [hS, hS2] with t h1 h2 ht
      have ht0 : 0 < t := ha0.trans ht.1
      have := hst t (h1 ht0) (t + d) (h2 (by linarith)) ht0 (by linarith)
      have hKK : ∫ r in t..(t + d), Q r = K (t + d) - K t := by
        have := intervalIntegral.integral_add_adjacent_intervals (hQi 0 t) (hQi t (t + d))
        simp only [hKdef]; linarith
      rw [hKK] at this
      simpa [Real.norm_eq_abs] using this
    have := intervalIntegral.norm_integral_le_of_norm_le hab.le hae
      (((hsh hKi).sub (hKi a b)).add ((((hsh hPi).add (hPi a b)).div_const 2).const_mul d))
    simpa [Real.norm_eq_abs] using this
  have hRab : ∫ t in a..b, P t = R b - R a := by
    have := intervalIntegral.integral_add_adjacent_intervals (hPi 0 a) (hPi a b)
    simp only [hRdef]; linarith
  have hKab : ∫ t in a..b, Q t = K b - K a := by
    have := intervalIntegral.integral_add_adjacent_intervals (hQi 0 a) (hQi a b)
    simp only [hKdef]; linarith
  rw [hRab, hKab, abs_le]
  constructor
  · have := f2_deriv_le hG1.neg hG2 (by simp) (fun d hd => (neg_le_abs _).trans (key d hd))
    linarith
  · exact f2_deriv_le hG1 hG2 (by simp) (fun d hd => (le_abs_self _).trans (key d hd))

private theorem f2_locInt {f : ℝ → ℝ} (hf : ∀ T > 0, IntegrableOn f (Ioo 0 T)) :
    LocallyIntegrable ((Ioi (0 : ℝ)).indicator f) volume := by
  intro x
  refine ⟨Iio (|x| + 1), Iio_mem_nhds (lt_of_le_of_lt (le_abs_self x) (lt_add_one _)), ?_⟩
  have h := hf (|x| + 1) (by positivity)
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  exact h

/-- Bound of the time integral of the right-hand side. -/
private theorem f2_pair {M G : ℝ → ℝ} {H a b : ℝ} (hH : 0 ≤ H)
    (hM : ∀ T > 0, IntegrableOn (fun t => M t ^ 2) (Ioo (0 : ℝ) T))
    (hG : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), |G t| ≤ M t * Real.sqrt H)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ r in a..b, G r| ≤ ((∫ r in a..b, (Ioi (0 : ℝ)).indicator (fun t => M t ^ 2) r) +
      (b - a) * H) / 2 := by
  have hi := f2_ii (f2_locInt hM) a b
  have hG' := (ae_restrict_iff' measurableSet_Ioi).1 hG
  have h1 : ∀ᵐ t, t ∈ Ioc a b → ‖G t‖ ≤
      ((Ioi (0 : ℝ)).indicator (fun t => M t ^ 2) t + H) / 2 := by
    filter_upwards [hG'] with t ht hta
    have ht0 : (0 : ℝ) < t := ha.trans_lt hta.1
    rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), Real.norm_eq_abs]
    refine (ht ht0).trans ?_
    nlinarith [sq_nonneg (M t - Real.sqrt H), Real.sq_sqrt hH]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le hab h1
    ((hi.add intervalIntegrable_const).div_const 2)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  simpa [Real.norm_eq_abs] using h2

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem f2_sq {u w : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    ∫ x, (u x - w x) ^ 2 ∂μ = (∫ x, u x ^ 2 ∂μ) - 2 * (∫ x, u x * w x ∂μ) + ∫ x, w x ^ 2 ∂μ := by
  have h1 := hu.integrable_sq
  have h2 := hw.integrable_sq
  have h3 : Integrable (fun x => u x * w x) μ := hu.integrable_mul hw
  have h4 : Integrable (fun x => u x ^ 2 - 2 * (u x * w x)) μ := h1.sub (h3.const_mul 2)
  rw [← integral_const_mul, ← integral_sub h1 (h3.const_mul 2), ← integral_add h4 h2]
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)

private theorem f2_sub_mul {u w z : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (hz : MemLp z 2 μ)
    :
    ∫ x, (u x - w x) * z x ∂μ = (∫ x, u x * z x ∂μ) - ∫ x, w x * z x ∂μ := by
  have h1 : Integrable (fun x => u x * z x) μ := hu.integrable_mul hz
  have h2 : Integrable (fun x => w x * z x) μ := hw.integrable_mul hz
  rw [← integral_sub h1 h2]
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)

private theorem f2_young {u w : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) {θ : ℝ} (hθ : 0 < θ) :
    |∫ x, u x * w x ∂μ| ≤ (θ * (∫ x, u x ^ 2 ∂μ) + (∫ x, w x ^ 2 ∂μ) / θ) / 2 := by
  have h1 := hu.integrable_sq
  have h2 := hw.integrable_sq
  have h := norm_integral_le_of_norm_le (f := fun x => u x * w x) (μ := μ)
    (((h1.const_mul θ).add (h2.div_const θ)).div_const 2) (.of_forall fun x => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      have e1 : (θ * u x ^ 2 + w x ^ 2 / θ) / 2 - u x * w x = (θ * u x - w x) ^ 2 / (2 * θ) := by
        field_simp; ring
      have e2 : (θ * u x ^ 2 + w x ^ 2 / θ) / 2 + u x * w x = (θ * u x + w x) ^ 2 / (2 * θ) := by
        field_simp; ring
      have p1 : 0 ≤ (θ * u x - w x) ^ 2 / (2 * θ) := by positivity
      have p2 : 0 ≤ (θ * u x + w x) ^ 2 / (2 * θ) := by positivity
      constructor <;> linarith)
  simp only [Pi.add_apply] at h
  rw [integral_div, integral_add (h1.const_mul θ) (h2.div_const θ), integral_const_mul,
    integral_div] at h
  simpa [Real.norm_eq_abs] using h

end

/-- The initial datum is attained in `L²(Ω)`. -/
private theorem initial_trace {N : ℕ} {Ω : Set (E N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {v0 : E N → ℝ} (hv0 : MemLp v0 2 (volume.restrict Ω)) {v : ℝ → E N → ℝ}
    {Dv : ℝ → Fin N → E N → ℝ}
    (hv : ∀ T > 0, MemLp (fun q : ℝ × E N => v q.1 q.2) 2 (QT Ω T) ∧
      ∀ i, MemLp (fun q : ℝ × E N => Dv q.1 i q.2) 2 (QT Ω T))
    (hh1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), IsH1 Ω (v t) (Dv t))
    {M : ℝ → ℝ} (hM0 : ∀ t, 0 ≤ M t)
    (hM : ∀ T > 0, MemLp M 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → (E N → ℝ) → (Fin N → E N → ℝ) → ℝ}
    (hg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ φ Dφ, IsH1 Ω φ Dφ →
      |g t φ Dφ| ≤ M t * Real.sqrt (h1sq Ω φ Dφ))
    (hgi : ∀ φ Dφ, IsH1 Ω φ Dφ → ∀ T > 0, IntegrableOn (fun t => g t φ Dφ) (Ioo 0 T))
    (hid : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ φ Dφ, IsH1 Ω φ Dφ →
      ∫ x in Ω, (v t x - v0 x) * φ x = ∫ s in Ioo (0 : ℝ) t, g s φ Dφ) :
    Tendsto (fun t => ∫ x in Ω, (v t x - v0 x) ^ 2)
      (ae (volume.restrict (Ioi (0 : ℝ))) ⊓ 𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    simpa using hΩb.measure_lt_top⟩
  have _ := hM0
  -- the three scalar functions of time
  set n₀ : ℝ → ℝ := fun t => ∫ x in Ω, v t x ^ 2 with hn₀
  set P₀ : ℝ → ℝ := fun t => h1sq Ω (v t) (Dv t) with hP₀
  have hP0 : ∀ t, 0 ≤ P₀ t := fun t => by
    simp only [hP₀, h1sq]
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
  have hn₀i : ∀ T > 0, IntegrableOn n₀ (Ioo 0 T) := fun T hT =>
    ((hv T hT).1.integrable_sq).integral_prod_left
  have hP₀i : ∀ T > 0, IntegrableOn P₀ (Ioo 0 T) := fun T hT => by
    refine Integrable.add (hn₀i T hT) (integrable_finsetSum _ fun i _ => ?_)
    exact (((hv T hT).2 i).integrable_sq).integral_prod_left
  have hQ₀i : ∀ T > 0, IntegrableOn (fun t => M t ^ 2) (Ioo 0 T) := fun T hT =>
    (hM T hT).integrable_sq
  set n : ℝ → ℝ := (Ioi (0 : ℝ)).indicator n₀ with hn
  set P : ℝ → ℝ := (Ioi (0 : ℝ)).indicator P₀ with hP
  set Q : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t => M t ^ 2) with hQ
  have hnl := f2_locInt hn₀i
  have hPl := f2_locInt hP₀i
  have hQl := f2_locInt hQ₀i
  have hPn : ∀ t, 0 ≤ P t := fun t => indicator_nonneg (fun _ _ => hP0 _) t
  have hQn : ∀ t, 0 ≤ Q t := fun t => indicator_nonneg (fun _ _ => sq_nonneg _) t
  have hne : ∀ t, 0 < t → n t = n₀ t := fun t ht =>
    indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht) _
  have hPe : ∀ t, 0 < t → P t = P₀ t := fun t ht =>
    indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht) _
  -- good times
  set G : Set ℝ := {t | IsH1 Ω (v t) (Dv t) ∧ ∀ φ Dφ, IsH1 Ω φ Dφ →
      ∫ x in Ω, (v t x - v0 x) * φ x = ∫ s in Ioo (0 : ℝ) t, g s φ Dφ} with hGdef
  have hG : ∀ᵐ t, 0 < t → t ∈ G := by
    have := (ae_restrict_iff' measurableSet_Ioi).1 (hh1.and hid)
    filter_upwards [this] with t ht ht0 using ht ht0
  have hid' : ∀ t ∈ G, 0 < t → ∀ φ Dφ, IsH1 Ω φ Dφ →
      ∫ x in Ω, (v t x - v0 x) * φ x = ∫ s in (0 : ℝ)..t, g s φ Dφ := by
    intro t ht ht0 φ Dφ hφ
    rw [ht.2 φ Dφ hφ, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
  have hsq0 : ∀ φ Dφ, 0 ≤ h1sq Ω φ Dφ := fun φ Dφ =>
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
  have hgφ : ∀ φ Dφ, IsH1 Ω φ Dφ → ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      |g t φ Dφ| ≤ M t * Real.sqrt (h1sq Ω φ Dφ) := fun φ Dφ hφ => by
    filter_upwards [hg] with t ht using ht φ Dφ hφ
  have hgii : ∀ φ Dφ, IsH1 Ω φ Dφ → ∀ a b, 0 < a → 0 < b →
      (∫ s in (0 : ℝ)..b, g s φ Dφ) - (∫ s in (0 : ℝ)..a, g s φ Dφ) =
        ∫ s in a..b, g s φ Dφ := by
    intro φ Dφ hφ a b ha hb
    have h1 : ∀ c, 0 < c → IntervalIntegrable (fun s => g s φ Dφ) volume 0 c := fun c hc => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hgi φ Dφ hφ c hc
    exact intervalIntegral.integral_interval_sub_left (h1 b hb) (h1 a ha)
  have hstar : ∀ s ∈ G, ∀ t ∈ G, 0 < s → s < t →
      |n t - n s| ≤ (∫ r in s..t, Q r) + (t - s) * ((P t + P s) / 2) := by
    intro s hs t ht hs0 hst
    have ht0 := hs0.trans hst
    rw [hne t ht0, hne s hs0, hPe t ht0, hPe s hs0]
    have hvt := ht.1.1
    have hvs := hs.1.1
    have test : ∀ φ Dφ, IsH1 Ω φ Dφ →
        |(∫ x in Ω, v t x * φ x) - ∫ x in Ω, v s x * φ x| ≤
          ((∫ r in s..t, Q r) + (t - s) * h1sq Ω φ Dφ) / 2 := by
      intro φ Dφ hφ
      have e1 := hid' t ht ht0 φ Dφ hφ
      have e2 := hid' s hs hs0 φ Dφ hφ
      rw [f2_sub_mul hvt hv0 hφ.1] at e1
      rw [f2_sub_mul hvs hv0 hφ.1] at e2
      have e3 : (∫ x in Ω, v t x * φ x) - ∫ x in Ω, v s x * φ x = ∫ r in s..t, g r φ Dφ := by
        rw [← hgii φ Dφ hφ s t hs0 ht0, ← e1, ← e2]; ring
      rw [e3]
      exact f2_pair (hsq0 _ _) hQ₀i (hgφ φ Dφ hφ) hs0.le hst.le
    have t1 := test _ _ ht.1
    have t2 := test _ _ hs.1
    have c : (∫ x in Ω, v s x * v t x) = ∫ x in Ω, v t x * v s x :=
      integral_congr_ae (.of_forall fun x => mul_comm _ _)
    have s1 : (∫ x in Ω, v t x * v t x) = n₀ t :=
      integral_congr_ae (.of_forall fun x => (sq _).symm)
    have s2 : (∫ x in Ω, v s x * v s x) = n₀ s :=
      integral_congr_ae (.of_forall fun x => (sq _).symm)
    rw [s1, c] at t1
    rw [s2] at t2
    have : n₀ t - n₀ s = (n₀ t - ∫ x in Ω, v t x * v s x) +
      ((∫ x in Ω, v t x * v s x) - n₀ s) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    simp only [hP₀]
    ring
  obtain ⟨S', hS', hinc⟩ := f2_real hnl hPl hQl hG hstar
  have hQi := f2_ii hQl
  have hPi := f2_ii hPl
  set r : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, Q s) + ∫ s in (0 : ℝ)..t, P s with hr
  have hrc : Continuous r := (intervalIntegral.continuous_primitive hQi 0).add
    (intervalIntegral.continuous_primitive hPi 0)
  have hr0 : r 0 = 0 := by simp [hr]
  have hQ0t : ∀ t, 0 ≤ t → 0 ≤ ∫ s in (0 : ℝ)..t, Q s := fun t ht =>
    intervalIntegral.integral_nonneg ht fun s _ => hQn s
  have hP0t : ∀ t, 0 ≤ t → 0 ≤ ∫ s in (0 : ℝ)..t, P s := fun t ht =>
    intervalIntegral.integral_nonneg ht fun s _ => hPn s
  have hinc' : ∀ a ∈ S', ∀ b ∈ S', 0 < a → a < b → |n b - n a| ≤ r b := by
    intro a ha b hb ha0 hab
    refine (hinc a ha b hb ha0 hab).trans ?_
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hQi 0 a) (hQi a b)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hPi 0 a) (hPi a b)
    have p1 := hQ0t a ha0.le
    have p2 := hP0t a ha0.le
    simp only [hr]
    linarith
  set L0 : ℝ := ∫ x in Ω, v0 x ^ 2 with hL0
  have hL00 : 0 ≤ L0 := integral_nonneg fun _ => sq_nonneg _
  set w : ℝ → ℝ := fun t => ∫ x in Ω, (v t x - v0 x) * v0 x with hw
  set Nn : ℝ → ℝ := fun t => ∫ x in Ω, (v t x - v0 x) ^ 2 with hNn
  have hNw : ∀ t ∈ G, 0 < t → Nn t = n t - 2 * w t - L0 := by
    intro t ht ht0
    simp only [hNn, hw]
    rw [f2_sq ht.1.1 hv0, f2_sub_mul ht.1.1 hv0 hv0, hne t ht0]
    have : (∫ x in Ω, v0 x * v0 x) = L0 := integral_congr_ae (.of_forall fun x => (sq _).symm)
    rw [this]; ring
  have hgood : ∀ᵐ t, 0 < t → t ∈ G ∧ t ∈ S' := by
    filter_upwards [hG, hS'] with t h1 h2 h0 using ⟨h1 h0, h2⟩
  have hbadnull : volume {t : ℝ | ¬ (0 < t → t ∈ G ∧ t ∈ S')} = 0 := hgood
  -- a good time where `s P(s)` is controlled
  have hpick : ∀ t > 0, ∃ s, 0 < s ∧ s < t ∧ s ∈ G ∧ s ∈ S' ∧ s * P s ≤ ∫ s in (0 : ℝ)..t, P s := by
    intro t ht
    have hPint : IntegrableOn P (Ioo 0 t) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      exact hPi 0 t
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
    have hne0 : volume.restrict (Ioo (0 : ℝ) t) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp [ht]
    have hnull : (volume.restrict (Ioo (0 : ℝ) t))
        ({s | ¬ (0 < s → s ∈ G ∧ s ∈ S')} ∪ (Ioo 0 t)ᶜ) = 0 := by
      refine measure_union_null (Measure.restrict_le_self.absolutelyContinuous hbadnull) ?_
      rw [Measure.restrict_apply measurableSet_Ioo.compl]
      simp
    obtain ⟨s, hs, hle⟩ := exists_notMem_null_le_average hne0 hPint hnull
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, mem_compl_iff] at hs
    obtain ⟨hsg, hst⟩ := hs
    refine ⟨s, hst.1, hst.2, (hsg hst.1).1, (hsg hst.1).2, ?_⟩
    rw [average_eq, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le ht.le, sub_zero,
      smul_eq_mul] at hle
    have e : ∫ s in (0 : ℝ)..t, P s = ∫ s in Ioo 0 t, P s := by
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    rw [e]
    have hI : 0 ≤ ∫ s in Ioo 0 t, P s := e ▸ hP0t t ht.le
    calc s * P s ≤ s * (t⁻¹ * ∫ s in Ioo 0 t, P s) := by gcongr; exact hst.1.le
      _ ≤ t * (t⁻¹ * ∫ s in Ioo 0 t, P s) := by gcongr; exact hst.2.le
      _ = ∫ s in Ioo 0 t, P s := by field_simp
  -- boundedness of `Nn` near `0`
  obtain ⟨t1, ht10, -, ht1G, ht1S, -⟩ := hpick 1 one_pos
  set K : ℝ := 2 * (n t1 + r t1) + 2 * L0 + 1 with hK
  have hn0 : ∀ t, 0 ≤ n t := fun t => indicator_nonneg
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) t
  have hNnK : ∀ t ∈ G, t ∈ S' → 0 < t → t < t1 → Nn t ≤ K := by
    intro t htG htS ht0 htt
    have h1 := (abs_le.1 (hinc' t htS t1 ht1S ht0 htt)).1
    have h2 := hNw t htG ht0
    have h3 := f2_young htG.1.1 hv0 one_pos
    have h4 : w t = (∫ x in Ω, v t x * v0 x) - L0 := by
      simp only [hw]
      rw [f2_sub_mul htG.1.1 hv0 hv0]
      congr 1
      exact integral_congr_ae (.of_forall fun x => (sq _).symm)
    have h5 := (abs_le.1 h3).1
    have h6 : (∫ x in Ω, v t x ^ 2) = n t := (hne t ht0).symm
    rw [h6] at h5
    have h7 : (∫ x in Ω, v0 x ^ 2) = L0 := rfl
    rw [h7] at h5
    rw [h2, h4, hK]
    have := hn0 t1
    linarith
  have hKpos : 0 < K := by
    have h1 := hn0 t1
    have h2 : 0 ≤ r t1 := add_nonneg (hQ0t _ ht10.le) (hP0t _ ht10.le)
    rw [hK]; linarith
  -- weak convergence
  have hwlim : ∀ ε > 0, ∃ d > 0, ∀ t ∈ G, t ∈ S' → 0 < t → t < d → |w t| ≤ ε := by
    intro ε hε
    set θ : ℝ := ε / K with hθ
    have hθ0 : 0 < θ := by positivity
    obtain ⟨φ, Dφ, hφ, hφε⟩ := dense_L2 hΩo hv0 (show 0 < θ * (ε / 2) by positivity)
    have hc : Continuous fun t => (r t + t * h1sq Ω φ Dφ) / 2 := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (r t + t * h1sq Ω φ Dφ) / 2 < ε / 4 := by
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      simp [hr0, hε]
    obtain ⟨d, hd, hdε⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min d t1, lt_min hd ht10, fun t htG htS ht0 htd => ?_⟩
    have htd1 := htd.trans_le (min_le_left _ _)
    have htd2 := htd.trans_le (min_le_right _ _)
    have hb1 : |∫ x in Ω, (v t x - v0 x) * φ x| ≤ (r t + t * h1sq Ω φ Dφ) / 2 := by
      rw [hid' t htG ht0 φ Dφ hφ]
      refine (f2_pair (hsq0 _ _) hQ₀i (hgφ φ Dφ hφ) le_rfl ht0.le).trans ?_
      have := hP0t t ht0.le
      simp only [hr, sub_zero]
      linarith
    have hvd : MemLp (fun x => v t x - v0 x) 2 (volume.restrict Ω) := htG.1.1.sub hv0
    have hb2 := f2_young hvd (hv0.sub hφ.1) hθ0
    have hsplit : w t = (∫ x in Ω, (v t x - v0 x) * φ x) +
        ∫ x in Ω, (v t x - v0 x) * (v0 - φ) x := by
      have i1 : Integrable (fun x => (v t x - v0 x) * φ x) (volume.restrict Ω) :=
        hvd.integrable_mul hφ.1
      have i2 : Integrable (fun x => (v t x - v0 x) * (v0 - φ) x) (volume.restrict Ω) :=
        hvd.integrable_mul (hv0.sub hφ.1)
      rw [← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have h3 := hNnK t htG htS ht0 htd2
    have h4 : θ * (∫ x in Ω, (v t x - v0 x) ^ 2) ≤ ε := by
      calc θ * (∫ x in Ω, (v t x - v0 x) ^ 2) ≤ θ * K := by gcongr
        _ = ε := by rw [hθ]; field_simp
    have h5 : (∫ x in Ω, (v0 - φ) x ^ 2) / θ ≤ ε / 2 := by
      rw [div_le_iff₀ hθ0]
      have : (∫ x in Ω, (v0 - φ) x ^ 2) = ∫ x in Ω, (v0 x - φ x) ^ 2 := rfl
      rw [this]
      linarith
    have h6 := hdε (show dist t 0 < d by simpa [abs_of_pos ht0] using htd1)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- conclusion
  have hfinal : ∀ ε > 0, ∃ d > 0, ∀ t ∈ G, t ∈ S' → 0 < t → t < d → Nn t < ε := by
    intro ε hε
    obtain ⟨d, hd, hdw⟩ := hwlim (ε / 8) (by positivity)
    obtain ⟨d', hd', hdr⟩ := Metric.eventually_nhds_iff.1
      (hrc.continuousAt.eventually_lt continuousAt_const
        (show r 0 < ε / 8 by rw [hr0]; positivity))
    refine ⟨min d d', lt_min hd hd', fun t htG htS ht0 htd => ?_⟩
    have htd1 := htd.trans_le (min_le_left _ _)
    have htd2 := htd.trans_le (min_le_right _ _)
    obtain ⟨s, hs0, hst, hsG, hsS, hsP⟩ := hpick t ht0
    have h1 := (abs_le.1 (hinc' s hsS t htS hs0 hst)).2
    have h2 := hdw t htG htS ht0 htd1
    have h3 := hdw s hsG hsS hs0 (hst.trans htd1)
    have h4 := hdr (show dist t 0 < d' by simpa [abs_of_pos ht0] using htd2)
    have h5 := hNw t htG ht0
    have h6 : n s = (∫ x in Ω, (v s x - v0 x) * v s x) + w s + L0 := by
      simp only [hw]
      rw [f2_sub_mul hsG.1.1 hv0 hv0, f2_sub_mul hsG.1.1 hv0 hsG.1.1, hne s hs0]
      have e1 : (∫ x in Ω, v0 x * v0 x) = L0 := integral_congr_ae (.of_forall fun x => (sq _).symm)
      have e2 : (∫ x in Ω, v s x * v s x) = n₀ s :=
        integral_congr_ae (.of_forall fun x => (sq _).symm)
      have e3 : (∫ x in Ω, v0 x * v s x) = ∫ x in Ω, v s x * v0 x :=
        integral_congr_ae (.of_forall fun x => mul_comm _ _)
      rw [e1, e2, e3]; ring
    have h7 : |∫ x in Ω, (v s x - v0 x) * v s x| ≤ r t := by
      rw [hid' s hsG hs0 _ _ hsG.1]
      refine (f2_pair (hsq0 _ _) hQ₀i (hgφ _ _ hsG.1) le_rfl hs0.le).trans ?_
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hQi 0 s) (hQi s t)
      have p1 : 0 ≤ ∫ x in s..t, Q x := intervalIntegral.integral_nonneg hst.le fun x _ => hQn x
      have p2 := hQ0t t ht0.le
      have p3 := hP0t t ht0.le
      have p4 : h1sq Ω (v s) (Dv s) = P s := (hPe s hs0).symm
      rw [p4]
      simp only [hr, sub_zero]
      linarith
    have h7' := (abs_le.1 h7).2
    have h2' := (abs_le.1 h2).1
    have h3' := (abs_le.1 h3).2
    rw [h5]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hdε⟩ := hfinal ε hε
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ G ∧ t ∈ S' := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hgood] with t ht ht0 using ht ht0
  have hnb : Ioo (0 : ℝ) d ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hd
  refine mem_inf_of_inter hae hnb ?_
  rintro t ⟨⟨htG, htS⟩, ht0, htd⟩
  have := hdε t htG htS ht0 htd
  have h0 : 0 ≤ Nn t := integral_nonneg fun _ => sq_nonneg _
  change dist (Nn t) 0 < ε
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0]

end

/-! ### The limit is a weak solution -/

section

/-- Integration by parts against a primitive. -/
private theorem f3_ibp {ψ g : ℝ → ℝ} {T : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψT : ψ T = 0)
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ t in (0 : ℝ)..T, deriv ψ t * (∫ s in (0 : ℝ)..t, g s) = -∫ t in (0 : ℝ)..T, ψ t * g t := by
  have h1 : AbsolutelyContinuousOnInterval ψ 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (hψ.of_le (by simp)).contDiffOn
  have h2 : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, g s) 0 T :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h3 := h1.integral_mul_deriv_eq_deriv_mul h2
  have h4 : ∫ t in (0 : ℝ)..T, ψ t * deriv (fun t => ∫ s in (0 : ℝ)..t, g s) t =
      ∫ t in (0 : ℝ)..T, ψ t * g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg] with t ht hta
    rw [(ht (uIoc_subset_uIcc hta) 0 (by simp)).deriv]
  rw [h4, hψT, intervalIntegral.integral_same] at h3
  linarith

private theorem f3_weak {ψ g q : ℝ → ℝ} {q0 : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hg : ∀ T > 0, IntegrableOn g (Ioo 0 T))
    (hq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t → q t = q0 + ∫ s in Ioo (0 : ℝ) t, g s) :
    -(∫ t in Ioi (0 : ℝ), deriv ψ t * q t) - ψ 0 * q0 = ∫ t in Ioi (0 : ℝ), ψ t * g t := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℝ)
  set T : ℝ := max R 1 with hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hout : ∀ t, T ≤ t → t ∉ tsupport ψ := fun t ht hh => by
    have := hR hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact absurd (lt_of_lt_of_le this ((le_max_left _ _).trans ht)) (not_lt.2 (le_abs_self t))
  have hψ0 : ∀ t, T ≤ t → ψ t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport (hout t ht)
  have hdψ0 : ∀ t, T ≤ t → deriv ψ t = 0 := fun t ht =>
    Function.notMem_support.1 fun hh => hout t ht (support_deriv_subset hh)
  have hgi : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hg T hT0
  have conv : ∀ F : ℝ → ℝ, (∀ t, T ≤ t → F t = 0) →
      ∫ t in Ioi (0 : ℝ), F t = ∫ t in (0 : ℝ)..T, F t := by
    intro F hF
    rw [intervalIntegral.integral_of_le hT0.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => hF t ?_
    by_contra hlt
    exact ht.2 ⟨ht.1, (not_le.1 hlt).le⟩
  rw [conv _ (fun t ht => by rw [hdψ0 t ht, zero_mul]),
    conv _ (fun t ht => by rw [hψ0 t ht, zero_mul])]
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have e1 : ∫ t in (0 : ℝ)..T, deriv ψ t * q t =
      ∫ t in (0 : ℝ)..T, (deriv ψ t * q0 + deriv ψ t * ∫ s in (0 : ℝ)..t, g s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hq' := (ae_restrict_iff' measurableSet_Ioi).1 hq
    filter_upwards [hq'] with t ht hta
    rw [uIoc_of_le hT0.le] at hta
    rw [ht hta.1 hta.1, intervalIntegral.integral_of_le hta.1.le, integral_Ioc_eq_integral_Ioo]
    ring
  have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, g s) (uIcc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT0.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hg T hT0)
  have i1 : IntervalIntegrable (fun t => deriv ψ t * q0) volume 0 T :=
    (hdc.mul continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => deriv ψ t * ∫ s in (0 : ℝ)..t, g s) volume 0 T :=
    (hdc.continuousOn.mul hprim).intervalIntegrable
  have e2 : ∫ t in (0 : ℝ)..T, deriv ψ t = - ψ 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub' ψ rfl
      (fun t _ => (hψ.differentiable (by simp)) t) hdc.continuousOn, hψ0 T le_rfl, zero_sub]
  rw [e1, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const, e2,
    f3_ibp hψ (hψ0 T le_rfl) hgi]
  ring

private theorem isDualWeakSolution_of_limitSol {N : ℕ} {p : Params} (hK : p.Ordered) {Ω : Set (E N)}
    (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {u0 : Fin 3 → E N → ℝ} (hu0 : ∀ k, MemLp (u0 k) 2 (volume.restrict Ω))
    {e : ℕ → E N → ℝ} {De : ℕ → Fin N → E N → ℝ} (he : DenseFam Ω e De)
    {u : Fin 3 → ℝ → E N → ℝ} {Du : Fin 3 → ℝ → Fin N → E N → ℝ}
    (h : LimitSol p Ω fc fm fh J u0 e De u Du) :
    IsDualWeakSolution p Ω fc fm fh J (u0 0) (u0 1) (u0 2) (u 0) (u 1) (u 2) (Du 0) (Du 1)
      (Du 2) := by
  obtain ⟨M, hM0, hM2, hMg, hgi, hid⟩ := integrated_identity hK hΩo hΩb hf hJ hu0 he h
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  have weak : ∀ k φ Dφ, IsH1 Ω φ Dφ → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      -(∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Ω, u k t x * φ x)) -
          ψ 0 * (∫ x in Ω, u0 k x * φ x) =
        ∫ t in Ioi (0 : ℝ), ψ t * gpair p Ω fc fm fh J u Du k t φ Dφ := by
    intro k φ Dφ hφ ψ hψ hc
    refine f3_weak hψ hc (fun T hT => hgi k φ Dφ hφ T hT) ?_
    filter_upwards [hid, h.h1] with t ht h1 ht0
    rw [← ht k φ Dφ hφ]
    have i1 : Integrable (fun x => (u k t x - u0 k x) * φ x) (volume.restrict Ω) :=
      ((h1 k).1.sub (hu0 k)).integrable_mul hφ.1
    have i2 : Integrable (fun x => u0 k x * φ x) (volume.restrict Ω) :=
      (hu0 k).integrable_mul hφ.1
    rw [← integral_add i2 i1]
    exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  refine ⟨⟨h.state, fun T hT => ⟨(h.mem T hT 0).1, (h.mem T hT 1).1, (h.mem T hT 2).1,
    fun i => ⟨(h.mem T hT 0).2 i, (h.mem T hT 1).2 i, (h.mem T hT 2).2 i⟩⟩, ?_, ?_⟩, ?_⟩
  · filter_upwards [h.h1] with t ht using ⟨ht 0, ht 1, ht 2⟩
  · intro φ Dφ hφ hDφ ψ hψ hc
    exact ⟨weak 0 φ Dφ ⟨hφ, hDφ⟩ ψ hψ hc, weak 1 φ Dφ ⟨hφ, hDφ⟩ ψ hψ hc,
      weak 2 φ Dφ ⟨hφ, hDφ⟩ ψ hψ hc⟩
  · intro k
    have e1 : (![u 0, u 1, u 2] : Fin 3 → ℝ → E N → ℝ) k = u k := by fin_cases k <;> rfl
    have e2 : (![u0 0, u0 1, u0 2] : Fin 3 → E N → ℝ) k = u0 k := by fin_cases k <;> rfl
    rw [e1, e2]
    constructor
    · intro T hT
      refine ⟨M, hM2 T hT, fun ψ hψ hc hs φ Dφ hφ hDφ => ?_⟩
      have hw := weak k φ Dφ ⟨hφ, hDφ⟩ ψ hψ hc
      have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hh => lt_irrefl _ (hs hh).1
      have hout : ∀ t ∈ Ioi (0 : ℝ) \ Ioo 0 T, t ∉ tsupport ψ := fun t ht hh => ht.2 (hs hh)
      rw [h0, zero_mul, sub_zero,
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
          (fun t ht => by
            rw [Function.notMem_support.1 (fun hh => hout t ht (support_deriv_subset hh)),
              zero_mul]),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
          (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (hout t ht), zero_mul])] at hw
      rw [← abs_neg, hw]
      have hMi : Integrable M (volume.restrict (Ioo (0 : ℝ) T)) :=
        (hM2 T hT).integrable (by norm_num)
      obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hψ.continuous
      have hi : Integrable (fun t => |ψ t| * M t *
          Real.sqrt ((∫ x in Ω, φ x ^ 2) + ∑ i, ∫ x in Ω, Dφ i x ^ 2))
          (volume.restrict (Ioo (0 : ℝ) T)) := by
        refine Integrable.mul_const ?_ _
        exact hMi.bdd_mul (c := B) hψ.continuous.abs.aestronglyMeasurable
          (.of_forall fun t => by simpa using hB t)
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi ?_
      have hsub : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ k φ Dφ, IsH1 Ω φ Dφ →
          |gpair p Ω fc fm fh J u Du k t φ Dφ| ≤ M t * Real.sqrt (h1sq Ω φ Dφ) :=
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hMg
      filter_upwards [hsub] with t ht
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht k φ Dφ ⟨hφ, hDφ⟩) (abs_nonneg _)
    · refine initial_trace hΩo hΩb (hu0 k) (Dv := Du k) (fun T hT => h.mem T hT k) ?_ hM0 hM2
        (g := fun t φ Dφ => gpair p Ω fc fm fh J u Du k t φ Dφ) ?_ (hgi k) ?_
      · filter_upwards [h.h1] with t ht using ht k
      · filter_upwards [hMg] with t ht using ht k
      · filter_upwards [hid] with t ht using ht k

end

/-- **Global weak solutions of the multiphase glioma–acidity model for ordered drag.** Let the
model parameters `p` satisfy `K_cm ≤ K_cn ≤ K_mn` (`Params.Ordered`) and the positivity conditions
(4.3)–(4.4) (`Params.PositivityConditions`). Let `Ω ⊆ ℝⁿ` be open, connected and bounded, with
Lipschitz boundary: for every boundary point `x` of `Ω` there are `r > 0`, a unit vector `e` and a
Lipschitz function `γ : ℝⁿ → ℝ` with `Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, e⟫ < γ(y - ⟪y, e⟫ e)}`. Let
the reaction terms `f_c, f_m, f_h` be Lipschitz on the closed state set with the sign conditions of
`ReactionHypotheses`, let the total flux `J_sum` lie in `L²((0, T) × Ω)` for every `T > 0` and be
divergence-free with zero normal component in the weak sense (`TotalFluxAdmissible`), and let
`(u_c0, u_m0, h_0)` satisfy `u_c0, u_m0 ∈ L^∞(Ω)`, `h_0 ∈ L²(Ω)` with values in the closed state
set almost everywhere (`IsInitialDatum`). Then there are `u_c, u_m, h` and spatial gradient
witnesses `Du_c, Du_m, Dh` forming a global weak solution of the no-flux problem with these data,
with values in the closed state set, whose time derivatives lie in `L²_loc([0, ∞); H¹(Ω)′)` and
whose initial data are taken in `L²(Ω)` (`IsDualWeakSolution`).

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3 with conditions (4.3)–(4.4) and (4.12a)–(4.12c)
and solution notion (4.13)–(4.14), for the system (3.51a)–(3.51c), (3.11); the theorem takes any
total flux in $L^2_{\mathrm{loc}}([0, \infty); L^2(\Omega)^n)$ and does not assume (3.51d). -/
public theorem exists_isWeakSolution_of_ordered {N : ℕ} (p : Params) (hK : p.Ordered)
    (hpos : p.PositivityConditions) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩL : ∀ x ∈ frontier Ω, ∃ r > 0, ∃ e : E N, ‖e‖ = 1 ∧ ∃ (L : NNReal) (γ : E N → ℝ),
      LipschitzWith L γ ∧
        Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)})
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {uc0 um0 h0 : E N → ℝ} (hdata : IsInitialDatum Ω uc0 um0 h0) :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsDualWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh := by
  have _ := hΩc
  have _ := hΩL
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hΩb.measure_lt_top⟩
  obtain ⟨hc0, hm0, hh0, hs0⟩ := hdata
  have hu0 : ∀ k, MemLp ((![uc0, um0, h0] : Fin 3 → E N → ℝ) k) 2 (volume.restrict Ω) := by
    intro k
    fin_cases k
    · exact hc0.mono_exponent le_top
    · exact hm0.mono_exponent le_top
    · exact hh0
  obtain ⟨S⟩ := exists_entropy p hK hpos
  obtain ⟨e, De, he, hem, hDem⟩ := exists_denseFam hΩo hΩb
  obtain ⟨lam, un, Dun, happ⟩ := exists_approx S hK hΩo hΩb hf hJ hu0 hs0 he.1 hem hDem
  obtain ⟨φ, u, Du, hφ, hw⟩ := exists_weakConv hΩo hΩb happ
  obtain ⟨φ', hφ', hae⟩ := exists_ae_subseq hK hΩo hΩb hf hJ hu0 he (happ.subseq hφ) hw
  have hw' : WeakConv Ω (fun n => un (φ (φ' n))) (fun n => Dun (φ (φ' n))) u Du :=
    ⟨hw.mem, hw.h1, fun T hT k g hg => ⟨(hw.weak T hT k g hg).1.comp hφ'.tendsto_atTop,
      fun i => ((hw.weak T hT k g hg).2 i).comp hφ'.tendsto_atTop⟩⟩
  exact ⟨u 0, u 1, u 2, Du 0, Du 1, Du 2,
    isDualWeakSolution_of_limitSol hK hΩo hΩb hf hJ hu0 he
      (limitSol_of_conv hK hΩo hΩb hf hJ hu0 he.1 ((happ.subseq hφ).subseq hφ') hw' hae)⟩

end WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted

end
