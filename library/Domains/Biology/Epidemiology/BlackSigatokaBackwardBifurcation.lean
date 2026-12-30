/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Domains.Biology.Epidemiology.NextGenerationMatrix

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import MathlibExt.LinearAlgebra.Matrix.DotProductNorm
import Mathlib.Tactic

/-!
# Black Sigatoka reproduction number and backward bifurcation

The spectral radius of the next-generation matrix equals the closed-form reproduction number,
which is one at the critical transmission rate. Under the backward bifurcation hypotheses, the
disease-free equilibrium is locally asymptotically stable just below this rate and unstable just
above it. An unstable branch of endemic equilibria approaches it from below.
-/

@[expose] public section

namespace WantedExt.Biology.BlackSigatokaBackwardBifurcationWanted

open Filter Topology
open scoped Matrix

/-- Model parameters (source Tables 1–2): recruitment `Λ`, susceptible fraction `κ`,
resistance efficacy `δ`, base transmission `β₀`, latency `γ`, sanitation removal `ρ`,
conidia production `η`, ascospore production `α`, leaf decay `μ`, spore mortality `μP`,
spore dispersal rates `θ` (sexual) and `ψ` (asexual), mating rate `lam`, humidity `h`,
humidity half-saturation `Kh`, temperature `T`, optimal temperature `That` and
temperature tolerance `σT`. -/
structure Params where
  Λ : ℝ
  κ : ℝ
  δ : ℝ
  β₀ : ℝ
  γ : ℝ
  ρ : ℝ
  η : ℝ
  α : ℝ
  μ : ℝ
  μP : ℝ
  θ : ℝ
  ψ : ℝ
  lam : ℝ
  h : ℝ
  Kh : ℝ
  T : ℝ
  That : ℝ
  σT : ℝ

/-- Source-backed parameter hypotheses: positivity of the rates (Eqs. (2.1)–(2.3) and
Table 2), `κ` and `δ` fractions (Section 2.3), `σT ≠ 0` (i.e. `σ²_T > 0`, Eq. (2.1)),
`ρ ≥ 0` (allowing no sanitation), and the non-degeneracy `δκ + (1 - δ) > 0` making
`β₀*` well-defined. -/
structure ParamHyps (P : Params) : Prop where
  hΛ : 0 < P.Λ
  hκ0 : 0 ≤ P.κ
  hκ1 : P.κ ≤ 1
  hδ0 : 0 ≤ P.δ
  hδ1 : P.δ ≤ 1
  hnondeg : 0 < P.δ * P.κ + (1 - P.δ)
  hβ₀ : 0 < P.β₀
  hγ : 0 < P.γ
  hρ : 0 ≤ P.ρ
  hη : 0 < P.η
  hα : 0 < P.α
  hμ : 0 < P.μ
  hμP : 0 < P.μP
  hθ : 0 < P.θ
  hψ : 0 < P.ψ
  hlam : 0 < P.lam
  hh : 0 < P.h
  hKh : 0 < P.Kh
  hThat : 0 < P.That
  hσT : P.σT ≠ 0

/-- Climate factor `Π = (h/(h+K_h))·exp(-(T-T̂)²/(2σ_T²))`, Eq. (2.1). -/
noncomputable def climatePi (P : Params) : ℝ :=
  (P.h / (P.h + P.Kh)) * Real.exp (-(P.T - P.That) ^ 2 / (2 * P.σT ^ 2))

/-- Effective transmission rate `β = β₀·Π`, Eq. (2.1). -/
noncomputable def transRate (P : Params) (b₀ : ℝ) : ℝ :=
  b₀ * climatePi P

/-- Total leaf biomass `N = H + R + E + I` (source Section 2), on
`x = (H, R, E, I, A, S)`. -/
noncomputable def totalBio (x : Fin 6 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3

/-- Mating function `g(I) = λI/(1+λI)`, Eq. (2.3). -/
noncomputable def mateFun (P : Params) (I : ℝ) : ℝ :=
  P.lam * I / (1 + P.lam * I)

/-- The vector field `f(x, β₀)` of the system (2.4)–(2.5) on
`x = (H, R, E, I, A, S)`, with `β = β₀Π`, `N = H + R + E + I` and `Θ = θS + ψA/N`:
`Ḣ = κΛ − βΘH − μH`, `Ṙ = (1 − κ)Λ − (1 − δ)βΘR − μR`, `Ė = βΘ(H + (1 − δ)R) − (γ + μ)E`,
`İ = γE − (μ + ρ)I`, `Ȧ = ηI − (μP + ρ)A` and `Ṡ = α g(I) I − (μP + ρ)S`. -/
noncomputable def field (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) : Fin 6 → ℝ :=
  let β := transRate P b₀
  let Θ := P.θ * x 5 + P.ψ * x 4 / totalBio x
  ![P.κ * P.Λ - β * Θ * x 0 - P.μ * x 0,
    (1 - P.κ) * P.Λ - (1 - P.δ) * β * Θ * x 1 - P.μ * x 1,
    β * Θ * (x 0 + (1 - P.δ) * x 1) - (P.γ + P.μ) * x 2,
    P.γ * x 2 - (P.μ + P.ρ) * x 3,
    P.η * x 3 - (P.μP + P.ρ) * x 4,
    P.α * mateFun P (x 3) * x 3 - (P.μP + P.ρ) * x 5]

/-- Disease-free equilibrium `E⁰ = (κΛ/μ, (1-κ)Λ/μ, 0, 0, 0, 0)`, Eq. (3.1). -/
noncomputable def dfe (P : Params) : Fin 6 → ℝ :=
  ![P.κ * P.Λ / P.μ, (1 - P.κ) * P.Λ / P.μ, 0, 0, 0, 0]

/-- The infected coordinates `(E, I, A)` of `x = (H, R, E, I, A, S)`, at indices `2`, `3`
and `4` (source Section 3.2). -/
def infIdx : Fin 3 → Fin 6 := ![2, 3, 4]

/-- The new-infection terms `ℱ(x, β₀) = (βΘ(H + (1 − δ)R), 0, 0)` on the infected coordinates
`(E, I, A)`, with `β = β₀Π`, `N = H + R + E + I` and `Θ = θS + ψA/N` (source Section 3.2). -/
noncomputable def newInfections (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) : Fin 3 → ℝ :=
  ![transRate P b₀ * (P.θ * x 5 + P.ψ * x 4 / totalBio x) * (x 0 + (1 - P.δ) * x 1), 0, 0]

/-- The transition terms `𝒱ₖ(x, β₀) = ℱₖ(x, β₀) − f_{infIdx k}(x, β₀)` on the infected
coordinates `(E, I, A)`, so that `f = ℱ − 𝒱` there (source Section 3.2). -/
noncomputable def transitions (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) : Fin 3 → ℝ :=
  fun k => newInfections P x b₀ k - field P x b₀ (infIdx k)

/-- `F = (∂ℱₖ/∂x_{infIdx i})(E⁰, β₀)`, the Jacobian of the new-infection terms in the infected
coordinates at the disease-free equilibrium (source Section 3.2). -/
noncomputable def nextGenF (P : Params) (b₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k i =>
    deriv (fun t : ℝ => newInfections P (Function.update (dfe P) (infIdx i) t) b₀ k)
      (dfe P (infIdx i))

/-- `V = (∂𝒱ₖ/∂x_{infIdx i})(E⁰, β₀)`, the Jacobian of the transition terms in the infected
coordinates at the disease-free equilibrium (source Section 3.2). -/
noncomputable def nextGenV (P : Params) (b₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k i =>
    deriv (fun t : ℝ => transitions P (Function.update (dfe P) (infIdx i) t) b₀ k)
      (dfe P (infIdx i))

/-- The basic reproduction number `R₀ = ρ(F V⁻¹)` at base transmission rate `β₀`:
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0` of `nextGenF` and `nextGenV`. -/
noncomputable def r0Spec (P : Params) (b₀ : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (nextGenF P b₀) (nextGenV P b₀)

/-- Closed form of `R₀`, Eq. (3.3):
`βψηγ(δκ + (1 − δ)) / ((γ + μ)(μP + ρ)(μ + ρ))` at effective transmission rate `β`. -/
noncomputable def r0Closed (P : Params) (β : ℝ) : ℝ :=
  β * P.ψ * P.η * P.γ * (P.δ * P.κ + (1 - P.δ)) /
    ((P.γ + P.μ) * (P.μP + P.ρ) * (P.μ + P.ρ))

/-- Critical base transmission rate, Eq. (3.11):
`β₀* = (γ + μ)(μP + ρ)(μ + ρ) / (Πψηγ(δκ + (1 − δ)))`. -/
noncomputable def betaStar (P : Params) : ℝ :=
  (P.γ + P.μ) * (P.μP + P.ρ) * (P.μ + P.ρ) /
    (climatePi P * P.ψ * P.η * P.γ * (P.δ * P.κ + (1 - P.δ)))

/-- Critical mating rate, Eq. (3.10):
`λ^crit = β₀*Πμψ²η²((1 − δ) + δκ(2 + δ)) / (αθΛ²(μP + ρ)(δκ + (1 − δ)))`. -/
noncomputable def lambdaCrit (P : Params) : ℝ :=
  betaStar P * climatePi P * P.μ * P.ψ ^ 2 * P.η ^ 2 *
      ((1 - P.δ) + P.δ * P.κ * (2 + P.δ)) /
    (P.α * P.θ * P.Λ ^ 2 * (P.μP + P.ρ) * (P.δ * P.κ + (1 - P.δ)))

/-- Partial derivative `∂f/∂xⱼ` at `x`. -/
noncomputable def partialDeriv (f : (Fin 6 → ℝ) → ℝ) (j : Fin 6)
    (x : Fin 6 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x j t)) (x j)

/-- Second partial derivative `∂²f/∂xᵢ∂xⱼ` at `x`. -/
noncomputable def secondPartial (f : (Fin 6 → ℝ) → ℝ) (i j : Fin 6)
    (x : Fin 6 → ℝ) : ℝ :=
  deriv (fun s : ℝ => partialDeriv f j (Function.update x i s)) (x i)

/-- Mixed second partial derivative `∂²fₖ/∂xᵢ∂β₀` at `(x, β₀)`. -/
noncomputable def mixedPartialBeta (P : Params) (k i : Fin 6) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  deriv (fun s : ℝ => deriv (fun b : ℝ => field P (Function.update x i s) b k) b₀)
    (x i)

/-- Jacobian `𝒥(x, β₀)` with entries `∂fₖ/∂xᵢ`, Eq. (3.12) at `(E⁰, β₀*)`. -/
noncomputable def jacobian (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun k i => partialDeriv (fun y => field P y b₀ k) i x

/-- Center-manifold bifurcation coefficient (source Theorem 1):
`a = ∑_{k,i,j} v_k w_i w_j ∂²f_k/∂x_i∂x_j (x, β₀)`. -/
noncomputable def bifurcA (P : Params) (v w : Fin 6 → ℝ) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  ∑ k, ∑ i, ∑ j, v k * w i * w j * secondPartial (fun y => field P y b₀ k) i j x

/-- Center-manifold bifurcation coefficient (source Theorem 1):
`b = ∑_{k,i} v_k w_i ∂²f_k/∂x_i∂β₀ (x, β₀)`. -/
noncomputable def bifurcB (P : Params) (v w : Fin 6 → ℝ) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  ∑ k, ∑ i, v k * w i * mixedPartialBeta P k i x b₀

/-- The field vanishes at `e`, and every sufficiently close initial value admits a
solution on the entire forward half-line. No uniqueness assumption is bundled here. -/
def HasLocalForwardExistenceAtEquilibrium {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V → V) (e : V) : Prop :=
  F e = 0 ∧ ∃ r > 0, ∀ y, dist y e < r →
    ∃ x : ℝ → V, x 0 = y ∧ IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)

/-- An equilibrium `e` of `x' = F x` is Lyapunov stable if every initial value sufficiently
close to `e` admits a solution on `[0, ∞)` and for every `ε > 0` there is `δ > 0` such that
every solution `x` on `[0, ∞)` with `dist (x 0) e < δ` satisfies `dist (x t) e < ε` for all `t ≥ 0`. -/
def IsLyapunovStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) : Prop :=
  HasLocalForwardExistenceAtEquilibrium F e ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
      dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- An equilibrium `e` of `x' = F x` is locally attractive if every initial value sufficiently
close to `e` admits a solution on `[0, ∞)` and there is `δ > 0` such that every solution `x`
on `[0, ∞)` with `dist (x 0) e < δ` tends to `e` as `t → ∞`. -/
def IsLocallyAttractive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) : Prop :=
  HasLocalForwardExistenceAtEquilibrium F e ∧
    ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
      dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Local asymptotic stability: Lyapunov stable and locally attractive. -/
def IsLocallyAsymptoticallyStable {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V → V) (e : V) : Prop :=
  IsLyapunovStable F e ∧ IsLocallyAttractive F e

private theorem climatePi_pos {P : Params} (hP : ParamHyps P) : 0 < climatePi P :=
  mul_pos (div_pos hP.hh (add_pos hP.hh hP.hKh)) (Real.exp_pos _)

private theorem totalBio_dfe (P : Params) :
    totalBio (dfe P) = P.Λ / P.μ := by
  simp [totalBio, dfe]
  ring

private theorem r0Closed_betaStar {P : Params} (hP : ParamHyps P) :
    r0Closed P (transRate P (betaStar P)) = 1 := by
  unfold r0Closed transRate betaStar
  field_simp [(climatePi_pos hP).ne', hP.hψ.ne', hP.hη.ne', hP.hγ.ne', hP.hnondeg.ne',
    (add_pos hP.hγ hP.hμ).ne', (add_pos_of_pos_of_nonneg hP.hμP hP.hρ).ne',
    (add_pos_of_pos_of_nonneg hP.hμ hP.hρ).ne']

private theorem field_dfe {P : Params} (hP : ParamHyps P) (b : ℝ) :
    field P (dfe P) b = 0 := by
  ext i
  fin_cases i <;> simp [field, dfe, mateFun, mul_div_cancel₀ _ hP.hμ.ne']

private theorem nextGenF_eq {P : Params} (hP : ParamHyps P) (b : ℝ) :
    nextGenF P b =
      !![0, 0, transRate P b * P.ψ * (P.δ * P.κ + (1 - P.δ)); 0, 0, 0; 0, 0, 0] := by
  have hN : P.κ * P.Λ / P.μ + (1 - P.κ) * P.Λ / P.μ = P.Λ / P.μ := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenF, newInfections, dfe, infIdx, totalBio, Function.update, hN]
  field_simp [hP.hΛ.ne', hP.hμ.ne']
  ring

private theorem nextGenV_eq (P : Params) (b : ℝ) :
    nextGenV P b = !![P.γ + P.μ, 0, 0; -P.γ, P.μ + P.ρ, 0; 0, -P.η, P.μP + P.ρ] := by
  have h0 (x : Fin 6 → ℝ) : transitions P x b 0 = (P.γ + P.μ) * x 2 := by
    simp [transitions, infIdx, newInfections, field]
  have h1 (x : Fin 6 → ℝ) :
      transitions P x b 1 = (P.μ + P.ρ) * x 3 - P.γ * x 2 := by
    simp [transitions, infIdx, newInfections, field]
  have h2 (x : Fin 6 → ℝ) :
      transitions P x b 2 = (P.μP + P.ρ) * x 4 - P.η * x 3 := by
    simp [transitions, infIdx, newInfections, field]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenV, infIdx, dfe, h0, h1, h2, Function.update, ← neg_mul]

private theorem r0Spec_eq {P : Params} (hP : ParamHyps P) {b : ℝ} (hb : 0 ≤ b) :
    r0Spec P b = r0Closed P (transRate P b) := by
  let s := P.γ + P.μ
  let t := P.μ + P.ρ
  let u := P.μP + P.ρ
  let f := transRate P b * P.ψ * (P.δ * P.κ + (1 - P.δ))
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![s, 0, 0; -P.γ, t, 0; 0, -P.η, u]
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / s, 0, 0; P.γ / (s * t), 1 / t, 0; P.γ * P.η / (s * t * u), P.η / (t * u), 1 / u]
  have hs : 0 < s := add_pos hP.hγ hP.hμ
  have ht : 0 < t := add_pos_of_pos_of_nonneg hP.hμ hP.hρ
  have hu : 0 < u := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  have hWV : W * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs.ne', ht.ne', hu.ne'] <;> ring
  have hV : (nextGenV P b)⁻¹ = W := by
    rw [nextGenV_eq]
    exact Matrix.inv_eq_left_inv hWV
  let r := r0Closed P (transRate P b)
  let K : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(r : ℂ), (f * (P.η / (t * u)) : ℝ), (f * (1 / u) : ℝ); 0, 0, 0; 0, 0, 0]
  have hK : ((nextGenF P b * (nextGenV P b)⁻¹).map (algebraMap ℝ ℂ)) = K := by
    rw [nextGenF_eq hP, hV]
    change ((!![0, 0, f; 0, 0, 0; 0, 0, 0] * W).map (algebraMap ℝ ℂ)) = K
    have hr : f * (P.γ * P.η / (s * t * u)) = r := by
      unfold r r0Closed f s t u
      rw [show (P.γ + P.μ) * (P.μP + P.ρ) * (P.μ + P.ρ) =
          (P.γ + P.μ) * (P.μ + P.ρ) * (P.μP + P.ρ) by ring]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, W, hr]
  have htri : K.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [K]
  have hspec : spectrum ℂ K = {0, (r : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_of_isUpperTriangular K htri]
    simp [Polynomial.IsRoot, K, Fin.prod_univ_succ, mul_eq_zero, sub_eq_zero, or_comm]
  have hr : 0 ≤ r := by
    have := (climatePi_pos hP).le
    have := hP.hψ.le
    have := hP.hη.le
    have := hP.hγ.le
    have := hP.hnondeg.le
    change 0 ≤ transRate P b * P.ψ * P.η * P.γ * (P.δ * P.κ + (1 - P.δ)) / (s * u * t)
    unfold transRate
    positivity
  unfold r0Spec MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  rw [hK, spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr, r]

private noncomputable def effectiveHost (P : Params) (q : ℝ) : ℝ :=
  P.κ * P.Λ / (P.μ + q) + (1 - P.δ) * ((1 - P.κ) * P.Λ / (P.μ + (1 - P.δ) * q))

private noncomputable def infectedPerForce (P : Params) (q : ℝ) : ℝ :=
  (P.γ / ((P.γ + P.μ) * (P.μ + P.ρ))) * effectiveHost P q

private noncomputable def forcedState (P : Params) (q : ℝ) : Fin 6 → ℝ :=
  let I := q * infectedPerForce P q
  ![P.κ * P.Λ / (P.μ + q), (1 - P.κ) * P.Λ / (P.μ + (1 - P.δ) * q),
    q * effectiveHost P q / (P.γ + P.μ), I, P.η * I / (P.μP + P.ρ),
    P.α * mateFun P I * I / (P.μP + P.ρ)]

private noncomputable def force (P : Params) (x : Fin 6 → ℝ) : ℝ :=
  P.θ * x 5 + P.ψ * x 4 / totalBio x

private noncomputable def fieldWithForce (P : Params) (q : ℝ) (x : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  ![P.κ * P.Λ - q * x 0 - P.μ * x 0,
    (1 - P.κ) * P.Λ - (1 - P.δ) * q * x 1 - P.μ * x 1,
    q * (x 0 + (1 - P.δ) * x 1) - (P.γ + P.μ) * x 2,
    P.γ * x 2 - (P.μ + P.ρ) * x 3,
    P.η * x 3 - (P.μP + P.ρ) * x 4,
    P.α * mateFun P (x 3) * x 3 - (P.μP + P.ρ) * x 5]

private theorem field_eq_withForce (P : Params) (x : Fin 6 → ℝ) (b : ℝ) :
    field P x b = fieldWithForce P (transRate P b * force P x) x := by
  ext i
  fin_cases i <;> simp [field, fieldWithForce, force, mul_assoc]

private theorem zero_forcedState (P : Params) : forcedState P 0 = dfe P := by
  ext i
  fin_cases i <;> simp [forcedState, dfe]

private theorem effectiveHost_zero (P : Params) :
    effectiveHost P 0 = P.Λ / P.μ * (P.δ * P.κ + (1 - P.δ)) := by
  simp [effectiveHost]
  ring

private theorem forcedState_nonneg {P : Params} (hP : ParamHyps P) {q : ℝ} (hq : 0 ≤ q) :
    ∀ k, 0 ≤ forcedState P q k := by
  have := hP.hκ0
  have := sub_nonneg.mpr hP.hκ1
  have := sub_nonneg.mpr hP.hδ1
  have := hP.hμ
  have := hP.hΛ
  have := hP.hγ
  have := hP.hρ
  have := hP.hμP
  have := hP.hη
  have := hP.hα
  have := hP.hlam
  have hhost : 0 ≤ effectiveHost P q := by unfold effectiveHost; positivity
  have hinf : 0 ≤ infectedPerForce P q := by unfold infectedPerForce; positivity
  intro k
  fin_cases k <;> simp only [forcedState, mateFun, Matrix.cons_val, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> positivity

-- Removing the linear factor in the force gives a smooth scalar equation at zero.
private noncomputable def forcePerUnit (P : Params) (q : ℝ) : ℝ :=
  let J := infectedPerForce P q
  J / (P.μP + P.ρ) *
    (P.θ * P.α * (P.lam * (q * J) / (1 + P.lam * (q * J))) +
      P.ψ * P.η / totalBio (forcedState P q))

private theorem force_forcedState (P : Params) (q : ℝ) :
    force P (forcedState P q) = q * forcePerUnit P q := by
  simp [force, forcedState, mateFun, forcePerUnit]
  ring

private noncomputable def branchParameter (P : Params) (q : ℝ) : ℝ :=
  1 / (climatePi P * forcePerUnit P q)

private theorem branchParameter_zero {P : Params} (hP : ParamHyps P) :
    branchParameter P 0 = betaStar P := by
  have hp := climatePi_pos hP
  have hs := add_pos hP.hγ hP.hμ
  have ht := add_pos_of_pos_of_nonneg hP.hμ hP.hρ
  have hu := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  simp [branchParameter, forcePerUnit, infectedPerForce, zero_forcedState, totalBio_dfe P,
    effectiveHost_zero, betaStar]
  field_simp [hP.hΛ.ne', hP.hμ.ne', hp.ne', hs.ne', ht.ne', hu.ne', hP.hγ.ne',
    hP.hη.ne', hP.hψ.ne', hP.hnondeg.ne']

private theorem contDiffAt_forcedState {P : Params} (hP : ParamHyps P) {n : ℕ∞} :
    ContDiffAt ℝ n (forcedState P) 0 := by
  have hμ := hP.hμ.ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp only [forcedState, effectiveHost, infectedPerForce, mateFun,
    Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop (disch := simp [hμ])

private theorem contDiffAt_forcePerUnit {P : Params} (hP : ParamHyps P) {n : ℕ∞} :
    ContDiffAt ℝ n (forcePerUnit P) 0 := by
  have hμ := hP.hμ.ne'
  have hu := (add_pos_of_pos_of_nonneg hP.hμP hP.hρ).ne'
  have hx : ContDiffAt ℝ n (forcedState P) 0 := contDiffAt_forcedState hP
  have hN : totalBio (forcedState P 0) ≠ 0 := by
    rw [zero_forcedState, totalBio_dfe P]
    exact (div_pos hP.hΛ hP.hμ).ne'
  have hJ : ContDiffAt ℝ n (infectedPerForce P) 0 := by
    unfold infectedPerForce effectiveHost
    fun_prop (disch := simp [hμ])
  have hNdiff : ContDiffAt ℝ n (fun x => totalBio (forcedState P x)) 0 := by
    unfold totalBio
    fun_prop
  have hnum : ContDiffAt ℝ n (fun q => P.lam * (q * infectedPerForce P q)) 0 := by
    fun_prop
  have hmate := hnum.div ((contDiffAt_const (c := (1 : ℝ))).add hnum) (by simp)
  exact (hJ.div contDiffAt_const hu).mul
    ((contDiffAt_const.mul hmate).add (contDiffAt_const.div hNdiff hN))

private theorem forcePerUnit_zero_pos {P : Params} (hP : ParamHyps P) :
    0 < forcePerUnit P 0 := by
  rw [forcePerUnit]
  simp only [zero_mul, add_zero, mul_zero, zero_div, zero_add, zero_forcedState, totalBio_dfe P,
    infectedPerForce, effectiveHost_zero]
  have := hP.hnondeg
  have := hP.hγ
  have := hP.hμ
  have := hP.hρ
  have := hP.hμP
  have := hP.hΛ
  have := hP.hψ
  have := hP.hη
  positivity

private theorem deriv_forcePerUnit_pos {P : Params} (hP : ParamHyps P)
    (hlam : lambdaCrit P < P.lam) : 0 < deriv (forcePerUnit P) 0 := by
  let d := 1 - P.δ
  let w := P.δ * P.κ + d
  let u := P.κ + d ^ 2 * (1 - P.κ)
  let n := P.Λ / P.μ
  let c := P.γ / ((P.γ + P.μ) * (P.μ + P.ρ))
  let j := c * n * w
  let m := P.μP + P.ρ
  have hμ := hP.hμ
  have hΛ := hP.hΛ
  have hγ := hP.hγ
  have hρ := hP.hρ
  have hψ := hP.hψ
  have hη := hP.hη
  have hα := hP.hα
  have hθ := hP.hθ
  have hw : 0 < w := hP.hnondeg
  have hd : 0 ≤ d := sub_nonneg.mpr hP.hδ1
  have hs : 0 < P.γ + P.μ := by positivity
  have ht : 0 < P.μ + P.ρ := by positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := add_pos_of_pos_of_nonneg hP.hμP hρ
  have hj : 0 < j := mul_pos (mul_pos (div_pos hγ (mul_pos hs ht)) hn) hw
  have hJ0 : infectedPerForce P 0 = j := by rw [infectedPerForce, effectiveHost_zero]; ring
  have hH := (hasDerivAt_const (0 : ℝ) (P.κ * P.Λ)).div
    ((hasDerivAt_id (0 : ℝ)).const_add P.μ) (by simpa using hμ.ne')
  have hR := (hasDerivAt_const (0 : ℝ) ((1 - P.κ) * P.Λ)).div
    (((hasDerivAt_id (0 : ℝ)).const_mul d).const_add P.μ) (by simpa using hμ.ne')
  have hL : HasDerivAt (effectiveHost P) (-(n / P.μ) * u) 0 := by
    refine (hH.add (hR.const_mul d)).congr_deriv ?_
    simp only [id_eq, zero_mul, mul_zero, add_zero, mul_one, zero_sub]
    dsimp [u, n]
    ring
  have hJ : HasDerivAt (infectedPerForce P) (-(j * u / (P.μ * w))) 0 := by
    refine (hL.const_mul c).congr_deriv ?_
    unfold j
    field_simp [hw.ne', hμ.ne']
  have hI : HasDerivAt (fun q => q * infectedPerForce P q) j 0 := by
    have hprod : HasDerivAt (fun q => q * infectedPerForce P q) _ 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul hJ
    simpa [hJ0] using hprod
  have hE : HasDerivAt (fun q => q * effectiveHost P q / (P.γ + P.μ))
      (n * w / (P.γ + P.μ)) 0 := by
    simpa [effectiveHost_zero, n, w, d] using
      ((hasDerivAt_id' (0 : ℝ)).mul hL).div_const (P.γ + P.μ)
  have hN : HasDerivAt (fun q => totalBio (forcedState P q)) (-(P.ρ * j / P.μ)) 0 := by
    refine (((hH.add hR).add hE).add hI).congr_deriv ?_
    simp only [id_eq, zero_mul, mul_zero, add_zero, mul_one, zero_sub]
    dsimp [j, n, c, w, d]
    field_simp [hμ.ne', hs.ne', ht.ne']
    ring
  have hN0 : totalBio (forcedState P 0) = n := by rw [zero_forcedState, totalBio_dfe P]
  have hmate : HasDerivAt (fun q => P.lam * (q * infectedPerForce P q) /
      (1 + P.lam * (q * infectedPerForce P q))) (P.lam * j) 0 := by
    have h := hI.const_mul P.lam
    have hdif : HasDerivAt (fun q => P.lam * (q * infectedPerForce P q) /
        (1 + P.lam * (q * infectedPerForce P q))) _ 0 := h.div (h.const_add 1) (by simp)
    simpa using hdif
  have hsat := (hmate.const_mul (P.θ * P.α)).add
    ((hasDerivAt_const (0 : ℝ) (P.ψ * P.η)).div hN (by
      rw [hN0]
      exact hn.ne'))
  have hderiv : HasDerivAt (forcePerUnit P)
      (j / m * (P.θ * P.α * (P.lam * j) +
        P.ψ * P.η * (P.ρ * j / P.μ) / n ^ 2) -
       j * u / (P.μ * w) / m * (P.ψ * P.η / n)) 0 := by
    refine ((hJ.div_const m).mul hsat).congr_deriv ?_
    simp [hJ0, hN0]
    ring
  have hcrit : P.θ * P.α * j * lambdaCrit P =
      P.ψ * P.η * ((1 - P.δ) + P.δ * P.κ * (2 + P.δ)) / (P.μ * w * n) := by
    have hden : 0 < P.δ * P.κ + (1 - P.δ) := hP.hnondeg
    have hsp : 0 < P.μP + P.ρ := hm
    unfold lambdaCrit betaStar
    dsimp [j, c, n, w, d]
    field_simp [(climatePi_pos hP).ne', hμ.ne', hΛ.ne', hγ.ne', hψ.ne', hη.ne',
      hα.ne', hθ.ne', hden.ne', hs.ne', ht.ne', hsp.ne']
  have hcoef : u ≤ (1 - P.δ) + P.δ * P.κ * (2 + P.δ) := by
    dsimp [u, d]
    nlinarith [mul_nonneg hP.hδ0 hd, mul_nonneg (sq_nonneg P.δ) hP.hκ0]
  have hquot := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef
    (mul_pos hψ hη).le) (mul_pos (mul_pos hμ hw) hn).le
  have hstrict := (hquot.trans_eq hcrit.symm).trans_lt
    (mul_lt_mul_of_pos_left hlam (mul_pos (mul_pos hθ hα) hj))
  have hnon : 0 ≤ P.ψ * P.η * (P.ρ * j / P.μ) / n ^ 2 := by positivity
  rw [hderiv.deriv, sub_pos]
  calc
    _ = j / m * (P.ψ * P.η * u / (P.μ * w * n)) := by
        field_simp [hμ.ne', hw.ne', hn.ne', hm.ne']
    _ < j / m * (P.θ * P.α * (P.lam * j) +
          P.ψ * P.η * (P.ρ * j / P.μ) / n ^ 2) := by
        apply mul_lt_mul_of_pos_left _ (div_pos hj hm)
        linarith

open Matrix

private noncomputable def sporeSource (P : Params) (I : ℝ) : ℝ :=
  P.α * mateFun P I * I

private noncomputable def fixedForceJac (P : Params) (x : Fin 6 → ℝ) (q : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![-(P.μ + q), 0, 0, 0, 0, 0;
     0, -(P.μ + (1 - P.δ) * q), 0, 0, 0, 0;
     q, (1 - P.δ) * q, -(P.γ + P.μ), 0, 0, 0;
     0, 0, P.γ, -(P.μ + P.ρ), 0, 0;
     0, 0, 0, P.η, -(P.μP + P.ρ), 0;
     0, 0, 0, deriv (sporeSource P) (x 3), 0, -(P.μP + P.ρ)]

private noncomputable def forceSensitivity (P : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-x 0, -(1 - P.δ) * x 1, x 0 + (1 - P.δ) * x 1, 0, 0, 0]

private noncomputable def forceGradient (P : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let n := totalBio x
  let c := -(P.ψ * x 4) / n ^ 2
  ![c, c, c, c, P.ψ / n, P.θ]

private theorem contDiffAt_field (P : Params) (b : ℝ) {x : Fin 6 → ℝ}
    (hN : totalBio x ≠ 0) (hI : 1 + P.lam * x 3 ≠ 0) :
    ContDiffAt ℝ 1 (fun y => field P y b) x := by
  refine contDiffAt_pi.2 fun i => ?_
  have hNdiff : ContDiffAt ℝ 1 totalBio x := by unfold totalBio; fun_prop
  fin_cases i <;>
    simp only [field, mateFun, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> fun_prop (disch := assumption)

private theorem hasDerivAt_forceAlong (P : Params) {x : Fin 6 → ℝ} {y : ℝ → Fin 6 → ℝ}
    {r : ℝ} {v : Fin 6 → ℝ} (h : HasDerivAt y v r) (hy : y r = x) (hN : totalBio x ≠ 0) :
    HasDerivAt (fun t => force P (y t)) (forceGradient P x ⬝ᵥ v) r := by
  have hcoord := hasDerivAt_pi.1 h
  have hsum := (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
  have hd : HasDerivAt (fun t => force P (y t)) _ r :=
    (hcoord 5).const_mul P.θ |>.add (((hcoord 4).const_mul P.ψ).div hsum (by
      simpa [hy, totalBio] using hN))
  refine hd.congr_deriv ?_
  simp [hy, forceGradient, totalBio, dotProduct, Fin.sum_univ_succ]
  have hn : x 0 + x 1 + x 2 + x 3 ≠ 0 := hN
  field_simp [hn]
  ring

private theorem hasDerivAt_fieldWithForce (P : Params) {x : Fin 6 → ℝ}
    {y : ℝ → Fin 6 → ℝ} {a : ℝ → ℝ} {r q q' : ℝ} {v : Fin 6 → ℝ}
    (h : HasDerivAt y v r) (hy : y r = x) (ha : HasDerivAt a q' r) (haq : a r = q)
    (hI : 1 + P.lam * x 3 ≠ 0) :
    HasDerivAt (fun t => fieldWithForce P (a t) (y t))
      (fixedForceJac P x q *ᵥ v + q' • forceSensitivity P x) r := by
  have hcoord := hasDerivAt_pi.1 h
  have hsource : DifferentiableAt ℝ (sporeSource P) (x 3) := by
    unfold sporeSource mateFun
    fun_prop (disch := assumption)
  have hsource' : HasDerivAt (sporeSource P) (deriv (sporeSource P) (x 3)) (y r 3) := by
    rw [hy]
    exact hsource.hasDerivAt
  have hsp := hsource'.comp r (hcoord 3)
  have h0 := ((ha.mul (hcoord 0)).const_sub (P.κ * P.Λ)).sub ((hcoord 0).const_mul P.μ)
  have h1 := (((ha.const_mul (1 - P.δ)).mul (hcoord 1)).const_sub
    ((1 - P.κ) * P.Λ)).sub ((hcoord 1).const_mul P.μ)
  have h2 := (ha.mul ((hcoord 0).add ((hcoord 1).const_mul (1 - P.δ)))).sub
    ((hcoord 2).const_mul (P.γ + P.μ))
  have h3 := ((hcoord 2).const_mul P.γ).sub ((hcoord 3).const_mul (P.μ + P.ρ))
  have h4 := ((hcoord 3).const_mul P.η).sub ((hcoord 4).const_mul (P.μP + P.ρ))
  have h5 := hsp.sub ((hcoord 5).const_mul (P.μP + P.ρ))
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  all_goals
    first
    | apply h0.congr_deriv
    | apply h1.congr_deriv
    | apply h2.congr_deriv
    | apply h3.congr_deriv
    | apply h4.congr_deriv
    | apply h5.congr_deriv
  all_goals
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ, hy, haq]
    ring

private theorem jacobian_eq {P : Params} {x : Fin 6 → ℝ} {b : ℝ}
    (hN : totalBio x ≠ 0) (hI : 1 + P.lam * x 3 ≠ 0) :
    jacobian P x b = fixedForceJac P x (transRate P b * force P x) +
      vecMulVec (forceSensitivity P x) (transRate P b • forceGradient P x) := by
  ext i j
  let y := fun t : ℝ => Function.update x j t
  have hy : y (x j) = x := Function.update_eq_self _ _
  have hd : HasDerivAt y (Pi.single j (1 : ℝ)) (x j) := hasDerivAt_update x j (x j)
  have hg := (hasDerivAt_forceAlong P hd hy hN).const_mul (transRate P b)
  have hh := hasDerivAt_fieldWithForce P hd hy hg rfl hI
  have hc := (hasDerivAt_pi.1 hh i).deriv
  simp only [jacobian, Matrix.of_apply, partialDeriv, field_eq_withForce]
  rw [hc]
  simp [hy, dotProduct_single, vecMulVec_apply, mulVec_single]
  ring

private theorem hasFDerivAt_field {P : Params} {x : Fin 6 → ℝ} {b : ℝ}
    (hN : totalBio x ≠ 0) (hI : 1 + P.lam * x 3 ≠ 0) :
    HasFDerivAt (fun y => field P y b) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (jacobian P x b))) x := by
  have hf := (contDiffAt_field P b hN hI).differentiableAt one_ne_zero
  have hmat : LinearMap.toMatrix' (fderiv ℝ (fun y => field P y b) x).toLinearMap =
      jacobian P x b := by
    ext i j
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x j)
      (hasDerivAt_update x j (x j)) (Function.update_eq_self _ _).symm
    simpa [LinearMap.toMatrix'_apply, jacobian, partialDeriv] using
      ((hasDerivAt_pi.1 h i).deriv).symm
  rw [← hmat, Matrix.toLin'_toMatrix']
  have hclm : LinearMap.toContinuousLinearMap
      (fderiv ℝ (fun y => field P y b) x).toLinearMap = fderiv ℝ (fun y => field P y b) x := by
    ext v i
    rfl
  rw [hclm]
  exact hf.hasFDerivAt

private theorem diagonal_fixedForce_neg {P : Params} (hP : ParamHyps P) {q : ℝ}
    (hq : 0 ≤ q) (x : Fin 6 → ℝ) (i : Fin 6) : fixedForceJac P x q i i < 0 := by
  have := hP.hμ
  have := hP.hγ
  have := hP.hρ
  have := hP.hμP
  have := sub_nonneg.mpr hP.hδ1
  fin_cases i <;> simp [fixedForceJac] <;> linarith [mul_nonneg (sub_nonneg.mpr hP.hδ1) hq]

private theorem fixedForce_lower (P : Params) (x : Fin 6 → ℝ) (q : ℝ) :
    (fixedForceJac P x q).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> simp_all [fixedForceJac]

private theorem det_fixedForce_pos {P : Params} (hP : ParamHyps P) {q : ℝ}
    (hq : 0 ≤ q) (x : Fin 6 → ℝ) : 0 < (fixedForceJac P x q).det := by
  rw [Matrix.det_of_isLowerTriangular _ (fixedForce_lower P x q), Fin.prod_univ_succ]
  have h := diagonal_fixedForce_neg hP hq x
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue]
  exact mul_pos_of_neg_of_neg (h 0) (mul_neg_of_neg_of_pos (h 1)
    (mul_pos_of_neg_of_neg (h 2) (mul_neg_of_neg_of_pos (h 3)
      (mul_pos_of_neg_of_neg (h 4) (h 5)))))

private theorem r0Closed_ratio {P : Params} (hP : ParamHyps P) (b : ℝ) :
    r0Closed P (transRate P b) = b / betaStar P := by
  have hs := add_pos hP.hγ hP.hμ
  have ht := add_pos_of_pos_of_nonneg hP.hμ hP.hρ
  have hu := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  unfold r0Closed transRate betaStar
  field_simp [(climatePi_pos hP).ne', hP.hψ.ne', hP.hη.ne', hP.hγ.ne', hP.hnondeg.ne',
    hs.ne', ht.ne', hu.ne']

private theorem betaStar_pos {P : Params} (hP : ParamHyps P) : 0 < betaStar P := by
  unfold betaStar
  have := climatePi_pos hP
  have := hP.hγ
  have := hP.hψ
  have := hP.hη
  have := hP.hnondeg
  have := hP.hμ
  have := hP.hμP
  have := hP.hρ
  positivity

private theorem sporeSource_deriv_nonneg {P : Params} (hP : ParamHyps P) {z : ℝ}
    (hz : 0 ≤ z) : 0 ≤ deriv (sporeSource P) z := by
  have hl := hP.hlam
  have ha := hP.hα
  have hn : 0 < 1 + P.lam * z := by positivity
  have h1 := (hasDerivAt_id' z).const_mul P.lam
  have hd := ((h1.div (h1.const_add 1) (by simpa using hn.ne')).const_mul P.α).mul
    (hasDerivAt_id' z)
  have h : HasDerivAt (sporeSource P)
      (P.α * (P.lam / (1 + P.lam * z) ^ 2) * z +
        P.α * (P.lam * z / (1 + P.lam * z))) z := by
    refine hd.congr_deriv ?_
    simp only [mul_one, Pi.div_apply]
    field_simp [hn.ne']
    ring
  rw [h.deriv]
  positivity

private theorem sporeSource_deriv_zero (P : Params) : deriv (sporeSource P) 0 = 0 := by
  unfold sporeSource mateFun
  have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul P.lam
  have hd := ((h1.div (h1.const_add 1) (by simp)).const_mul P.α).mul
    (hasDerivAt_id' (0 : ℝ))
  exact (hd.congr_deriv (by simp)).deriv

private theorem dfe_jacobian_formula {P : Params} (hP : ParamHyps P) (b : ℝ) :
    jacobian P (dfe P) b =
      !![-P.μ, 0, 0, 0, -transRate P b * P.ψ * P.κ, -transRate P b * P.θ * dfe P 0;
         0, -P.μ, 0, 0, -transRate P b * P.ψ * (1 - P.δ) * (1 - P.κ),
           -transRate P b * P.θ * (1 - P.δ) * dfe P 1;
         0, 0, -(P.γ + P.μ), 0, transRate P b * P.ψ * (P.δ * P.κ + (1 - P.δ)),
           transRate P b * P.θ * effectiveHost P 0;
         0, 0, P.γ, -(P.μ + P.ρ), 0, 0;
         0, 0, 0, P.η, -(P.μP + P.ρ), 0;
         0, 0, 0, 0, 0, -(P.μP + P.ρ)] := by
  have hN : totalBio (dfe P) ≠ 0 := by
    rw [totalBio_dfe]
    exact (div_pos hP.hΛ hP.hμ).ne'
  rw [jacobian_eq hN (by simp [dfe])]
  have hf : force P (dfe P) = 0 := by simp [force, dfe]
  rw [hf, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [forceGradient, totalBio_dfe] <;>
    simp [fixedForceJac, forceSensitivity, dfe, effectiveHost,
      sporeSource_deriv_zero] <;> field_simp [hP.hΛ.ne', hP.hμ.ne'] <;> ring

private theorem dfe_hurwitz {P : Params} (hP : ParamHyps P) {b : ℝ}
    (hb : 0 ≤ b) (hr : r0Closed P (transRate P b) < 1) :
    (jacobian P (dfe P) b).IsHurwitz := by
  intro z hz
  by_contra! hzre
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  have hy0 : y ≠ 0 := hy.2
  have hvec : ((jacobian P (dfe P) b).map (algebraMap ℝ ℂ)) *ᵥ y = z • y :=
    (Module.End.mem_eigenspace_iff.mp hy.1)
  let a := P.γ + P.μ
  let c := P.μ + P.ρ
  let m := P.μP + P.ρ
  let k := transRate P b * P.ψ * (P.δ * P.κ + (1 - P.δ))
  have ha : 0 < a := add_pos hP.hγ hP.hμ
  have hc : 0 < c := add_pos_of_pos_of_nonneg hP.hμ hP.hρ
  have hm : 0 < m := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  have hnorm (r : ℝ) : r ≤ ‖z + (r : ℂ)‖ := by
    have hx := Complex.re_le_norm (z + r)
    rw [Complex.add_re, Complex.ofReal_re] at hx
    linarith
  have hne (r : ℝ) (hr : 0 < r) : z + (r : ℂ) ≠ 0 := by
    have := hnorm r
    intro heq
    rw [heq, norm_zero] at this
    exact hr.not_ge this
  have hrow (i : Fin 6) := congr_fun hvec i
  rw [dfe_jacobian_formula hP] at hrow
  have hS : y 5 = 0 := by
    by_contra h5
    have h : -(m : ℂ) = z := by
      simpa [m, mulVec, dotProduct, Fin.sum_univ_succ, h5] using hrow 5
    exact hne m hm (by rw [← h, neg_add_cancel])
  have hE : (z + (a : ℂ)) * y 2 = (k : ℂ) * y 4 := by
    have h := hrow 2
    simp [mulVec, dotProduct, Fin.sum_univ_succ, hS] at h
    dsimp [a, k]
    push_cast
    linear_combination -h
  have hI : (z + (c : ℂ)) * y 3 = (P.γ : ℂ) * y 2 := by
    have h := hrow 3
    simp [mulVec, dotProduct, Fin.sum_univ_succ] at h
    dsimp [c]
    push_cast
    linear_combination -h
  have hA : (z + (m : ℂ)) * y 4 = (P.η : ℂ) * y 3 := by
    have h := hrow 4
    simp [mulVec, dotProduct, Fin.sum_univ_succ] at h
    dsimp [m]
    push_cast
    linear_combination -h
  have hEne : y 2 ≠ 0 := by
    intro hzero
    have hI0 : y 3 = 0 := by
      simp only [hzero, mul_zero] at hI
      exact (mul_eq_zero.mp hI).resolve_left (hne _ hc)
    have hA0 : y 4 = 0 := by
      simp only [hI0, mul_zero] at hA
      exact (mul_eq_zero.mp hA).resolve_left (hne _ hm)
    have hclean (i : Fin 6) (hi : i = 0 ∨ i = 1) : y i = 0 := by
      have heq : (z + (P.μ : ℂ)) * y i = 0 := by
        rcases hi with h0 | h1
        · subst i
          have h := hrow 0
          simp [mulVec, dotProduct, Fin.sum_univ_succ, hS, hA0] at h
          linear_combination -h
        · subst i
          have h := hrow 1
          simp [mulVec, dotProduct, Fin.sum_univ_succ, hS, hA0] at h
          linear_combination -h
      exact (mul_eq_zero.mp heq).resolve_left (hne _ hP.hμ)
    apply hy0
    funext i
    fin_cases i
    · exact hclean 0 (Or.inl rfl)
    · exact hclean 1 (Or.inr rfl)
    · exact hzero
    · exact hI0
    · exact hA0
    · exact hS
  have heq : (z + (a : ℂ)) * (z + (c : ℂ)) * (z + (m : ℂ)) =
      (k : ℂ) * (P.η : ℂ) * (P.γ : ℂ) := by
    apply mul_right_cancel₀ hEne
    calc
      _ = (z + (c : ℂ)) * ((z + (m : ℂ)) * ((z + (a : ℂ)) * y 2)) := by ring
      _ = (k : ℂ) * (P.η : ℂ) * ((z + (c : ℂ)) * y 3) := by
        rw [hE]
        linear_combination ((z + (c : ℂ)) * k) * hA
      _ = _ := by rw [hI]; ring
  have hk : 0 ≤ k :=
    mul_nonneg (mul_nonneg (mul_nonneg hb (climatePi_pos hP).le) hP.hψ.le) hP.hnondeg.le
  have hsize := congrArg (fun w : ℂ => ‖w‖) heq
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk,
    Real.norm_of_nonneg hP.hη.le, Real.norm_of_nonneg hP.hγ.le] at hsize
  have hl : a * c * m ≤ k * P.η * P.γ := by
    rw [← hsize]
    gcongr <;> exact hnorm _
  have hlt : k * P.η * P.γ < a * c * m := by
    rw [mul_right_comm a c m]
    have hh := (div_lt_iff₀ (mul_pos (mul_pos ha hm) hc)).mp hr
    convert hh using 1 <;> dsimp [k, a, c, m, r0Closed] <;> ring
  exact (not_lt_of_ge hl) hlt

private theorem totalBio_field (P : Params) (x : Fin 6 → ℝ) (b : ℝ) :
    totalBio (field P x b) = P.Λ - P.μ * totalBio x - P.ρ * x 3 := by
  simp [totalBio, field]
  ring

open Set MathlibExt.Analysis.ODE in
private theorem exists_nonnegative_forward {P : Params} (hP : ParamHyps P) {b : ℝ}
    (hb : 0 ≤ b) {x₀ : Fin 6 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hN₀ : 0 < totalBio x₀) :
    ∃ x : ℝ → Fin 6 → ℝ, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (field P (x t) b) t := by
  let lo := min (totalBio x₀) (P.Λ / (P.μ + P.ρ))
  let hi := max (totalBio x₀) (P.Λ / P.μ)
  let m := P.μP + P.ρ
  let amax := max (x₀ 4) (P.η * hi / m)
  let smax := max (x₀ 5) (P.α * hi / m)
  let ev : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let N := ev 0 + ev 1 + ev 2 + ev 3
  let L : Fin 6 ⊕ Fin 4 → (Fin 6 → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun i => -ev i) (![N, -N, ev 4, ev 5])
  let c : Fin 6 ⊕ Fin 4 → ℝ := Sum.elim (fun _ => 0) ![hi, -lo, amax, smax]
  let K := polyhedron L c
  have hlo : 0 < lo :=
    lt_min hN₀ (div_pos hP.hΛ (add_pos_of_pos_of_nonneg hP.hμ hP.hρ))
  have hhi : 0 < hi := hN₀.trans_le (le_max_left _ _)
  have hm : 0 < m := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  have hav (x : Fin 6 → ℝ) :
      x ∈ K ↔ (∀ i, 0 ≤ x i) ∧ lo ≤ totalBio x ∧ totalBio x ≤ hi ∧
        x 4 ≤ amax ∧ x 5 ≤ smax := by
    change (∀ k, L k x ≤ c k) ↔ _
    constructor
    · intro h
      exact ⟨fun i => by simpa [L, c, ev] using h (.inl i),
        by
          have hlow := h (.inr 1)
          change -totalBio x ≤ -lo at hlow
          exact neg_le_neg_iff.mp hlow,
        by simpa [L, c, N, ev, totalBio] using h (.inr 0),
        by simpa [L, c, ev] using h (.inr 2), by simpa [L, c, ev] using h (.inr 3)⟩
    · rintro ⟨hn, hlo', hhi', ha', hs'⟩ (i | j)
      · simpa [L, c, ev] using hn i
      · fin_cases j
        · exact hhi'
        · exact neg_le_neg hlo'
        · exact ha'
        · exact hs'
  have hxK : x₀ ∈ K := (hav x₀).2
    ⟨hx₀, min_le_left .., le_max_left .., le_max_left .., le_max_left ..⟩
  have hbounded : Bornology.IsBounded K := by
    refine (Metric.isBounded_Icc (0 : Fin 6 → ℝ) (fun _ => max hi (max amax smax))).subset ?_
    intro x hx
    obtain ⟨hn, _, hN, hA, hS⟩ := (hav x).1 hx
    refine ⟨hn, fun i => ?_⟩
    have hleaf : ∀ j : Fin 6, j < 4 → x j ≤ hi := by
      intro j hj
      unfold totalBio at hN
      fin_cases j <;> simp_all <;> linarith [hn 0, hn 1, hn 2, hn 3]
    rcases lt_or_ge i 4 with hj | hj
    · exact (hleaf i hj).trans (le_max_left ..)
    · fin_cases i <;> simp_all
  have hsmooth : ContDiffOn ℝ 1 (fun x => field P x b) K := by
    intro x hx
    obtain ⟨hn, hN, -⟩ := (hav x).1 hx
    have hl := hP.hlam
    have hI := hn 3
    exact (contDiffAt_field P b (hlo.trans_le hN).ne' (by positivity)).contDiffWithinAt
  obtain ⟨M, hM⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero
    (convex_polyhedron L c)
    (Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron L c) hbounded)
  obtain ⟨g, hg, hfg⟩ := hM.extend_pi
  have hbound : ∀ x ∈ K, ∀ k, L k x = c k → L k (g x) ≤ 0 := by
    intro x hx k hk
    rw [← hfg hx]
    obtain ⟨hn, hNmin, hNmax, hA, hS⟩ := (hav x).1 hx
    have hN := hlo.trans_le hNmin
    have hH := hn 0
    have hR := hn 1
    have hE := hn 2
    have hI := hn 3
    have hAn := hn 4
    have hSn := hn 5
    have hIle : x 3 ≤ totalBio x := by unfold totalBio; linarith
    have hδ := sub_nonneg.mpr hP.hδ1
    have hκ0 := hP.hκ0
    have hκ1 := sub_nonneg.mpr hP.hκ1
    have hΛ := hP.hΛ
    have hγ := hP.hγ
    have hψ := hP.hψ
    have hθ := hP.hθ
    have hη := hP.hη
    have hα := hP.hα
    have hlam := hP.hlam
    have hrate : 0 ≤ transRate P b := mul_nonneg hb (climatePi_pos hP).le
    have hforce : 0 ≤ force P x := by unfold force; positivity
    have hmate0 : 0 ≤ mateFun P (x 3) := by unfold mateFun; positivity
    have hmate1 : mateFun P (x 3) ≤ 1 := by
      unfold mateFun
      rw [div_le_one (by positivity)]
      linarith
    rcases k with i | j
    · have heq : x i = 0 := by simpa [L, c, ev] using hk
      change -field P x b i ≤ 0
      rw [neg_nonpos, field_eq_withForce]
      fin_cases i <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq <;>
        simp only [fieldWithForce, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val, heq, mul_zero, sub_zero] <;> positivity
    · fin_cases j
      · change totalBio x = hi at hk
        change totalBio (field P x b) ≤ 0
        rw [totalBio_field, hk]
        have h := (div_le_iff₀ hP.hμ).mp (le_max_right (totalBio x₀) (P.Λ / P.μ))
        nlinarith [mul_nonneg hP.hρ hI]
      · change -totalBio x = -lo at hk
        have hxlo := neg_inj.mp hk
        change -totalBio (field P x b) ≤ 0
        rw [neg_nonpos, totalBio_field, hxlo]
        have h := (le_div_iff₀ (add_pos_of_pos_of_nonneg hP.hμ hP.hρ)).mp
          (min_le_right (totalBio x₀) (P.Λ / (P.μ + P.ρ)))
        change lo * (P.μ + P.ρ) ≤ P.Λ at h
        rw [hxlo] at hIle
        nlinarith [mul_le_mul_of_nonneg_left hIle hP.hρ]
      · change x 4 = amax at hk
        change field P x b 4 ≤ 0
        have h := (div_le_iff₀ hm).mp (le_max_right (x₀ 4) (P.η * hi / m))
        change amax * m ≥ P.η * hi at h
        simp only [field, Matrix.cons_val, Fin.isValue, hk, sub_nonpos]
        rw [mul_comm (P.μP + P.ρ)]
        exact (mul_le_mul_of_nonneg_left (hIle.trans hNmax) hη.le).trans h
      · change x 5 = smax at hk
        change field P x b 5 ≤ 0
        have h := (div_le_iff₀ hm).mp (le_max_right (x₀ 5) (P.α * hi / m))
        have hsource : P.α * mateFun P (x 3) * x 3 ≤ P.α * hi := by
          calc
            _ ≤ P.α * 1 * x 3 := by gcongr
            _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hIle.trans hNmax) hα.le
        change smax * m ≥ P.α * hi at h
        simp only [field, Matrix.cons_val, Fin.isValue, hk, sub_nonpos]
        rw [mul_comm (P.μP + P.ρ)]
        exact hsource.trans h
  obtain ⟨x, hinit, hx⟩ := exists_forward_solution_polyhedron
    hg.locallyLipschitz hbounded hbound 0 hxK
  refine ⟨x, hinit, fun t ht => ?_⟩
  exact (hx t ht).2.congr_deriv (hfg (hx t ht).1).symm

open Set in
private theorem exists_lyapunov_shift (J : Matrix (Fin 6) (Fin 6) ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ a ∈ Ioo 0 r, ∃ Q : Matrix (Fin 6) (Fin 6) ℝ,
      Qᵀ = Q ∧ (J - a • 1)ᵀ * Q + Q * (J - a • 1) = 1 := by
  let S := spectrum ℂ (J.map (algebraMap ℝ ℂ))
  let A := (S ×ˢ S).image (fun p => (p.1.re + p.2.re) / 2)
  have hs : S.Finite := Matrix.finite_spectrum _
  have hA : A.Finite := (hs.prod hs).image _
  obtain ⟨a, ha, ha'⟩ := ((Set.Ioo_infinite hr).sdiff hA).nonempty
  refine ⟨a, ha, Matrix.exists_transpose_mul_add_mul_eq ?_ Matrix.transpose_one⟩
  have hmap : (J - a • 1).map (algebraMap ℝ ℂ) =
      J.map (algebraMap ℝ ℂ) - algebraMap ℂ (Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
  intro p hp q hq hpq
  rw [hmap, ← spectrum.sub_singleton_eq, Set.mem_sub] at hp hq
  obtain ⟨u, hu, _, rfl, rfl⟩ := hp
  obtain ⟨v, hv, _, rfl, rfl⟩ := hq
  apply ha'
  refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
  have h := congrArg Complex.re hpq
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h
  dsimp
  linarith

private theorem sq_norm_le_dot (v : Fin 6 → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hi (i : Fin 6) : (v i) ^ 2 ≤ v ⬝ᵥ v := by
    rw [sq, dotProduct]
    exact Finset.single_le_sum (f := fun j => v j * v j)
      (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hn : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hi i)
  nlinarith [Real.sq_sqrt h, norm_nonneg v, Real.sqrt_nonneg (v ⬝ᵥ v)]

private theorem unstable_of_positive_direction {f : (Fin 6 → ℝ) → Fin 6 → ℝ}
    {e w : Fin 6 → ℝ} {J : Matrix (Fin 6) (Fin 6) ℝ} {r : ℝ}
    (he : f e = 0)
    (hf : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) e)
    (hr : 0 < r) (hw : w ≠ 0) (hwJ : J *ᵥ w = r • w)
    (hglobal : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : ℝ → Fin 6 → ℝ,
      x 0 = e + s • w ∧ ∀ t ≥ 0, HasDerivAt x (f (x t)) t) : ¬ IsLyapunovStable f e := by
  obtain ⟨a, ha, Q, hQ, hlyap⟩ := exists_lyapunov_shift J hr
  let B := J - a • 1
  let K := ‖LinearMap.toContinuousLinearMap (Matrix.toLin' Q)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hQnorm (v : Fin 6 → ℝ) : ‖Q *ᵥ v‖ ≤ K * ‖v‖ := by
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)).le_opNorm v
  have hform (v : Fin 6 → ℝ) : v ⬝ᵥ v = 2 * ((Q *ᵥ v) ⬝ᵥ (B *ᵥ v)) := by
    rw [← Matrix.dotProduct_transpose_mul_add_mul_mulVec hQ, hlyap, Matrix.one_mulVec]
  have hBw : B *ᵥ w = (r - a) • w := by
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hwJ, sub_smul]
  have hwpos : 0 < w ⬝ᵥ (Q *ᵥ w) := by
    have h := hform w
    rw [hBw, dotProduct_smul] at h
    change w ⬝ᵥ w = 2 * ((r - a) * ((Q *ᵥ w) ⬝ᵥ w)) at h
    rw [dotProduct_comm (Q *ᵥ w)] at h
    have hn := sq_norm_le_dot w
    have hw' := norm_pos_iff.mpr hw
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2.le) hneg]
  let d := 1 / (24 * (K + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨ε, hε, hrem⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.def hd)
  have hestimate (z : Fin 6 → ℝ) (hz : dist z e < ε) :
      ‖f z - J *ᵥ (z - e)‖ ≤ d * ‖z - e‖ := by
    simpa [he, Matrix.toLin'_apply] using hrem hz
  intro hstable
  obtain ⟨δ, hδ, htrap⟩ := hstable.2 ε hε
  have hs : Tendsto (fun s : ℝ => e + s • w) (𝓝[>] (0 : ℝ)) (𝓝 e) := by
    have h : Continuous (fun s : ℝ => e + s • w) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨⟨x, hx0, hx⟩, hsδ⟩, hs0⟩ :=
    ((hglobal.and (hs.eventually (Metric.ball_mem_nhds e hδ))).and self_mem_nhdsWithin).exists
  have hin : ∀ t ≥ 0, dist (x t) e < ε :=
    htrap x (fun t ht => (hx t ht).hasDerivWithinAt) (by simpa [hx0] using hsδ)
  let u : ℝ → Fin 6 → ℝ := fun t => x t - e
  let E : ℝ → ℝ := fun t => u t ⬝ᵥ (Q *ᵥ u t)
  have hE0 : 0 < E 0 := by
    dsimp [E, u]
    rw [hx0, add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    exact mul_pos hs0 (mul_pos hs0 hwpos)
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E
      (2 * ((Q *ᵥ u t) ⬝ᵥ f (x t))) t := by
    have hu := (hx t ht).sub_const e
    have hQu : HasDerivAt (fun v => Q *ᵥ u v) (Q *ᵥ f (x t)) t :=
      (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)).hasFDerivAt.comp_hasDerivAt t hu
    have huu := hasDerivAt_pi.1 hu
    have hQQ := hasDerivAt_pi.1 hQu
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (huu i).mul (hQQ i)
    refine hsum.congr_deriv ?_
    have hsym : u t ⬝ᵥ (Q *ᵥ f (x t)) = (Q *ᵥ u t) ⬝ᵥ f (x t) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
    simp only [Finset.sum_add_distrib]
    change f (x t) ⬝ᵥ (Q *ᵥ u t) + u t ⬝ᵥ (Q *ᵥ f (x t)) = _
    rw [dotProduct_comm (f (x t)), hsym]
    ring
  have hgrowth (t : ℝ) (ht : 0 ≤ t) :
      (2 * a) * E t ≤ 2 * ((Q *ᵥ u t) ⬝ᵥ f (x t)) := by
    let v := u t
    let R := f (x t) - J *ᵥ v
    have hR : ‖R‖ ≤ d * ‖v‖ := hestimate (x t) (hin t ht)
    have hsplit : f (x t) = B *ᵥ v + a • v + R := by
      simp [B, R, sub_mulVec, smul_mulVec]
    have hbound : |(Q *ᵥ v) ⬝ᵥ R| ≤ 6 * K * d * ‖v‖ ^ 2 := by
      calc
        _ ≤ 6 * ‖Q *ᵥ v‖ * ‖R‖ := by
          simpa using Matrix.abs_dotProduct_le_card_mul_norm_mul_norm (Q *ᵥ v) R
        _ ≤ 6 * (K * ‖v‖) * (d * ‖v‖) := by gcongr; exact hQnorm v
        _ = _ := by ring
    have hsmall : 2 * (6 * K * d) ≤ 1 := by
      dsimp [d]
      rw [mul_one_div, mul_div_assoc', div_le_one (by positivity)]
      linarith
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖v‖)
    have hv := sq_norm_le_dot v
    have hlow := (abs_le.mp hbound).1
    change (2 * a) * (v ⬝ᵥ (Q *ᵥ v)) ≤ 2 * ((Q *ᵥ v) ⬝ᵥ f (x t))
    rw [hsplit, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_comm (Q *ᵥ v) v]
    change 2 * a * (v ⬝ᵥ (Q *ᵥ v)) ≤
      2 * (((Q *ᵥ v) ⬝ᵥ (B *ᵥ v)) + a * (v ⬝ᵥ (Q *ᵥ v)) + (Q *ᵥ v) ⬝ᵥ R)
    nlinarith only [hform v, hsmall', hv, hlow]
  have hup (t : ℝ) (ht : 0 ≤ t) : E t ≤ 6 * K * ε ^ 2 := by
    have hv : ‖u t‖ ≤ ε := (by simpa [u, dist_eq_norm] using (hin t ht).le)
    calc
      E t ≤ |E t| := le_abs_self _
      _ ≤ 6 * ‖u t‖ * ‖Q *ᵥ u t‖ := by
        simpa [E] using Matrix.abs_dotProduct_le_card_mul_norm_mul_norm (u t) (Q *ᵥ u t)
      _ ≤ 6 * ε * (K * ε) := by
        gcongr
        exact (hQnorm _).trans (mul_le_mul_of_nonneg_left hv hK)
      _ = _ := by ring
  let T : ℝ := (6 * K * ε ^ 2 + 1) / ((2 * a) * E 0)
  have ha' : 0 < a := ha.1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlower := MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt hE hE0
    (fun t ht _ => hgrowth t ht) hT
  have hgrow := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * a * T)) hE0.le
  have hTeq := (div_mul_cancel₀ (6 * K * ε ^ 2 + 1) (by positivity : (2 * a) * E 0 ≠ 0))
  change T * ((2 * a) * E 0) = _ at hTeq
  linarith [(hgrow.trans hlower).trans (hup T hT), hTeq]

-- The field's Jacobian is a rank-one update of the Jacobian at fixed force.
private theorem feedback_det {P : Params} {q b : ℝ}
    (hx : HasDerivAt (forcedState P) (deriv (forcedState P) q) q)
    (hN : totalBio (forcedState P q) ≠ 0) (hI : 1 + P.lam * forcedState P q 3 ≠ 0)
    (hbq : transRate P b * force P (forcedState P q) = q)
    (hzero : (fun t => fieldWithForce P t (forcedState P t)) =ᶠ[𝓝 q] fun _ => 0) :
    (jacobian P (forcedState P q) b).det =
      (fixedForceJac P (forcedState P q) q).det *
        (1 - transRate P b * deriv (fun t => force P (forcedState P t)) q) := by
  let x := forcedState P q
  let v := deriv (forcedState P) q
  let B := fixedForceJac P x q
  let g := transRate P b • forceGradient P x
  have h := hasDerivAt_fieldWithForce P hx rfl (hasDerivAt_id' q) rfl hI
  have hB : B *ᵥ v = -forceSensitivity P x := by
    have heq := (h.congr_of_eventuallyEq hzero.symm).deriv
    simp only [deriv_const, one_smul] at heq
    exact eq_neg_of_add_eq_zero_left heq.symm
  have hg : g ⬝ᵥ v = transRate P b * deriv (fun t => force P (forcedState P t)) q := by
    rw [(hasDerivAt_forceAlong P hx rfl hN).deriv, smul_dotProduct]
    rfl
  rw [jacobian_eq hN hI, hbq, ← hg]
  change (B + vecMulVec (forceSensitivity P x) g).det = _
  have hfac : B + vecMulVec (forceSensitivity P x) g = B * (1 + vecMulVec (-v) g) := by
    rw [mul_add, mul_one, mul_vecMulVec, mulVec_neg, hB, neg_neg]
  rw [hfac, det_mul, vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct_neg, sub_eq_add_neg, B, x]

private theorem forced_equilibrium_regularity {P : Params} (hP : ParamHyps P) :
    ∀ᶠ q in 𝓝 (0 : ℝ),
      HasDerivAt (forcedState P) (deriv (forcedState P) q) q ∧
      totalBio (forcedState P q) ≠ 0 ∧ 1 + P.lam * forcedState P q 3 ≠ 0 ∧
      (fun t => fieldWithForce P t (forcedState P t)) =ᶠ[𝓝 q] fun _ => 0 := by
  have hc : ContDiffAt ℝ 1 (forcedState P) 0 := contDiffAt_forcedState hP
  have hNc : Continuous (totalBio : (Fin 6 → ℝ) → ℝ) := by unfold totalBio; fun_prop
  have hIc : Continuous (fun x : Fin 6 → ℝ => 1 + P.lam * x 3) := by fun_prop
  have hN := hNc.continuousAt.comp hc.continuousAt
  have hI := hIc.continuousAt.comp hc.continuousAt
  have hz : (fun t => fieldWithForce P t (forcedState P t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have hm0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), P.μ + t ≠ 0 := by
      have h : Continuous (fun t : ℝ => P.μ + t) := by fun_prop
      exact h.continuousAt.eventually_ne (by simpa using hP.hμ.ne')
    have hm1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), P.μ + (1 - P.δ) * t ≠ 0 := by
      have h : Continuous (fun t : ℝ => P.μ + (1 - P.δ) * t) := by fun_prop
      exact h.continuousAt.eventually_ne (by simpa using hP.hμ.ne')
    have hs := (add_pos hP.hγ hP.hμ).ne'
    have ht := (add_pos_of_pos_of_nonneg hP.hμ hP.hρ).ne'
    have hu := (add_pos_of_pos_of_nonneg hP.hμP hP.hρ).ne'
    filter_upwards [hm0, hm1] with q h0 h1
    ext i
    fin_cases i <;> simp [fieldWithForce, forcedState, effectiveHost, infectedPerForce] <;>
      field_simp [h0, h1, hs, ht, hu] <;> ring
  have hN0 : totalBio (forcedState P 0) ≠ 0 := by
    rw [zero_forcedState, totalBio_dfe]
    exact (div_pos hP.hΛ hP.hμ).ne'
  have hI0 : 1 + P.lam * forcedState P 0 3 ≠ 0 := by simp [forcedState]
  filter_upwards [hc.eventually (by norm_num), hN.eventually_ne hN0,
    hI.eventually_ne hI0, Filter.Eventually.eventually_nhds hz] with q hqc hn hi he
  exact ⟨(hqc.differentiableAt one_ne_zero).hasDerivAt, hn, hi, he⟩

private theorem transmission_branch {P : Params} (hP : ParamHyps P)
    (hlam : lambdaCrit P < P.lam) :
    ∃ q : ℝ → ℝ, Tendsto q (𝓝[<] (betaStar P)) (𝓝 0) ∧
      ∀ᶠ b in 𝓝[<] (betaStar P), 0 < q b ∧ branchParameter P (q b) = b := by
  have hforce : ContDiffAt ℝ 1 (forcePerUnit P) 0 := contDiffAt_forcePerUnit hP
  have hp := climatePi_pos hP
  have hF := forcePerUnit_zero_pos hP
  have hDen : 0 < climatePi P * forcePerUnit P 0 := mul_pos hp hF
  have hg : ContDiffAt ℝ 1 (branchParameter P) 0 :=
    contDiffAt_const.div (contDiffAt_const.mul hforce) hDen.ne'
  have hder := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
    ((hforce.differentiableAt one_ne_zero).hasDerivAt.const_mul (climatePi P)) hDen.ne'
  have hbranch : HasDerivAt (branchParameter P)
      (-(climatePi P * deriv (forcePerUnit P) 0) / (climatePi P * forcePerUnit P 0) ^ 2) 0 :=
    hder.congr_deriv (by ring)
  have hneg : deriv (branchParameter P) 0 < 0 := by
    rw [hbranch.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp (deriv_forcePerUnit_pos hP hlam)))
      (sq_pos_of_pos hDen)
  have hs := hg.hasStrictDerivAt_deriv one_ne_zero
  let q := HasStrictDerivAt.localInverse (branchParameter P) (deriv (branchParameter P) 0) 0
    hs hneg.ne
  have hq0 : q (betaStar P) = 0 := by
    rw [← branchParameter_zero hP]
    exact (hs.eventually_left_inverse hneg.ne).self_of_nhds
  have hq : HasDerivAt q (deriv (branchParameter P) 0)⁻¹ (betaStar P) := by
    rw [← branchParameter_zero hP]
    exact (hs.to_localInverse hneg.ne).hasDerivAt
  have ht : Tendsto q (𝓝[<] (betaStar P)) (𝓝 0) := by
    rw [← hq0]
    exact hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨q, ht, ?_⟩
  have hright : ∀ᶠ b in 𝓝 (betaStar P), branchParameter P (q b) = b := by
    rw [← branchParameter_zero hP]
    exact hs.eventually_right_inverse hneg.ne
  have hleft :=
    (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hq (inv_lt_zero.mpr hneg)).2
  filter_upwards [hleft, hright.filter_mono nhdsWithin_le_nhds] with b hb1 hb2
  exact ⟨hq0 ▸ hb1, hb2⟩

private theorem forcePerUnit_eventually_increasing {P : Params} (hP : ParamHyps P)
    (hlam : lambdaCrit P < P.lam) :
    ∀ᶠ q in 𝓝 (0 : ℝ), 0 < forcePerUnit P q ∧
      HasDerivAt (forcePerUnit P) (deriv (forcePerUnit P) q) q ∧
      0 < deriv (forcePerUnit P) q := by
  have h : ContDiffAt ℝ 1 (forcePerUnit P) 0 := contDiffAt_forcePerUnit hP
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.1 (h.eventually (by norm_num))
  have hc : ContDiffOn ℝ 1 (forcePerUnit P) (Metric.ball 0 ε) := fun _ hx =>
    (hεc hx).contDiffWithinAt
  have hcd : ContinuousOn (deriv (forcePerUnit P)) (Metric.ball 0 ε) :=
    hc.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  have hd : ContinuousAt (deriv (forcePerUnit P)) 0 :=
    (hcd 0 (Metric.mem_ball_self hε)).continuousAt (Metric.ball_mem_nhds 0 hε)
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds (forcePerUnit_zero_pos hP)),
    h.eventually (by norm_num), hd.eventually (lt_mem_nhds (deriv_forcePerUnit_pos hP hlam))]
    with q hq hqc hqd
  exact ⟨hq, (hqc.differentiableAt one_ne_zero).hasDerivAt, hqd⟩

private theorem instability_of_negative_det {P : Params} (hP : ParamHyps P) {b : ℝ}
    (hb : 0 ≤ b) {e : Fin 6 → ℝ} (he : ∀ i, 0 ≤ e i) (hN : 0 < totalBio e)
    (heq : field P e b = 0) (hdet : (jacobian P e b).det < 0) :
    ¬ IsLyapunovStable (fun x => field P x b) e := by
  have hI := he 3
  have hl := hP.hlam
  have hm : 0 < P.μP + P.ρ := add_pos_of_pos_of_nonneg hP.hμP hP.hρ
  have hμ := hP.hμ
  have hγ := hP.hγ
  have hρ := hP.hρ
  have hη := hP.hη
  have hd := sub_nonneg.mpr hP.hδ1
  have hIne : 1 + P.lam * e 3 ≠ 0 := by positivity
  let q := transRate P b * force P e
  have hq : 0 ≤ q := by
    have := (climatePi_pos hP).le
    have := hP.hθ
    have := hP.hψ
    have := he 4
    have := he 5
    unfold q transRate force
    positivity
  obtain ⟨r, hr, hspec⟩ := Matrix.exists_pos_mem_spectrum_of_det_neg
    (by norm_num : Even (Fintype.card (Fin 6))) hdet
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hspec
  obtain ⟨v, hv⟩ := hspec.exists_hasEigenvector
  let gain := fun w : Fin 6 → ℝ => transRate P b * (forceGradient P e ⬝ᵥ w)
  let w := if 0 ≤ gain v then v else -v
  have hw0 : w ≠ 0 := by dsimp [w]; split <;> simpa using hv.2
  have hw : jacobian P e b *ᵥ w = r • w := by
    have hv' : jacobian P e b *ᵥ v = r • v := Module.End.mem_eigenspace_iff.mp hv.1
    dsimp [w]
    split <;> simp [hv', Matrix.mulVec_neg]
  have hk : 0 ≤ gain w := by
    dsimp [w]
    split_ifs with h
    · exact h
    · simpa [gain, dotProduct_neg, ← neg_mul_eq_mul_neg] using (le_of_not_ge h)
  have hv' : fixedForceJac P e q *ᵥ w + gain w • forceSensitivity P e = r • w := by
    rw [jacobian_eq hN.ne' hIne, Matrix.add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      smul_dotProduct] at hw
    exact hw
  have row (i : Fin 6) := congr_fun hv' i
  have hH : (r + P.μ + q) * w 0 = -gain w * e 0 := by
    have h := row 0
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h
  have hR : (r + P.μ + (1 - P.δ) * q) * w 1 = -gain w * ((1 - P.δ) * e 1) := by
    have h := row 1
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h
  have hE : (r + (P.γ + P.μ)) * w 2 = -(r + P.μ) * (w 0 + w 1) := by
    have h := row 2
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h + hH + hR
  have hIw : (r + (P.μ + P.ρ)) * w 3 = P.γ * w 2 := by
    have h := row 3
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h
  have hAw : (r + (P.μP + P.ρ)) * w 4 = P.η * w 3 := by
    have h := row 4
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h
  have hSw : (r + (P.μP + P.ρ)) * w 5 = deriv (sporeSource P) (e 3) * w 3 := by
    have h := row 5
    simp [fixedForceJac, forceSensitivity, dotProduct, Fin.sum_univ_succ] at h
    linear_combination -h
  have hHpos : 0 < r + P.μ + q := by positivity
  have hRpos : 0 < r + P.μ + (1 - P.δ) * q := by positivity
  have hEpos : 0 < r + (P.γ + P.μ) := by positivity
  have hIpos : 0 < r + (P.μ + P.ρ) := by positivity
  have hSpos : 0 < r + (P.μP + P.ρ) := add_pos hr hm
  have hwH : w 0 ≤ 0 := nonpos_of_mul_nonpos_right
    (hH ▸ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (he 0))) hHpos
  have hwR : w 1 ≤ 0 := nonpos_of_mul_nonpos_right
    (hR ▸ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (mul_nonneg hd (he 1)))) hRpos
  have hwE : 0 ≤ w 2 := nonneg_of_mul_nonneg_right
    (hE ▸ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (add_nonpos hwH hwR))) hEpos
  have hwI : 0 ≤ w 3 := nonneg_of_mul_nonneg_right (hIw ▸ mul_nonneg hγ.le hwE) hIpos
  have hwA : 0 ≤ w 4 := nonneg_of_mul_nonneg_right (hAw ▸ mul_nonneg hη.le hwI) hSpos
  have hwS : 0 ≤ w 5 := nonneg_of_mul_nonneg_right
    (hSw ▸ mul_nonneg (sporeSource_deriv_nonneg hP hI) hwI) hSpos
  -- This orientation permits a forward perturbation at every zero compartment.
  have hboundary (i : Fin 6) (hi : e i = 0) : 0 ≤ w i := by
    fin_cases i
    · have he0 : e 0 = 0 := hi
      rw [he0, mul_zero] at hH
      simp [(mul_eq_zero.1 hH).resolve_left hHpos.ne']
    · have he1 : e 1 = 0 := hi
      rw [he1, mul_zero, mul_zero] at hR
      simp [(mul_eq_zero.1 hR).resolve_left hRpos.ne']
    · exact hwE
    · exact hwI
    · exact hwA
    · exact hwS
  refine unstable_of_positive_direction heq (hasFDerivAt_field hN.ne' hIne) hr hw0 hw ?_
  have hc : Continuous (fun s : ℝ => e + s • w) := by fun_prop
  have hco (i : Fin 6) : Continuous (fun s : ℝ => e i + s * w i) := by fun_prop
  have ht : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ (e + s • w) i := by
    intro i
    rcases eq_or_lt_of_le (he i) with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 ≤ e i + s * w i
      rw [← h, zero_add]
      exact mul_nonneg hs.le (hboundary i h.symm)
    · have hh := (hco i).continuousAt.eventually
        (show ∀ᶠ y in 𝓝 (e i + 0 * w i), 0 < y from lt_mem_nhds (by simpa using h))
      exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hp => hp.le
  have hNc : Continuous (fun s : ℝ => totalBio (e + s • w)) := by unfold totalBio; fun_prop
  have hN' := hNc.continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (totalBio (e + (0 : ℝ) • w)), 0 < y from lt_mem_nhds (by simpa using hN))
  filter_upwards [eventually_all.2 ht, hN'.filter_mono nhdsWithin_le_nhds] with s h1 h2
  exact exists_nonnegative_forward hP hb h1 h2

open Set in
private theorem solution_with_derivative {f : (Fin 6 → ℝ) → Fin 6 → ℝ} {x : ℝ → Fin 6 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => f) (Ici 0)) :
    ∃ y : ℝ → Fin 6 → ℝ, EqOn y x (Ici 0) ∧ ∀ t ≥ 0, HasDerivAt y (f (y t)) t := by
  let line := fun t : ℝ => x 0 + t • f (x 0)
  let y := (Ici (0 : ℝ)).piecewise x line
  have heq : EqOn y x (Ici 0) := fun _ ht => piecewise_eq_of_mem _ _ _ ht
  refine ⟨y, heq, fun t ht => ?_⟩
  rw [heq ht]
  by_cases hp : 0 < t
  · have hdx := (hx t ht).hasDerivAt (Ici_mem_nhds hp)
    exact hdx.congr_of_eventuallyEq (mem_of_superset (Ici_mem_nhds hp) fun u hu => heq hu)
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    have hr := (hx 0 le_rfl).congr heq (heq le_rfl)
    have hl : HasDerivAt line (f (x 0)) 0 := by
      simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const (f (x 0))).const_add (x 0)
    have heql : EqOn y line (Iic 0) := by
      intro u hu
      rcases lt_or_eq_of_le hu with h | rfl
      · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr h)
      · simp [y, line]
    have hh := hr.union (hl.hasDerivWithinAt.congr heql (heql le_rfl))
    apply hh.hasDerivAt
    simp

private theorem stable_of_hurwitz {P : Params} (hP : ParamHyps P) {b : ℝ}
    (hJ : (jacobian P (dfe P) b).IsHurwitz) :
    IsLocallyAsymptoticallyStable (fun x => field P x b) (dfe P) := by
  have hN : totalBio (dfe P) ≠ 0 := by
    rw [totalBio_dfe]
    exact (div_pos hP.hΛ hP.hμ).ne'
  have hdiff : HasFDerivAt (fun x => field P x b) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (jacobian P (dfe P) b))) (dfe P) := hasFDerivAt_field hN (by simp [dfe])
  obtain ⟨r, C, a, hr, hC, ha, hsol⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
      (field_dfe hP b) hdiff hJ (contDiffAt_field P b hN (by simp [dfe]))
  have hex : HasLocalForwardExistenceAtEquilibrium (fun x => field P x b) (dfe P) := by
    refine ⟨field_dfe hP b, r, hr, fun y hy => ?_⟩
    obtain ⟨x, hx, hdx⟩ := (hsol y (by rwa [← dist_eq_norm])).1
    exact ⟨x, hx, fun t ht => (hdx t ht).hasDerivWithinAt⟩
  have decay (x : ℝ → Fin 6 → ℝ) (hx : IsIntegralCurveOn x (fun _ y => field P y b) (Set.Ici 0))
      (hx0 : dist (x 0) (dfe P) < r) (t : ℝ) (ht : 0 ≤ t) :
      dist (x t) (dfe P) ≤ C * Real.exp (-(a * t)) * dist (x 0) (dfe P) := by
    obtain ⟨y, hy, hyd⟩ := solution_with_derivative hx
    have hdec' := (hsol (x 0) (by rwa [← dist_eq_norm])).2 y hyd
      (hy (Set.mem_Ici.mpr le_rfl)) t ht
    rwa [hy ht, ← dist_eq_norm, ← dist_eq_norm] at hdec'
  refine ⟨⟨hex, ?_⟩, ⟨hex, ?_⟩⟩
  · intro ε hε
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun x hx hx0 t ht => ?_⟩
    calc
      _ ≤ C * Real.exp (-(a * t)) * dist (x 0) (dfe P) :=
        decay x hx (hx0.trans_le (min_le_left ..)) t ht
      _ ≤ C * dist (x 0) (dfe P) := by
        have he := Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg ha.le ht))
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) dist_nonneg
      _ < ε := by
        have hsmall := hx0.trans_le (min_le_right ..)
        rw [lt_div_iff₀ hC] at hsmall
        simpa [mul_comm] using hsmall
  · refine ⟨r, hr, fun x hx hx0 => tendsto_iff_dist_tendsto_zero.2 ?_⟩
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => decay x hx hx0 t ht)
    have h : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    simpa using (h.const_mul C).mul_const (dist (x 0) (dfe P))

private theorem derivative_force_forcedState {P : Params} {q : ℝ}
    (h : HasDerivAt (forcePerUnit P) (deriv (forcePerUnit P) q) q) :
    deriv (fun t => force P (forcedState P t)) q =
      forcePerUnit P q + q * deriv (forcePerUnit P) q := by
  have he : (fun t => force P (forcedState P t)) = fun t => t * forcePerUnit P t :=
    funext (force_forcedState P)
  rw [he]
  have hd : HasDerivAt (fun t => t * forcePerUnit P t) _ q := (hasDerivAt_id' q).mul h
  simpa [add_comm] using hd.deriv

private theorem unstable_dfe {P : Params} (hP : ParamHyps P) {b : ℝ} (hb : betaStar P < b) :
    ¬ IsLyapunovStable (fun x => field P x b) (dfe P) := by
  have hb0 := (betaStar_pos hP).trans hb
  have hN : 0 < totalBio (dfe P) := by rw [totalBio_dfe]; exact div_pos hP.hΛ hP.hμ
  have hcl : ∀ i, 0 ≤ dfe P i := by
    rw [← zero_forcedState]
    exact forcedState_nonneg hP le_rfl
  apply instability_of_negative_det hP hb0.le hcl hN (field_dfe hP b)
  obtain ⟨hx, hn, hi, hz⟩ := (forced_equilibrium_regularity hP).self_of_nhds
  have hbq : transRate P b * force P (forcedState P 0) = 0 := by
    rw [force_forcedState, zero_mul, mul_zero]
  have hG : HasDerivAt (forcePerUnit P) (deriv (forcePerUnit P) 0) 0 :=
    (contDiffAt_forcePerUnit (n := 1) hP).differentiableAt one_ne_zero |>.hasDerivAt
  rw [← zero_forcedState, feedback_det hx hn hi hbq hz, derivative_force_forcedState hG]
  apply mul_neg_of_pos_of_neg (det_fixedForce_pos hP le_rfl _)
  rw [zero_mul, add_zero, sub_neg]
  have hgain : transRate P b * forcePerUnit P 0 = b / betaStar P := by
    rw [← branchParameter_zero hP]
    unfold transRate branchParameter
    simp [div_eq_mul_inv, mul_assoc]
  rwa [hgain, one_lt_div (betaStar_pos hP)]

private theorem endemic_branch {P : Params} (hP : ParamHyps P)
    (hlam : lambdaCrit P < P.lam) :
    ∃ e : ℝ → (Fin 6 → ℝ),
      Tendsto e (𝓝[<] (betaStar P)) (𝓝 (dfe P)) ∧
      ∀ᶠ b in 𝓝[<] (betaStar P),
        e b ≠ dfe P ∧ (∀ k, 0 ≤ e b k) ∧
        0 < e b 2 ∧ 0 < e b 3 ∧ 0 < e b 4 ∧ 0 < e b 5 ∧
        field P (e b) b = 0 ∧ ¬ IsLyapunovStable (fun x => field P x b) (e b) := by
  obtain ⟨q, hq, hbq⟩ := transmission_branch hP hlam
  have hqc := (contDiffAt_forcedState (n := 1) hP).continuousAt.tendsto.comp hq
  rw [zero_forcedState] at hqc
  have hN0 : 0 < totalBio (dfe P) := by
    rw [totalBio_dfe]
    exact div_pos hP.hΛ hP.hμ
  have hNc : Continuous (totalBio : (Fin 6 → ℝ) → ℝ) := by unfold totalBio; fun_prop
  have hL0 : 0 < effectiveHost P 0 := by
    rw [effectiveHost_zero]
    exact mul_pos (div_pos hP.hΛ hP.hμ) hP.hnondeg
  have hLc : ContinuousAt (effectiveHost P) 0 := by
    unfold effectiveHost
    fun_prop (disch := simp [hP.hμ.ne'])
  refine ⟨fun b => forcedState P (q b), hqc, ?_⟩
  filter_upwards [hbq, hq.eventually (forced_equilibrium_regularity hP),
    hq.eventually (forcePerUnit_eventually_increasing hP hlam),
    (hLc.tendsto.comp hq).eventually (lt_mem_nhds hL0),
    (hNc.continuousAt.tendsto.comp hqc).eventually (lt_mem_nhds hN0),
    nhdsWithin_le_nhds (lt_mem_nhds (betaStar_pos hP))] with b hb hx hG hL hN hbpos
  obtain ⟨hqpos, heq⟩ := hb
  obtain ⟨hx', hn, hi, hz⟩ := hx
  obtain ⟨hGpos, hGd, hGdpos⟩ := hG
  change 0 < effectiveHost P (q b) at hL
  change 0 < totalBio (forcedState P (q b)) at hN
  have hq' : transRate P b * force P (forcedState P (q b)) = q b := by
    rw [← congrArg (transRate P) heq, force_forcedState]
    unfold transRate branchParameter
    field_simp [(climatePi_pos hP).ne', hGpos.ne']
  have hE : 0 < forcedState P (q b) 2 := by
    have := hP.hγ
    have := hP.hμ
    change 0 < q b * effectiveHost P (q b) / (P.γ + P.μ)
    positivity
  have hI : 0 < forcedState P (q b) 3 := by
    have := hP.hγ
    have := hP.hμ
    have := hP.hρ
    change 0 < q b * infectedPerForce P (q b)
    unfold infectedPerForce
    positivity
  have hA : 0 < forcedState P (q b) 4 := by
    have := hP.hη
    have := hP.hμP
    have := hP.hρ
    change 0 < P.η * forcedState P (q b) 3 / (P.μP + P.ρ)
    positivity
  have hS : 0 < forcedState P (q b) 5 := by
    have := hP.hα
    have := hP.hlam
    have := hP.hμP
    have := hP.hρ
    change 0 < P.α * mateFun P (forcedState P (q b) 3) * forcedState P (q b) 3 / (P.μP + P.ρ)
    unfold mateFun
    positivity
  have hdiff : forcedState P (q b) ≠ dfe P := by
    intro he
    simp [he, dfe] at hE
  have hfixed : field P (forcedState P (q b)) b = 0 := by
    rw [field_eq_withForce, hq']
    exact hz.self_of_nhds
  have hs := forcedState_nonneg hP hqpos.le
  refine ⟨hdiff, hs, hE, hI, hA, hS, hfixed, ?_⟩
  apply instability_of_negative_det hP hbpos.le hs hN hfixed
  rw [feedback_det hx' hn hi hq' hz, derivative_force_forcedState hGd]
  apply mul_neg_of_pos_of_neg (det_fixedForce_pos hP hqpos.le _)
  have hg : transRate P b * forcePerUnit P (q b) = 1 := by
    apply mul_right_cancel₀ hqpos.ne'
    rw [one_mul]
    rw [force_forcedState] at hq'
    linarith only [hq', show transRate P b * (q b * forcePerUnit P (q b)) =
        transRate P b * forcePerUnit P (q b) * q b by ring]
  rw [mul_add, hg]
  have ht : 0 < transRate P b := mul_pos hbpos (climatePi_pos hP)
  linarith [mul_pos ht (mul_pos hqpos hGdpos)]

/-- **Backward bifurcation in the Black Sigatoka model** (Afful–Gordillo 2026,
Theorem 1, via Castillo-Chavez–Song Theorem 4.1(i)). (1) The basic reproduction
number `ρ(F V⁻¹)`, with `F` and `V` the Jacobians at `E⁰` of the new-infection and
transition terms on `(E, I, A)`, equals the closed form (3.3); at `β₀*` the closed form
equals `1`. The disease-free equilibrium `E⁰` is an equilibrium for every `β₀`. (2) For
zero-eigenvectors `w ≠ 0` (right) and `v` (left) of the Jacobian at `(E⁰, β₀*)` with
`v · w = 1` and `w_E, w_I, w_A, w_S ≥ 0`, when the zero eigenvalue is simple, all other
eigenvalues have negative real part, `a > 0`, `b > 0` and `λ > λ^crit`: for
`β₀ < β₀*` close to `β₀*`, `R₀ < 1` and `E⁰` is locally asymptotically stable,
and an unstable endemic equilibrium bifurcates from `E⁰` (nonnegative in all
compartments, strictly positive in `E`, `I`, `A`, `S`, so an unrecruited host
compartment may vanish); for `β₀ > β₀*` close to `β₀*`, `R₀ > 1` and `E⁰` is
unstable. No stable endemic equilibrium is claimed.

Source: B. A. Afful, L. F. Gordillo, "The Curse of Black Sigatoka: A Backward Bifurcation
Perspective", Bulletin of Mathematical Biology 88(11) (2026), 202, Theorem 1,
https://doi.org/10.1007/s11538-026-01769-2. -/
public theorem r0_and_backwardBifurcation (P : Params) (hP : ParamHyps P) :
    r0Spec P P.β₀ = r0Closed P (transRate P P.β₀)
    ∧ r0Closed P (transRate P (betaStar P)) = 1
    ∧ (∀ b₀ : ℝ, field P (dfe P) b₀ = 0)
    ∧ ∀ w v : Fin 6 → ℝ,
      jacobian P (dfe P) (betaStar P) *ᵥ w = 0 →
      w ≠ 0 →
      0 ≤ w 2 → 0 ≤ w 3 → 0 ≤ w 4 → 0 ≤ w 5 →
      v ᵥ* jacobian P (dfe P) (betaStar P) = 0 →
      v ⬝ᵥ w = 1 →
      (∃ q : Polynomial ℝ,
        Matrix.charpoly (jacobian P (dfe P) (betaStar P)) = Polynomial.X * q ∧
        Polynomial.eval 0 q ≠ 0) →
      (∀ μ_ : ℂ, μ_ ∈ spectrum ℂ
          ((jacobian P (dfe P) (betaStar P)).map (algebraMap ℝ ℂ)) →
        μ_ = 0 ∨ μ_.re < 0) →
      0 < bifurcA P v w (dfe P) (betaStar P) →
      0 < bifurcB P v w (dfe P) (betaStar P) →
      lambdaCrit P < P.lam →
      (∀ᶠ b₀ in 𝓝[<] (betaStar P),
        r0Closed P (transRate P b₀) < 1 ∧
        IsLocallyAsymptoticallyStable (fun x => field P x b₀) (dfe P))
      ∧ (∃ e : ℝ → (Fin 6 → ℝ),
        Tendsto e (𝓝[<] (betaStar P)) (𝓝 (dfe P)) ∧
        ∀ᶠ b₀ in 𝓝[<] (betaStar P),
          e b₀ ≠ dfe P ∧ (∀ k, 0 ≤ e b₀ k) ∧
          0 < e b₀ 2 ∧ 0 < e b₀ 3 ∧ 0 < e b₀ 4 ∧ 0 < e b₀ 5 ∧
          field P (e b₀) b₀ = 0 ∧
          ¬ IsLyapunovStable (fun x => field P x b₀) (e b₀))
      ∧ (∀ᶠ b₀ in 𝓝[>] (betaStar P),
        1 < r0Closed P (transRate P b₀) ∧
        ¬ IsLyapunovStable (fun x => field P x b₀) (dfe P))
    := by
  refine ⟨r0Spec_eq hP hP.hβ₀.le, r0Closed_betaStar hP, field_dfe hP, ?_⟩
  intro w v hw hw0 hE hI hA hS hv hvw hsimple hspectral ha hb hlam
  refine ⟨?_, endemic_branch hP hlam, ?_⟩
  · have hpos : ∀ᶠ b in 𝓝[<] (betaStar P), 0 < b :=
      nhdsWithin_le_nhds (lt_mem_nhds (betaStar_pos hP))
    filter_upwards [self_mem_nhdsWithin, hpos] with b hlt hbpos
    have hr : r0Closed P (transRate P b) < 1 := by
      rw [r0Closed_ratio hP, div_lt_one (betaStar_pos hP)]
      exact hlt
    exact ⟨hr, stable_of_hurwitz hP (dfe_hurwitz hP hbpos.le hr)⟩
  · filter_upwards [self_mem_nhdsWithin] with b hlt
    refine ⟨?_, unstable_dfe hP hlt⟩
    rw [r0Closed_ratio hP, one_lt_div (betaStar_pos hP)]
    exact hlt

end WantedExt.Biology.BlackSigatokaBackwardBifurcationWanted
