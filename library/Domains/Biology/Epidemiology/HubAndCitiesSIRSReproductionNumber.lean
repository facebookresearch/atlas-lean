/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Reproduction number of the hub-and-cities SIRS model

* `reproductionNumber_threshold_and_limits` gives the nonlinear threshold and the four
  limiting regimes.
-/

@[expose] public section

namespace WantedExt.Biology.HubAndCitiesSIRSReproductionNumberWanted

open Filter Set
open scoped Topology

/-- City and transit rates; `α` is the relative travel rate of infectives. -/
structure Params where
  A : ℝ
  μ : ℝ
  γ : ℝ
  η : ℝ
  φ : ℝ
  α : ℝ
  p : ℝ
  γT : ℝ
  ηT : ℝ

/-- Compartment order is susceptible, infected, recovered; `none` is transit and
`some k` is city `k`. -/
abbrev State (N : ℕ) := Fin 3 → Option (Fin N) → ℝ

/-- Population of a city or the transportation system. -/
noncomputable def population {N : ℕ} (x : State N) (k : Option (Fin N)) : ℝ :=
  x 0 k + x 1 k + x 2 k

/-- Right-hand side of the hub-and-cities SIRS system:
`Ṡ_T = -β_T(N_T) S_T I_T + η_T R_T + φ ∑ S_j - p S_T`,
`İ_T = β_T(N_T) S_T I_T - γ_T I_T + αφ ∑ I_j - p I_T`,
`Ṙ_T = γ_T I_T - η_T R_T + φ ∑ R_j - p R_T`, and in city `k`,
`Ṡ_k = A - β(N_k) S_k I_k - (μ + φ) S_k + η R_k + (p/N) S_T`,
`İ_k = β(N_k) S_k I_k - (μ + γ + αφ) I_k + (p/N) I_T`,
`Ṙ_k = γ I_k - (η + μ + φ) R_k + (p/N) R_T`, where `N_T` and `N_k` are the total populations
`S + I + R` in transit and in city `k`, and each sum runs over the `N` cities `j`. -/
noncomputable def field {N : ℕ} (P : Params) (β βT : ℝ → ℝ) (x : State N) : State N :=
  ![fun k => match k with
      | none => -βT (population x none) * x 0 none * x 1 none + P.ηT * x 2 none +
          P.φ * (∑ j : Fin N, x 0 (some j)) - P.p * x 0 none
      | some j => P.A - β (population x (some j)) * x 0 (some j) * x 1 (some j) -
          P.μ * x 0 (some j) + P.η * x 2 (some j) - P.φ * x 0 (some j) +
          P.p / N * x 0 none,
    fun k => match k with
      | none => βT (population x none) * x 0 none * x 1 none - P.γT * x 1 none +
          P.α * P.φ * (∑ j : Fin N, x 1 (some j)) - P.p * x 1 none
      | some j => β (population x (some j)) * x 0 (some j) * x 1 (some j) -
          (P.μ + P.γ + P.α * P.φ) * x 1 (some j) + P.p / N * x 1 none,
    fun k => match k with
      | none => P.γT * x 1 none - P.ηT * x 2 none +
          P.φ * (∑ j : Fin N, x 2 (some j)) - P.p * x 2 none
      | some j => P.γ * x 1 (some j) - (P.η + P.μ + P.φ) * x 2 (some j) +
          P.p / N * x 2 none]

/-- Susceptible transit population at the disease-free equilibrium. -/
noncomputable def transitPopulation (N : ℕ) (P : Params) : ℝ :=
  P.φ * N * P.A / (P.p * P.μ)

/-- Disease-free equilibrium, with city population `A / μ` and no infection or recovery. -/
noncomputable def dfe (N : ℕ) (P : Params) : State N :=
  ![fun k => match k with
      | none => transitPopulation N P
      | some _ => P.A / P.μ,
    0, 0]

/-- `F = diag(β_T(y₀) y₀, β(A/μ) A/μ, …, β(A/μ) A/μ)` with `y₀ = φ N A/(p μ)`, in the order
`(I_T, I₁, …, I_N)`. -/
noncomputable def nextGenF (N : ℕ) (P : Params) (β βT : ℝ → ℝ) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℝ :=
  Matrix.diagonal fun k => match k with
    | none => βT (transitPopulation N P) * transitPopulation N P
    | some _ => β (P.A / P.μ) * (P.A / P.μ)

/-- `V` in the order `(I_T, I₁, …, I_N)`: `V_TT = γ_T + p`, `V_Tk = -αφ`, `V_kT = -p/N`,
`V_kk = μ + γ + αφ`, all other entries `0`. -/
noncomputable def nextGenV (N : ℕ) (P : Params) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℝ :=
  fun i j => match i, j with
    | none, none => P.γT + P.p
    | none, some _ => -P.α * P.φ
    | some _, none => -P.p / N
    | some k, some l => if k = l then P.μ + P.γ + P.α * P.φ else 0

/-- `R₀ = ρ(F V⁻¹)`, the spectral radius of `nextGenF * (nextGenV)⁻¹`. -/
noncomputable def reproductionNumber (N : ℕ) (P : Params) (β βT : ℝ → ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (nextGenF N P β βT) (nextGenV N P)

/-- `R* = β(A/μ) A/(μ(μ + γ))`, the reproduction number of an isolated city. -/
noncomputable def isolatedReproductionNumber (P : Params) (β : ℝ → ℝ) : ℝ :=
  β (P.A / P.μ) * P.A / (P.μ * (P.μ + P.γ))

/-- The nonnegative compartment state space. -/
def IsPhysical {N : ℕ} (x : State N) : Prop :=
  ∀ c k, 0 ≤ x c k

/-- A solution on a time interval taking values in the physical state space. -/
def IsPhysicalSolutionOn {N : ℕ} (f : State N → State N) (x : ℝ → State N)
    (s : Set ℝ) : Prop :=
  IsIntegralCurveOn x (fun _ => f) s ∧ ∀ t ∈ s, IsPhysical (x t)

/-- Lyapunov stability on finite solution segments, together with nearby forward solution
existence and attraction of every such forward solution. -/
def IsLocallyAsymptoticallyStable {N : ℕ} (f : State N → State N) (e : State N) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → State N,
    IsPhysicalSolutionOn f x (Icc 0 T) → ‖x 0 - e‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
  ∃ δ > 0, ∀ x₀ : State N, IsPhysical x₀ → ‖x₀ - e‖ < δ →
    (∃ x : ℝ → State N, x 0 = x₀ ∧ IsPhysicalSolutionOn f x (Ici 0)) ∧
    ∀ x : ℝ → State N, x 0 = x₀ → IsPhysicalSolutionOn f x (Ici 0) →
      Tendsto x atTop (𝓝 e)

/-- Physical initial states arbitrarily close to the equilibrium have finite solution
segments escaping a fixed neighbourhood. -/
def IsUnstable {N : ℕ} (f : State N → State N) (e : State N) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ T > 0, ∃ x : ℝ → State N,
    IsPhysicalSolutionOn f x (Icc 0 T) ∧ ‖x 0 - e‖ < δ ∧ ε ≤ ‖x T - e‖

open Matrix
open scoped Pointwise ENNReal NNReal
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 isHurwitz_sub_iff_R0_lt_one
  exists_re_pos_iff_one_lt_R0 isHurwitz_fromBlocks_zero₁₂_iff)

/-! ## Spectrum of the city and hub blocks -/

private def arrow {𝕜 : Type*} [Field 𝕜] {N : ℕ} (a d u p : 𝕜) :
    Matrix (Option (Fin N)) (Option (Fin N)) 𝕜 :=
  fun i j => match i, j with
    | none, none => a
    | none, some _ => -u
    | some _, none => -(p / N)
    | some i, some j => if i = j then d else 0

private lemma arrow_mulVec_none {𝕜 : Type*} [Field 𝕜] {N : ℕ}
    (a d u p : 𝕜) (x : Option (Fin N) → 𝕜) :
    (arrow a d u p *ᵥ x) none = a * x none - u * ∑ i, x (some i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, arrow, Finset.mul_sum, sub_eq_add_neg]

private lemma arrow_mulVec_some {𝕜 : Type*} [Field 𝕜] {N : ℕ}
    (a d u p : 𝕜) (x : Option (Fin N) → 𝕜) (i : Fin N) :
    (arrow a d u p *ᵥ x) (some i) = d * x (some i) - (p / N) * x none := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, arrow, ite_mul, sub_eq_add_neg, add_comm]

private lemma map_neg_arrow {N : ℕ} (a d u p : ℝ) :
    (-(arrow (N := N) a d u p)).map (algebraMap ℝ ℂ) =
      arrow (-↑a : ℂ) (-↑d) (-↑u) (-↑p) := by
  ext i j
  cases i <;> cases j <;> simp [arrow, apply_ite Complex.ofReal, neg_div, neg_ite]

private lemma sum_arrow_mulVec_some {𝕜 : Type*} [Field 𝕜] {N : ℕ}
    (hN : (N : 𝕜) ≠ 0) (a d u p : 𝕜) (x : Option (Fin N) → 𝕜) :
    ∑ i : Fin N, (arrow a d u p *ᵥ x) (some i) =
      d * (∑ i : Fin N, x (some i)) - p * x none := by
  simp only [arrow_mulVec_some, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp

private lemma mem_spectrum_iff_exists_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {ξ : ℂ} :
    ξ ∈ spectrum ℂ M ↔ ∃ x : ι → ℂ, x ≠ 0 ∧ M *ᵥ x = ξ • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa [Module.End.mem_eigenspace_iff] using hx.1⟩
  · rintro ⟨x, hx, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using he, hx⟩

private noncomputable def growth (a d c : ℝ) : ℝ :=
  (Real.sqrt ((a - d) ^ 2 + 4 * c) - a - d) / 2

private lemma growth_spec (a d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    -a ≤ growth a d c ∧ -d ≤ growth a d c ∧ (growth a d c + a) * (growth a d c + d) = c := by
  have hdisc : 0 ≤ (a - d) ^ 2 + 4 * c := by positivity
  have hsq := Real.sq_sqrt hdisc
  have habs : |a - d| ≤ Real.sqrt ((a - d) ^ 2 + 4 * c) := by
    rw [Real.le_sqrt (abs_nonneg _) hdisc, sq_abs]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold growth
    linarith [neg_abs_le (a - d)]
  · unfold growth
    linarith [le_abs_self (a - d)]
  · unfold growth
    nlinarith

private lemma arrow_spectrum_le_growth {N : ℕ} (hN : 0 < N) {a d u p : ℝ}
    (hc : 0 ≤ u * p) {ξ : ℂ}
    (hξ : ξ ∈ spectrum ℂ ((-arrow (N := N) a d u p).map (algebraMap ℝ ℂ))) :
    ξ.re ≤ growth a d (u * p) := by
  rw [map_neg_arrow, mem_spectrum_iff_exists_mulVec] at hξ
  obtain ⟨x, hx, he⟩ := hξ
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (ξ + a) * x none = (u : ℂ) * ∑ i : Fin N, x (some i) := by
    have h := congr_fun he none
    simp only [arrow_mulVec_none, Pi.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add] at h
    linear_combination -h
  have hci (i : Fin N) : (ξ + d) * x (some i) = (p : ℂ) / N * x none := by
    have h := congr_fun he (some i)
    simp only [arrow_mulVec_some, Pi.smul_apply, smul_eq_mul, neg_div, neg_mul,
      sub_neg_eq_add] at h
    linear_combination -h
  have hs : (ξ + d) * (∑ i : Fin N, x (some i)) = (p : ℂ) * x none := by
    have h := congrArg (fun y : Option (Fin N) → ℂ => ∑ i : Fin N, y (some i)) he
    rw [sum_arrow_mulVec_some hNz] at h
    simp only [neg_mul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sub_neg_eq_add] at h
    linear_combination -h
  obtain ⟨ha, hd, hr⟩ := growth_spec a d hc
  by_contra! hlt
  have hapos : 0 < ξ.re + a := by linarith
  have hdpos : 0 < ξ.re + d := by linarith
  have hdz : ξ + (d : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  have hx0 : x none ≠ 0 := by
    intro hz
    apply hx
    funext i
    cases i with
    | none => exact hz
    | some i =>
      have h := hci i
      rw [hz, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hdz
  have hpencil : (ξ + a) * (ξ + d) = (u : ℂ) * p := by
    apply mul_right_cancel₀ hx0
    linear_combination (ξ + d) * ht + (u : ℂ) * hs
  have hnorm := congrArg norm hpencil
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hc] at hnorm
  have hna : ξ.re + a ≤ ‖ξ + (a : ℂ)‖ := by
    simpa using Complex.re_le_norm (ξ + (a : ℂ))
  have hnd : ξ.re + d ≤ ‖ξ + (d : ℂ)‖ := by
    simpa using Complex.re_le_norm (ξ + (d : ℂ))
  have hle : (ξ.re + a) * (ξ.re + d) ≤ u * p := by
    rw [← hnorm]
    exact mul_le_mul hna hnd hdpos.le (norm_nonneg _)
  -- Compare both factors with their values at the real root.
  have hs₁ : growth a d (u * p) + a < ξ.re + a := by linarith
  have hs₂ : growth a d (u * p) + d ≤ ξ.re + d := by linarith
  have hless := mul_lt_mul_of_pos_right hs₁ hdpos
  have hweak := mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ growth a d (u * p) + a by linarith)
  linarith

private lemma growth_mem_spectrum {N : ℕ} (hN : 0 < N) {a d u p : ℝ}
    (hp : 0 < p) (hc : 0 ≤ u * p) :
    (growth a d (u * p) : ℂ) ∈ spectrum ℂ ((-arrow (N := N) a d u p).map (algebraMap ℝ ℂ)) := by
  rw [map_neg_arrow, mem_spectrum_iff_exists_mulVec]
  let r := growth a d (u * p)
  let x : Option (Fin N) → ℂ := fun i => match i with
    | none => (r : ℂ) + d
    | some _ => (p : ℂ) / N
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hroot : ((r : ℂ) + a) * ((r : ℂ) + d) = (u : ℂ) * p := by
    exact_mod_cast (growth_spec a d hc).2.2
  refine ⟨x, ?_, ?_⟩
  · intro h
    exact div_ne_zero hpz hn (congr_fun h (some ⟨0, hN⟩))
  · funext i
    cases i with
    | none =>
      rw [arrow_mulVec_none]
      simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Pi.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add]
      rw [mul_div_cancel₀ _ hn]
      change -((a : ℂ) * _) + _ = (r : ℂ) * _
      linear_combination -hroot
    | some i =>
      rw [arrow_mulVec_some]
      simp only [x, Pi.smul_apply, smul_eq_mul, neg_div, neg_mul, sub_neg_eq_add]
      ring

private lemma arrow_hurwitz_iff {N : ℕ} (hN : 0 < N) {a d u p : ℝ}
    (hu : 0 ≤ u) (hp : 0 < p) :
    (-arrow (N := N) a d u p).IsHurwitz ↔ 0 < a ∧ 0 < d ∧ u * p < a * d := by
  have hc := mul_nonneg hu hp.le
  have hs := growth_spec a d hc
  change (∀ ξ : ℂ, ξ ∈ _ → ξ.re < 0) ↔ _
  constructor
  · intro h
    have hr : growth a d (u * p) < 0 := by
      simpa using h _ (growth_mem_spectrum hN hp hc)
    have hapos : 0 < a := by linarith [hs.1]
    have hdpos : 0 < d := by linarith [hs.2.1]
    refine ⟨hapos, hdpos, ?_⟩
    have h₁ := mul_lt_mul_of_pos_right (show growth a d (u * p) + a < a by linarith) hdpos
    have h₂ := mul_le_mul_of_nonneg_left (show growth a d (u * p) + d ≤ d by linarith)
      (show 0 ≤ growth a d (u * p) + a by linarith [hs.1])
    linarith [hs.2.2]
  · rintro ⟨ha, hd, hprod⟩ ξ hξ
    apply (arrow_spectrum_le_growth hN hc hξ).trans_lt
    by_contra! h
    have hle : a * d ≤ (growth a d (u * p) + a) * (growth a d (u * p) + d) :=
      mul_le_mul (by linarith) (by linarith) hd.le (by linarith)
    linarith [hs.2.2]

private noncomputable def cityIncidence (P : Params) (β : ℝ → ℝ) : ℝ :=
  β (P.A / P.μ) * (P.A / P.μ)

private noncomputable def transitIncidence (N : ℕ) (P : Params) (βT : ℝ → ℝ) : ℝ :=
  βT (transitPopulation N P) * transitPopulation N P

private noncomputable def cityRemoval (P : Params) : ℝ := P.μ + P.γ

private noncomputable def travel (P : Params) : ℝ := P.α * P.φ

private noncomputable def exitRate (P : Params) : ℝ := P.γT + P.p

private noncomputable def cityDiagonal (P : Params) : ℝ := cityRemoval P + travel P

private noncomputable def coupling (P : Params) : ℝ := travel P * (P.p / exitRate P)

private lemma nextGenV_eq_arrow {N : ℕ} (P : Params) :
    nextGenV N P = arrow (exitRate P) (cityDiagonal P) (travel P) P.p := by
  ext i j
  cases i <;> cases j <;>
    simp [nextGenV, arrow, exitRate, cityDiagonal, cityRemoval, travel, neg_div]

private lemma scaled_F_sub_V {N : ℕ} (P : Params) (β βT : ℝ → ℝ) (s : ℝ) :
    s • nextGenF N P β βT - nextGenV N P =
      -arrow (exitRate P - s * transitIncidence N P βT)
        (cityDiagonal P - s * cityIncidence P β) (travel P) P.p := by
  rw [nextGenV_eq_arrow]
  ext i j
  cases i <;> cases j <;>
    simp [nextGenF, arrow, transitIncidence, cityIncidence, Matrix.diagonal_apply]
  split_ifs <;> ring

private lemma nextGenV_isNonsingularMMatrix {N : ℕ} (hN : 0 < N) (P : Params)
    (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hu : 0 ≤ travel P) (hp : 0 < P.p) (hγT : 0 ≤ P.γT) :
    (nextGenV N P).IsNonsingularMMatrix := by
  rw [nextGenV_eq_arrow]
  refine ⟨fun i j hij => ?_, (arrow_hurwitz_iff hN hu hp).2 ⟨?_, ?_, ?_⟩⟩
  · cases i <;> cases j <;> simp_all [arrow, div_nonneg hp.le (Nat.cast_nonneg _)]
  · unfold exitRate
    positivity
  · unfold cityDiagonal cityRemoval
    positivity
  · have h₁ := mul_pos (show 0 < P.γT + P.p by positivity) (show 0 < P.μ + P.γ by positivity)
    have h₂ := mul_nonneg hγT hu
    unfold exitRate cityDiagonal cityRemoval
    nlinarith

private lemma cityDiagonal_sub_coupling (P : Params) (ht : exitRate P ≠ 0) :
    cityDiagonal P - coupling P = cityRemoval P + travel P * P.γT / exitRate P := by
  unfold cityDiagonal coupling
  field_simp
  unfold exitRate
  ring

private lemma R0_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F V : Matrix ι ι ℝ) {s : ℝ} (hs : 0 < s) : R0 (s • F) V = s * R0 F V := by
  have hm : ((s • F * V⁻¹).map (algebraMap ℝ ℂ)) =
      (s : ℂ) • ((F * V⁻¹).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.smul_mul]
    ext i j
    simp
  have hsz : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hspectrum :
      spectrum ℂ ((s : ℂ) • ((F * V⁻¹).map (algebraMap ℝ ℂ))) =
        (s : ℂ) • spectrum ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ)) :=
    spectrum.unit_smul_eq_smul _ (Units.mk0 (s : ℂ) hsz)
  rw [R0, hm, spectralRadius_eq_of_unital, hspectrum, ← Set.image_smul, iSup_image, R0,
    spectralRadius_eq_of_unital]
  simp only [eNorm_eq_nnNorm, smul_eq_mul, nnNorm_mul, ENNReal.coe_mul, ← ENNReal.mul_iSup,
    ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hs.le]

private noncomputable def radiusFormula (b z d c : ℝ) : ℝ :=
  (b + d * z + Real.sqrt ((b - d * z) ^ 2 + 4 * c * b * z)) / (2 * (d - c))

private lemma radiusFormula_spec {b z d c : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hdc : 0 < d - c) :
    0 < radiusFormula b z d c ∧
      z ≤ radiusFormula b z d c ∧ b ≤ d * radiusFormula b z d c ∧
      (radiusFormula b z d c - z) * (d * radiusFormula b z d c - b) =
        c * (radiusFormula b z d c) ^ 2 := by
  have hd : 0 < d := by linarith
  have hdis : 0 ≤ (b - d * z) ^ 2 + 4 * c * b * z := by positivity
  let r := radiusFormula b z d c
  have hs : 2 * (d - c) * r = b + d * z + Real.sqrt ((b - d * z) ^ 2 + 4 * c * b * z) := by
    dsimp [r, radiusFormula]
    field_simp
  have hr : 0 < r := by dsimp [r, radiusFormula]; positivity
  have habs : |b - d * z| ≤ Real.sqrt ((b - d * z) ^ 2 + 4 * c * b * z) := by
    rw [Real.le_sqrt (abs_nonneg _) hdis, sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  have hzr : z ≤ r := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (d - c) by positivity)
    rw [hs]
    nlinarith [neg_abs_le (b - d * z), mul_nonneg hc hz]
  have hbr : b ≤ d * r := by
    nlinarith [le_abs_self (b - d * z), mul_nonneg hc hr.le]
  refine ⟨hr, hzr, hbr, ?_⟩
  have he : Real.sqrt ((b - d * z) ^ 2 + 4 * c * b * z) = 2 * (d - c) * r - (b + d * z) := by
    linarith
  have hsq := Real.sq_sqrt hdis
  rw [he] at hsq
  apply mul_left_cancel₀ (show 4 * (d - c) ≠ 0 by positivity)
  linear_combination hsq

private lemma reproductionNumber_eq_formula {N : ℕ} (hN : 0 < N) (P : Params)
    (β βT : ℝ → ℝ) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hu : 0 ≤ travel P)
    (hp : 0 < P.p) (hγT : 0 ≤ P.γT)
    (hb : 0 < cityIncidence P β) (hz : 0 ≤ transitIncidence N P βT) :
    reproductionNumber N P β βT =
      radiusFormula (cityIncidence P β) (transitIncidence N P βT / exitRate P)
        (cityDiagonal P) (coupling P) := by
  have ht : 0 < exitRate P := by unfold exitRate; positivity
  have hc : 0 ≤ coupling P := by unfold coupling; positivity
  have hdc : 0 < cityDiagonal P - coupling P := by
    rw [cityDiagonal_sub_coupling P ht.ne']
    unfold cityRemoval
    positivity
  let b := cityIncidence P β
  let g := transitIncidence N P βT
  let d := cityDiagonal P
  let z := g / exitRate P
  let r := radiusFormula b z d (coupling P)
  obtain ⟨hr, hzr, hbr, hprod⟩ :=
    radiusFormula_spec hb (div_nonneg hz ht.le) hc hdc
  let a' := exitRate P - r⁻¹ * g
  let d' := d - r⁻¹ * b
  have ha' : 0 ≤ a' := by
    dsimp [a']
    rw [inv_mul_eq_div, sub_nonneg, div_le_iff₀ hr]
    exact (div_le_iff₀ ht).1 hzr |>.trans_eq (mul_comm _ _)
  have hd' : 0 ≤ d' := by
    dsimp [d']
    rw [inv_mul_eq_div, sub_nonneg, div_le_iff₀ hr]
    exact hbr
  have he : a' * d' = travel P * P.p := by
    change (r - g / exitRate P) * (d * r - b) = coupling P * r ^ 2 at hprod
    change 0 < r at hr
    unfold coupling at hprod
    dsimp only [a', d']
    field_simp [ht.ne', hr.ne'] at hprod ⊢
    linear_combination hprod
  have hF : ∀ i j, 0 ≤ (r⁻¹ • nextGenF N P β βT) i j := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.2 hr.le)
    rw [nextGenF, Matrix.diagonal_apply]
    split_ifs with h
    · cases i
      · exact hz
      · exact hb.le
    · exact le_rfl
  have hV := nextGenV_isNonsingularMMatrix hN P hμ hγ hu hp hγT
  have hsc : r⁻¹ • nextGenF N P β βT - nextGenV N P =
      -arrow a' d' (travel P) P.p := scaled_F_sub_V P β βT r⁻¹
  have hnot : ¬ (r⁻¹ • nextGenF N P β βT - nextGenV N P).IsHurwitz := by
    rw [hsc, arrow_hurwitz_iff hN hu hp, he]
    simp
  have hnonpos : ¬ ∃ ξ ∈ spectrum ℂ
      ((r⁻¹ • nextGenF N P β βT - nextGenV N P).map (algebraMap ℝ ℂ)), 0 < ξ.re := by
    rw [hsc]
    rintro ⟨ξ, hξ, hξpos⟩
    have hbound := arrow_spectrum_le_growth hN (mul_nonneg hu hp.le) hξ
    let k := growth a' d' (travel P * P.p)
    have hk : 0 < k := hξpos.trans_le hbound
    have hprod' := (growth_spec a' d' (mul_nonneg hu hp.le)).2.2
    have hstrict := mul_lt_mul_of_pos_right (show a' < k + a' by linarith)
      (show 0 < k + d' by linarith)
    have hweak := mul_le_mul_of_nonneg_left (show d' ≤ k + d' by linarith) ha'
    change (k + a') * (k + d') = _ at hprod'
    linarith
  have h₁ := mt (isHurwitz_sub_iff_R0_lt_one hF hV).2 hnot
  have h₂ := mt (exists_re_pos_iff_one_lt_R0 hF hV).2 hnonpos
  have hR : R0 (r⁻¹ • nextGenF N P β βT) (nextGenV N P) = 1 :=
    le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
  rw [R0_smul _ _ (inv_pos.2 hr), inv_mul_eq_div, div_eq_iff hr.ne', one_mul] at hR
  exact hR

/-! ## Limits of the spectral radius -/

private lemma radiusFormula_zero_transit {b : ℝ} (hb : 0 ≤ b) (d c : ℝ) :
    radiusFormula b 0 d c = b / (d - c) := by
  simp [radiusFormula, Real.sqrt_sq_eq_abs, abs_of_nonneg hb, ← two_mul, mul_div_mul_left]

private lemma radiusFormula_zero_coupling (b z : ℝ) {d : ℝ} (hd : 0 < d) :
    radiusFormula b z d 0 = max (b / d) z := by
  simp only [radiusFormula, mul_zero, zero_mul, add_zero, sub_zero, Real.sqrt_sq_eq_abs]
  by_cases h : b ≤ d * z
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right ((div_le_iff₀ hd).2 (by linarith))]
    field_simp
    ring
  · have h' : d * z ≤ b := le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.2 h'), max_eq_left ((le_div_iff₀ hd).2 (by linarith))]
    field_simp
    ring

private lemma tendsto_radiusFormula {l : Filter ℝ} {z d c : ℝ → ℝ} {b z₀ d₀ c₀ : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (hd : Tendsto d l (𝓝 d₀)) (hc : Tendsto c l (𝓝 c₀))
    (h : d₀ - c₀ ≠ 0) :
    Tendsto (fun x => radiusFormula b (z x) (d x) (c x)) l
      (𝓝 (radiusFormula b z₀ d₀ c₀)) := by
  unfold radiusFormula
  refine ((hd.mul hz).const_add b |>.add ?_).div ((hd.sub hc).const_mul 2) (by positivity)
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (((hd.mul hz).const_sub b).pow 2 |>.add ((hc.const_mul 4).mul_const b |>.mul hz))

private lemma transitPopulation_pos {N : ℕ} (hN : 0 < N) (P : Params)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hφ : 0 < P.φ) (hp : 0 < P.p) :
    0 < transitPopulation N P := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  unfold transitPopulation
  positivity

private lemma isolated_eq (P : Params) (β : ℝ → ℝ) :
    isolatedReproductionNumber P β = cityIncidence P β / cityRemoval P := by
  simp [isolatedReproductionNumber, cityIncidence, cityRemoval, div_div, mul_div_assoc]

private lemma tendsto_fastTransit {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hφ : 0 < P.φ)
    (hu : 0 ≤ travel P) (hγT : 0 ≤ P.γT) (hb : 0 < cityIncidence P β)
    (hβT : ∀ y ∈ Ioi 0, 0 < βT y)
    (hsmall : Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun q => reproductionNumber N {P with p := q} β βT) atTop
      (𝓝 (isolatedReproductionNumber P β)) := by
  have hq : ∀ᶠ q : ℝ in atTop, 0 < q := eventually_gt_atTop 0
  have hcity : 0 < cityRemoval P := by unfold cityRemoval; positivity
  have ht : Tendsto (fun q : ℝ => P.γT + q) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hti : Tendsto (fun q : ℝ => (P.γT + q)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hpop : Tendsto (fun q => transitPopulation N {P with p := q}) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hq.mono fun q h => transitPopulation_pos hN _ hA hμ hφ h⟩
    have ht' := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (P.φ * N * P.A / P.μ)
    simp only [mul_zero] at ht'
    refine ht'.congr fun q => ?_
    simp only [transitPopulation, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hz : Tendsto (fun q => transitIncidence N {P with p := q} βT / (P.γT + q)) atTop (𝓝 0) := by
    have := (hsmall.comp hpop).mul hti
    simpa [Function.comp_def, transitIncidence, mul_comm, div_eq_mul_inv] using this
  have hc : Tendsto (fun q : ℝ => travel P * (q / (P.γT + q))) atTop (𝓝 (travel P)) := by
    have hv := ((hti.const_mul P.γT).const_sub 1).const_mul (travel P)
    simp only [mul_zero, sub_zero, mul_one] at hv
    refine hv.congr' (hq.mono fun q h => ?_)
    dsimp
    field_simp [show P.γT + q ≠ 0 by positivity]
    ring
  rw [isolated_eq]
  have he : cityDiagonal P - travel P = cityRemoval P := by simp [cityDiagonal]
  rw [← he, ← radiusFormula_zero_transit hb.le]
  have hlim := tendsto_radiusFormula (b := cityIncidence P β) hz tendsto_const_nhds hc
    (by rw [he]; exact hcity.ne')
  refine hlim.congr' (hq.mono fun q h => ?_)
  have hg := transitPopulation_pos hN {P with p := q} hA hμ hφ h
  exact (reproductionNumber_eq_formula hN {P with p := q} β βT hμ hγ hu h hγT hb
    (mul_nonneg (hβT _ hg).le hg.le)).symm

private lemma tendsto_fewTravellers {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hp : 0 < P.p)
    (hα : 0 ≤ P.α) (hγT : 0 ≤ P.γT) (hb : 0 < cityIncidence P β)
    (hβT : ∀ y ∈ Ioi 0, 0 < βT y)
    (hsmall : Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun q => reproductionNumber N {P with φ := q} β βT) (𝓝[>] 0)
      (𝓝 (isolatedReproductionNumber P β)) := by
  have hq : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have hq0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hcity : 0 < cityRemoval P := by unfold cityRemoval; positivity
  have hpop : Tendsto (fun q => transitPopulation N {P with φ := q}) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hq.mono fun q h => transitPopulation_pos hN _ hA hμ h hp⟩
    simpa [transitPopulation] using
      (((hq0.mul_const (N : ℝ)).mul_const P.A).div_const (P.p * P.μ))
  have hz : Tendsto (fun q => transitIncidence N {P with φ := q} βT / exitRate P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, transitIncidence, mul_comm] using
      (hsmall.comp hpop).div_const (exitRate P)
  have hu : Tendsto (fun q : ℝ => P.α * q) (𝓝[>] 0) (𝓝 0) := by simpa using hq0.const_mul P.α
  have hd := hu.const_add (cityRemoval P)
  have hc := hu.mul_const (P.p / exitRate P)
  simp only [add_zero] at hd
  simp only [zero_mul] at hc
  rw [isolated_eq, ← sub_zero (cityRemoval P), ← radiusFormula_zero_transit hb.le]
  refine (tendsto_radiusFormula hz hd hc (by simpa using hcity.ne')).congr' (hq.mono fun q h => ?_)
  have hg := transitPopulation_pos hN {P with φ := q} hA hμ h hp
  exact (reproductionNumber_eq_formula hN {P with φ := q} β βT hμ hγ (mul_nonneg hα h.le) hp hγT hb
    (mul_nonneg (hβT _ hg).le hg.le)).symm

private lemma tendsto_noInfectedTravellers {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hφ : 0 < P.φ) (hp : 0 < P.p) (hγT : 0 ≤ P.γT)
    (hb : 0 < cityIncidence P β) (hg : 0 ≤ transitIncidence N P βT) :
    Tendsto (fun a => reproductionNumber N {P with α := a} β βT) (𝓝[>] 0)
      (𝓝 (max (isolatedReproductionNumber P β) (transitIncidence N P βT / exitRate P))) := by
  have hq : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have hq0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hcity : 0 < cityRemoval P := by unfold cityRemoval; positivity
  have hu : Tendsto (fun q : ℝ => q * P.φ) (𝓝[>] 0) (𝓝 0) := by simpa using hq0.mul_const P.φ
  have hd := hu.const_add (cityRemoval P)
  have hc := hu.mul_const (P.p / exitRate P)
  simp only [add_zero] at hd
  simp only [zero_mul] at hc
  rw [isolated_eq, ← radiusFormula_zero_coupling _ _ hcity]
  refine (tendsto_radiusFormula tendsto_const_nhds hd hc (by simpa using hcity.ne')).congr'
    (hq.mono fun q h => ?_)
  exact (reproductionNumber_eq_formula hN {P with α := q} β βT hμ hγ
    (mul_nonneg h.le hφ.le) hp hγT hb hg).symm

private lemma tendsto_cleanTransit {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hu : 0 ≤ travel P) (hp : 0 < P.p) (hγT : 0 ≤ P.γT)
    (hb : 0 < cityIncidence P β) (hg : 0 ≤ transitIncidence N P βT) :
    Tendsto (fun ε => reproductionNumber N P β (fun y => ε * βT y)) (𝓝[>] 0)
      (𝓝 (cityIncidence P β / (cityDiagonal P - coupling P))) := by
  have hq : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have hq0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : 0 < exitRate P := by unfold exitRate; positivity
  have hdc : 0 < cityDiagonal P - coupling P := by
    rw [cityDiagonal_sub_coupling P ht.ne']
    unfold cityRemoval
    positivity
  have hz : Tendsto (fun q => q * transitIncidence N P βT / exitRate P) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hq0.mul_const (transitIncidence N P βT)).div_const (exitRate P)
  rw [← radiusFormula_zero_transit hb.le]
  refine (tendsto_radiusFormula hz tendsto_const_nhds tendsto_const_nhds hdc.ne').congr'
    (hq.mono fun q h => ?_)
  have he : transitIncidence N P (fun y => q * βT y) = q * transitIncidence N P βT := by
    simp [transitIncidence, mul_assoc]
  dsimp only
  rw [reproductionNumber_eq_formula hN _ _ _ hμ hγ hu hp hγT hb
    (by rw [he]; exact mul_nonneg h.le hg), he]

/-! ## Linearization at the disease-free equilibrium -/

private abbrev Site (N : ℕ) := Option (Fin N)

private abbrev Coordinate (N : ℕ) := Site N ⊕ (Site N ⊕ Site N)

private abbrev infected {N : ℕ} (k : Site N) : Coordinate N := .inl k

private abbrev recovered {N : ℕ} (k : Site N) : Coordinate N := .inr (.inl k)

private abbrev susceptible {N : ℕ} (k : Site N) : Coordinate N := .inr (.inr k)

/-- Put infectious coordinates first, followed by recovered and susceptible coordinates. -/
private noncomputable def flatten (N : ℕ) : State N ≃ₗᵢ[ℝ] (Coordinate N → ℝ) where
  toFun x := Sum.elim (x 1) (Sum.elim (x 2) (x 0))
  invFun y := ![fun k => y (susceptible k), fun k => y (infected k), fun k => y (recovered k)]
  left_inv x := by
    funext c k
    fin_cases c <;> rfl
  right_inv y := by
    funext i
    rcases i with k | (k | k) <;> rfl
  map_add' x y := by
    funext i
    rcases i with k | (k | k) <;> rfl
  map_smul' a x := by
    funext i
    rcases i with k | (k | k) <;> rfl
  norm_map' x := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      rintro (k | (k | k))
      · exact (norm_le_pi_norm (x 1) k).trans (norm_le_pi_norm x 1)
      · exact (norm_le_pi_norm (x 2) k).trans (norm_le_pi_norm x 2)
      · exact (norm_le_pi_norm (x 0) k).trans (norm_le_pi_norm x 0)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro c
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro k
      fin_cases c
      · exact norm_le_pi_norm (Sum.elim (x 1) (Sum.elim (x 2) (x 0))) (susceptible k)
      · exact norm_le_pi_norm (Sum.elim (x 1) (Sum.elim (x 2) (x 0))) (infected k)
      · exact norm_le_pi_norm (Sum.elim (x 1) (Sum.elim (x 2) (x 0))) (recovered k)

@[local simp] private lemma flatten_infected {N : ℕ} (x : State N) (k : Site N) :
    flatten N x (infected k) = x 1 k := rfl

@[local simp] private lemma flatten_recovered {N : ℕ} (x : State N) (k : Site N) :
    flatten N x (recovered k) = x 2 k := rfl

@[local simp] private lemma flatten_susceptible {N : ℕ} (x : State N) (k : Site N) :
    flatten N x (susceptible k) = x 0 k := rfl

@[local simp] private lemma unflatten_infected {N : ℕ} (x : Coordinate N → ℝ) (k : Site N) :
    (flatten N).symm x 1 k = x (infected k) := rfl

@[local simp] private lemma unflatten_recovered {N : ℕ} (x : Coordinate N → ℝ) (k : Site N) :
    (flatten N).symm x 2 k = x (recovered k) := rfl

@[local simp] private lemma unflatten_susceptible {N : ℕ} (x : Coordinate N → ℝ) (k : Site N) :
    (flatten N).symm x 0 k = x (susceptible k) := rfl

private lemma flatten_norm_sub {N : ℕ} (x y : State N) :
    ‖flatten N x - flatten N y‖ = ‖x - y‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma nonneg_flatten_iff {N : ℕ} {x : State N} :
    (∀ i, 0 ≤ flatten N x i) ↔ IsPhysical x := by
  constructor
  · intro h c k
    fin_cases c
    · exact h (susceptible k)
    · exact h (infected k)
    · exact h (recovered k)
  · rintro h (k | (k | k))
    · exact h 1 k
    · exact h 2 k
    · exact h 0 k

private noncomputable def flatField {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (x : Coordinate N → ℝ) : Coordinate N → ℝ :=
  flatten N (field P β βT ((flatten N).symm x))

private noncomputable def incidenceRate {N : ℕ} (β βT : ℝ → ℝ)
    (x : Coordinate N → ℝ) (k : Site N) : ℝ :=
  (match k with | none => βT | some _ => β)
    (x (susceptible k) + x (infected k) + x (recovered k)) * x (susceptible k)

private noncomputable def recoveryFlow {N : ℕ} (P : Params) : Matrix (Site N) (Site N) ℝ :=
  -arrow (P.ηT + P.p) (P.η + P.μ + P.φ) P.φ P.p

private noncomputable def susceptibleFlow {N : ℕ} (P : Params) : Matrix (Site N) (Site N) ℝ :=
  -arrow P.p (P.μ + P.φ) P.φ P.p

private noncomputable def recoveryRates {N : ℕ} (P : Params) (k : Site N) : ℝ :=
  match k with | none => P.γT | some _ => P.γ

private noncomputable def waningRates {N : ℕ} (P : Params) (k : Site N) : ℝ :=
  match k with | none => P.ηT | some _ => P.η

private noncomputable def recruitment {N : ℕ} (P : Params) (k : Site N) : ℝ :=
  match k with | none => 0 | some _ => P.A

private lemma flatField_infected {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (x : Coordinate N → ℝ) (k : Site N) :
    flatField P β βT x (infected k) =
      incidenceRate β βT x k * x (infected k) -
        (nextGenV N P *ᵥ (fun j => x (infected j))) k := by
  rw [nextGenV_eq_arrow]
  cases k <;>
    simp [flatField, incidenceRate, field, population, arrow_mulVec_none,
      arrow_mulVec_some, exitRate, cityDiagonal, cityRemoval, travel] <;> ring

private lemma flatField_recovered {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (x : Coordinate N → ℝ) (k : Site N) :
    flatField P β βT x (recovered k) =
      recoveryRates P k * x (infected k) +
        (recoveryFlow P *ᵥ (fun j => x (recovered j))) k := by
  cases k <;>
    simp [flatField, field, recoveryFlow, recoveryRates, arrow_mulVec_none,
      arrow_mulVec_some, Matrix.neg_mulVec] <;> ring

private lemma flatField_susceptible {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (x : Coordinate N → ℝ) (k : Site N) :
    flatField P β βT x (susceptible k) =
      recruitment P k - incidenceRate β βT x k * x (infected k) +
        waningRates P k * x (recovered k) +
          (susceptibleFlow P *ᵥ (fun j => x (susceptible j))) k := by
  cases k <;>
    simp [flatField, field, population, incidenceRate, recruitment, waningRates,
      susceptibleFlow, arrow_mulVec_none, arrow_mulVec_some, Matrix.neg_mulVec] <;> ring

private lemma incidenceRate_dfe {N : ℕ} (P : Params) (β βT : ℝ → ℝ) (k : Site N) :
    incidenceRate β βT (flatten N (dfe N P)) k = nextGenF N P β βT k k := by
  cases k <;> simp [incidenceRate, flatten, dfe, nextGenF]

private lemma dfe_physical {N : ℕ} (P : Params) (hA : 0 ≤ P.A) (hμ : 0 ≤ P.μ)
    (hφ : 0 ≤ P.φ) (hp : 0 ≤ P.p) : IsPhysical (dfe N P) := by
  intro c k
  fin_cases c
  · cases k
    · change 0 ≤ transitPopulation N P
      unfold transitPopulation
      positivity
    · exact div_nonneg hA hμ
  · exact le_rfl
  · exact le_rfl

private lemma field_dfe {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hμ : 0 < P.μ) (hp : 0 < P.p) :
    field P β βT (dfe N P) = 0 := by
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  funext c k
  have h₀ : field P β βT (dfe N P) 0 k = 0 := by
    cases k <;>
      simp only [field, dfe, transitPopulation, cons_val_zero, cons_val_one, cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, cons_val_succ, Pi.zero_apply, mul_zero,
        sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    all_goals (field_simp; ring)
  have h₁ : field P β βT (dfe N P) 1 k = 0 := by cases k <;> simp [field, dfe]
  have h₂ : field P β βT (dfe N P) 2 k = 0 := by cases k <;> simp [field, dfe]
  fin_cases c
  · exact h₀
  · exact h₁
  · exact h₂

private lemma incidenceRate_contDiffAt {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (hc : ContDiffAt ℝ 1 β (P.A / P.μ)) (ht : ContDiffAt ℝ 1 βT (transitPopulation N P))
    (k : Site N) :
    ContDiffAt ℝ 1 (fun x => incidenceRate β βT x k) (flatten N (dfe N P)) := by
  let e := flatten N (dfe N P)
  let pop := fun x : Coordinate N → ℝ => x (susceptible k) + x (infected k) + x (recovered k)
  have hpop : ContDiffAt ℝ 1 pop e := by unfold pop; fun_prop
  have hcontact : ContDiffAt ℝ 1 (match k with | none => βT | some _ => β) (pop e) := by
    cases k <;> simpa [e, pop, dfe, flatten] using (by first | exact ht | exact hc)
  exact (hcontact.comp e hpop).mul (by fun_prop)

private lemma flatField_contDiffAt {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (hc : ContDiffAt ℝ 1 β (P.A / P.μ)) (ht : ContDiffAt ℝ 1 βT (transitPopulation N P)) :
    ContDiffAt ℝ 1 (flatField (N := N) P β βT) (flatten N (dfe N P)) := by
  apply contDiffAt_pi.2
  intro i
  rcases i with k | (k | k)
  · simp only [flatField_infected]
    have := incidenceRate_contDiffAt P β βT hc ht k
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  · simp only [flatField_recovered, Matrix.mulVec, dotProduct]
    fun_prop
  · simp only [flatField_susceptible]
    have := incidenceRate_contDiffAt P β βT hc ht k
    simp only [Matrix.mulVec, dotProduct]
    fun_prop

private lemma flatField_boundary {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 ≤ P.A) (hγ : 0 ≤ P.γ) (hη : 0 ≤ P.η) (hφ : 0 ≤ P.φ)
    (hu : 0 ≤ travel P) (hp : 0 ≤ P.p) (hγT : 0 ≤ P.γT) (hηT : 0 ≤ P.ηT)
    (x : Coordinate N → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Coordinate N) (hi : x i = 0) :
    0 ≤ flatField P β βT x i := by
  have hpN := div_nonneg hp (Nat.cast_nonneg (α := ℝ) N)
  have hs (c : Site N → Coordinate N) : 0 ≤ ∑ j : Fin N, x (c (some j)) :=
    Finset.sum_nonneg fun _ _ => hx _
  rcases i with k | (k | k)
  · rw [flatField_infected, nextGenV_eq_arrow]
    cases k
    · simp only [arrow_mulVec_none, hi, mul_zero, zero_sub, neg_neg]
      exact mul_nonneg hu (hs infected)
    · simp only [arrow_mulVec_some, hi, mul_zero, zero_sub, neg_neg]
      exact mul_nonneg hpN (hx _)
  · rw [flatField_recovered]
    cases k
    · simp only [recoveryRates, recoveryFlow, neg_mulVec, Pi.neg_apply, arrow_mulVec_none,
        hi, mul_zero, zero_sub, neg_neg]
      exact add_nonneg (mul_nonneg hγT (hx _)) (mul_nonneg hφ (hs recovered))
    · simp only [recoveryRates, recoveryFlow, neg_mulVec, Pi.neg_apply, arrow_mulVec_some,
        hi, mul_zero, zero_sub, neg_neg]
      exact add_nonneg (mul_nonneg hγ (hx _)) (mul_nonneg hpN (hx _))
  · rw [flatField_susceptible]
    cases k
    · simp only [recruitment, incidenceRate, hi, mul_zero, zero_mul, sub_zero, zero_add,
        waningRates, susceptibleFlow, neg_mulVec, Pi.neg_apply, arrow_mulVec_none, zero_sub,
        neg_neg]
      exact add_nonneg (mul_nonneg hηT (hx _)) (mul_nonneg hφ (hs susceptible))
    · simp only [recruitment, incidenceRate, hi, mul_zero, zero_mul, sub_zero, waningRates,
        susceptibleFlow, neg_mulVec, Pi.neg_apply, arrow_mulVec_some, zero_sub, neg_neg]
      exact add_nonneg (add_nonneg hA (mul_nonneg hη (hx _))) (mul_nonneg hpN (hx _))

private noncomputable def infectedCoupling {N : ℕ} (P : Params) (β βT : ℝ → ℝ) :
    Matrix (Site N ⊕ Site N) (Site N) ℝ :=
  fun i j => match i with
    | .inl k => diagonal (recoveryRates P) k j
    | .inr k => -nextGenF N P β βT k j

private noncomputable def uninfectedFlow {N : ℕ} (P : Params) :
    Matrix (Site N ⊕ Site N) (Site N ⊕ Site N) ℝ :=
  fromBlocks (recoveryFlow P) 0 (diagonal (waningRates P)) (susceptibleFlow P)

private noncomputable def jacobian {N : ℕ} (P : Params) (β βT : ℝ → ℝ) :
    Matrix (Coordinate N) (Coordinate N) ℝ :=
  fromBlocks (nextGenF N P β βT - nextGenV N P) 0 (infectedCoupling P β βT) (uninfectedFlow P)

private lemma jacobian_hurwitz {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hη : 0 ≤ P.η) (hφ : 0 < P.φ)
    (hu : 0 ≤ travel P) (hp : 0 < P.p) (hγT : 0 ≤ P.γT) (hηT : 0 ≤ P.ηT)
    (hb : 0 ≤ cityIncidence P β) (hg : 0 ≤ transitIncidence N P βT)
    (hR : reproductionNumber N P β βT < 1) :
    (jacobian (N := N) P β βT).IsHurwitz := by
  have hF : ∀ i j, 0 ≤ nextGenF N P β βT i j := by
    intro i j
    rw [nextGenF, diagonal_apply]
    split_ifs
    · cases i
      · exact hg
      · exact hb
    · exact le_rfl
  have hV := nextGenV_isNonsingularMMatrix hN P hμ hγ hu hp hγT
  have hs : 0 < P.μ + P.φ := by positivity
  refine isHurwitz_fromBlocks_zero₁₂_iff.2
    ⟨(isHurwitz_sub_iff_R0_lt_one hF hV).2 hR, isHurwitz_fromBlocks_zero₁₂_iff.2 ⟨?_, ?_⟩⟩
  · apply (arrow_hurwitz_iff hN hφ.le hp).2
    have hr : 0 < P.η + P.μ + P.φ := by positivity
    have ht : 0 < P.ηT + P.p := by positivity
    refine ⟨ht, hr, ?_⟩
    have h₁ := mul_pos hp (show 0 < P.η + P.μ by positivity)
    have h₂ := mul_nonneg hηT hr.le
    nlinarith
  · apply (arrow_hurwitz_iff hN hφ.le hp).2
    exact ⟨hp, hs, by nlinarith [mul_pos hp hμ]⟩

private lemma flatField_hasFDerivAt {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (hc : ContDiffAt ℝ 1 β (P.A / P.μ)) (ht : ContDiffAt ℝ 1 βT (transitPopulation N P))
    (he : field P β βT (dfe N P) = 0) :
    HasFDerivAt (flatField P β βT)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian P β βT)))
      (flatten N (dfe N P)) := by
  let e := flatten N (dfe N P)
  let J := jacobian (N := N) P β βT
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' J)
  let E (x : Coordinate N → ℝ) (k : Site N) :=
    (incidenceRate β βT x k - incidenceRate β βT e k) * x (infected k)
  let rem (x : Coordinate N → ℝ) : Coordinate N → ℝ :=
    Sum.elim (E x) (Sum.elim 0 (fun k => -E x k))
  have hI (k : Site N) : e (infected k) = 0 := rfl
  have hrem (k : Site N) : HasFDerivAt (𝕜 := ℝ) (fun x => E x k) 0 e := by
    have hd := (incidenceRate_contDiffAt P β βT hc ht k).differentiableAt (by norm_num)
    have h := (hd.hasFDerivAt.sub_const (incidenceRate β βT e k)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (infected k) e)
    change HasFDerivAt (fun x => E x k)
      ((incidenceRate β βT e k - incidenceRate β βT e k) •
        (ContinuousLinearMap.proj (infected k)) +
        e (infected k) • fderiv ℝ (fun x => incidenceRate β βT x k) e) e at h
    simpa only [sub_self, hI, zero_smul, add_zero] using h
  have hrem' : HasFDerivAt (𝕜 := ℝ) rem 0 e := by
    apply hasFDerivAt_pi'.2
    rintro (k | (k | k))
    · simpa [rem] using hrem k
    · simpa [rem] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) e)
    · have hneg := (hrem k).neg
      change HasFDerivAt (fun x => -E x k) _ e at hneg
      simpa only [rem, Sum.elim_inr, neg_zero, ContinuousLinearMap.comp_zero] using hneg
  have hlinear : HasFDerivAt (fun x => L (x - e)) L e := by
    simpa using L.hasFDerivAt.comp e ((hasFDerivAt_id e).sub_const e)
  have hsum := hlinear.add hrem'
  rw [add_zero] at hsum
  convert hsum using 1
  funext x i
  change flatField P β βT x i = (J *ᵥ (x - e)) i + rem x i
  have hR (k : Site N) : e (recovered k) = 0 := rfl
  have hF (v : Site N → ℝ) (k : Site N) :
      (nextGenF N P β βT *ᵥ v) k = incidenceRate β βT e k * v k := by
    rw [incidenceRate_dfe]
    simp only [nextGenF, mulVec_diagonal, diagonal_apply_eq]
  let v := x - e
  have hJv : J *ᵥ v =
      Sum.elim ((nextGenF N P β βT - nextGenV N P) *ᵥ (v ∘ Sum.inl))
        (infectedCoupling P β βT *ᵥ (v ∘ Sum.inl) + uninfectedFlow P *ᵥ (v ∘ Sum.inr)) := by
    change fromBlocks (nextGenF N P β βT - nextGenV N P) 0
      (infectedCoupling P β βT) (uninfectedFlow P) *ᵥ v = _
    rw [Matrix.fromBlocks_mulVec, zero_mulVec, add_zero]
  have hUv : uninfectedFlow P *ᵥ (v ∘ Sum.inr) =
      Sum.elim (recoveryFlow P *ᵥ (fun k => v (recovered k)))
        (diagonal (waningRates P) *ᵥ (fun k => v (recovered k)) +
          susceptibleFlow P *ᵥ (fun k => v (susceptible k))) := by
    unfold uninfectedFlow
    rw [Matrix.fromBlocks_mulVec, zero_mulVec, add_zero]
    rfl
  have hI' : (v ∘ Sum.inl) = fun k => x (infected k) := by
    funext k
    simp only [v, Function.comp_apply, Pi.sub_apply, hI, sub_zero]
  have hR' : (fun k => v (recovered k)) = fun k => x (recovered k) := by
    funext k
    simp only [v, Pi.sub_apply, hR, sub_zero]
  change flatField P β βT x i = (J *ᵥ v) i + rem x i
  rw [hJv, hI', hUv, hR']
  rcases i with k | (k | k)
  · simp only [Sum.elim_inl, sub_mulVec, Pi.sub_apply, hF, rem, E, flatField_infected]
    ring
  · have hC : (infectedCoupling P β βT *ᵥ (fun j => x (infected j))) (Sum.inl k) =
        recoveryRates P k * x (infected k) := by
      change (diagonal (recoveryRates P) *ᵥ (fun j => x (infected j))) k = _
      exact mulVec_diagonal _ _ _
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, hC, rem, Pi.zero_apply, add_zero,
      flatField_recovered]
  · have he₀ : flatField P β βT e (susceptible k) = 0 := by simp [flatField, e, he]
    rw [flatField_susceptible] at he₀
    simp only [hI, hR, mul_zero, sub_zero, add_zero] at he₀
    have hC : (infectedCoupling P β βT *ᵥ (fun j => x (infected j))) (Sum.inr k) =
        -(incidenceRate β βT e k * x (infected k)) := by
      change ((-nextGenF N P β βT) *ᵥ (fun j => x (infected j))) k = _
      rw [neg_mulVec, Pi.neg_apply, hF]
    simp only [Sum.elim_inr, Pi.add_apply, hC, mulVec_diagonal, v, Pi.sub_apply,
      rem, E, flatField_susceptible]
    have hv : (fun j => x (susceptible j) - e (susceptible j)) =
        (fun j => x (susceptible j)) - (fun j => e (susceptible j)) := rfl
    rw [hv, Matrix.mulVec_sub, Pi.sub_apply]
    linear_combination he₀

/-! ## Physical solution segments and threshold behavior -/

open Metric
open MathlibExt.Analysis.ODE.LinearizedStability
open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_global_exists_of_global_lipschitz)

/-- Extend a field near a nonnegative equilibrium while preserving the boundary sign. -/
private lemma exists_boundary_preserving_extension {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ι → ℝ} {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hf : f e = 0)
    (hC : ContDiffAt ℝ 1 f e)
    (hbd : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i = 0 → 0 ≤ f x i) :
    ∃ ρ > 0, ∃ K : ℝ≥0, ∃ g : (ι → ℝ) → ι → ℝ,
      LipschitzWith K g ∧ EqOn f g (closedBall e ρ) ∧
      ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i = 0 → 0 ≤ g x i := by
  obtain ⟨r, hr, K, g₀, hg₀, hfg₀⟩ := exists_lipschitzWith_eqOn_closedBall hC
  have hlohi (i : ι) : e i - r ≤ e i + r := by linarith
  let clip (x : ι → ℝ) (i : ι) : ℝ := projIcc (e i - r) (e i + r) (hlohi i) (x i)
  have hclip (x : ι → ℝ) : clip x ∈ closedBall e r := by
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have h := (projIcc (e i - r) (e i + r) (hlohi i) (x i)).property
    change e i - r ≤ clip x i ∧ clip x i ≤ e i + r at h
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hclipEq {x : ι → ℝ} (hx : x ∈ closedBall e r) : clip x = x := by
    funext i
    rw [mem_closedBall, dist_pi_le_iff hr.le] at hx
    have hi := hx i
    rw [Real.dist_eq, abs_le] at hi
    exact congrArg Subtype.val (projIcc_of_mem (hlohi i) ⟨by linarith [hi.1], by linarith [hi.2]⟩)
  have hclipLip : LipschitzWith 1 clip := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    exact ((LipschitzWith.projIcc (hlohi i)).dist_le_mul (x i) (y i)).trans
      (by simpa using dist_le_pi_dist x y i)
  let g₁ := g₀ ∘ clip
  have hg₁ : LipschitzWith K g₁ := by simpa using hg₀.comp hclipLip
  have hEq₁ : EqOn f g₁ (closedBall e r) := fun x hx => by
    simpa only [g₁, Function.comp_apply, hclipEq hx] using hfg₀ hx
  have hzero : g₁ e = 0 := (hEq₁ (mem_closedBall_self hr.le)).symm.trans hf
  let g (x : ι → ℝ) (i : ι) := if 0 < e i then max (g₁ x i) (-x i) else g₁ x i
  have heval (i : ι) : LipschitzWith 1 (fun x : ι → ℝ => x i) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_le_pi_dist x y i
  have hcoord (i : ι) : LipschitzWith K (fun x => g₁ x i) := by
    simpa only [Function.comp_def, one_mul] using (heval i).comp hg₁
  have hg : LipschitzWith (max K 1) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have hi : LipschitzWith (max K 1) (fun x => g x i) := by
      by_cases h : 0 < e i
      · have hneg : LipschitzWith 1 (fun x : ι → ℝ => -x i) :=
          LipschitzWith.of_dist_le_mul fun x y => by simpa using (heval i).dist_le_mul x y
        simpa [g, h] using ((hcoord i).weaken (le_max_left K 1)).max
          (hneg.weaken (le_max_right K 1))
      · simpa [g, h] using (hcoord i).weaken (le_max_left K 1)
    exact hi.dist_le_mul x y
  have hnear (i : ι) : ∀ᶠ x in 𝓝 e, g x i = g₁ x i := by
    by_cases h : 0 < e i
    · have hlt : -(e i) < g₁ e i := by simpa [hzero] using neg_neg_of_pos h
      have hneg : Continuous (fun x : ι → ℝ => -x i) := (heval i).continuous.neg
      filter_upwards [hneg.continuousAt.eventually_lt (hcoord i).continuous.continuousAt hlt]
        with x hx
      simp [g, h, max_eq_left hx.le]
    · exact Eventually.of_forall fun x => by simp [g, h]
  have hlocal : ∀ᶠ x in 𝓝 e, g x = g₁ x := by
    filter_upwards [Filter.eventually_all.2 hnear] with x hx using funext hx
  have hmem : {x | x ∈ closedBall e r ∧ g x = g₁ x} ∈ 𝓝 e :=
    inter_mem (closedBall_mem_nhds e hr) hlocal
  obtain ⟨ρ, hρ, hsubset⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ρ / 2, by positivity, max K 1, g, hg, ?_, ?_⟩
  · intro x hx
    have h := hsubset (closedBall_subset_ball (by linarith) hx)
    exact (hEq₁ h.1).trans h.2.symm
  · intro x hx i hi
    by_cases h : 0 < e i
    · simp [g, h, hi]
    · have hei : e i = 0 := le_antisymm (le_of_not_gt h) (he i)
      have hclip₀ : clip x i = 0 := by
        change max (e i - r) (min (e i + r) (x i)) = 0
        simp [hei, hi, hr.le]
      have hclip₁ (j : ι) : 0 ≤ clip x j := by
        change 0 ≤ max (e j - r) (min (e j + r) (x j))
        exact (le_min (by linarith [he j]) (hx j)).trans (le_max_right _ _)
      rw [show g x i = g₁ x i by simp [g, h]]
      exact (hbd (clip x) hclip₁ i hclip₀).trans_eq
        (congr_fun (hfg₀ (hclip x)) i)

private lemma stays_within_radius {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {e : E}
    {T r : ℝ} (hx : ContinuousOn x (Icc 0 T)) (h₀ : ‖x 0 - e‖ ≤ r)
    (hstrict : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ‖x s - e‖ ≤ r) → ‖x t - e‖ < r) :
    ∀ t ∈ Icc 0 T, ‖x t - e‖ ≤ r := by
  let S := {t : ℝ | ‖x t - e‖ ≤ r}
  have hc : ContinuousOn (fun t => ‖x t - e‖) (Icc 0 T) := (hx.sub continuousOn_const).norm
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    simpa only [S, ← Set.Iic_def, Set.preimage_ofPred_eq, Set.inter_comm] using
      hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r))
  apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
  intro t ht hprev
  have ht' := Ico_subset_Icc_self ht
  have hlt := hstrict t ht' hprev
  have hsub : 𝓝[>] t ≤ 𝓝[Icc 0 T] t := by
    apply le_inf nhdsWithin_le_nhds
    rw [le_principal_iff]
    have hh : Icc t T ∈ 𝓝[≥] t := Icc_mem_nhdsGE ht.2
    have hh' : Icc t T ∈ 𝓝[>] t := nhdsWithin_mono _ Ioi_subset_Ici_self hh
    exact mem_of_superset hh' (Icc_subset_Icc_left ht.1)
  exact (((hc t ht').eventually (gt_mem_nhds hlt)).filter_mono hsub).mono fun s hs => hs.le

private lemma eqOn_Icc_of_eqOn_field {ι : Type*} [Fintype ι]
    {f g : (ι → ℝ) → ι → ℝ} {K : ℝ≥0} {x y : ℝ → ι → ℝ} {T : ℝ}
    (hg : LipschitzWith K g) (hx : IsIntegralCurveOn x (fun _ => f) (Icc 0 T))
    (hy : ∀ t, HasDerivAt y (g (y t)) t) (h₀ : x 0 = y 0)
    (hfg : ∀ t ∈ Icc 0 T, f (x t) = g (x t)) : EqOn x y (Icc 0 T) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ)
    (fun _ _ => hg.lipschitzOnWith) hx.continuousOn ?_ (fun _ _ => mem_univ _)
    (fun t _ => (hy t).continuousAt.continuousWithinAt)
    (fun t _ => (hy t).hasDerivWithinAt) (fun _ _ => mem_univ _) h₀
  intro t ht
  have hd := hx t (Ico_subset_Icc_self ht)
  change HasDerivWithinAt x (f (x t)) (Icc 0 T) t at hd
  rw [hfg t (Ico_subset_Icc_self ht)] at hd
  exact hd.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

private lemma flatten_integralCurveOn_iff {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    (x : ℝ → State N) (s : Set ℝ) :
    IsIntegralCurveOn (fun t => flatten N (x t)) (fun _ => flatField P β βT) s ↔
      IsIntegralCurveOn x (fun _ => field P β βT) s := by
  let L := (flatten N).toLinearIsometry.toContinuousLinearMap
  let M := (flatten N).symm.toLinearIsometry.toContinuousLinearMap
  constructor
  · intro h t ht
    simpa [L, M, flatField, Function.comp_def] using M.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  · intro h t ht
    simpa [L, flatField, Function.comp_def] using L.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

private lemma stable_of_hurwitz {N : ℕ} (P : Params) (β βT : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {K : ℝ≥0} {g : (Coordinate N → ℝ) → Coordinate N → ℝ}
    (hLip : LipschitzWith K g)
    (hEq : EqOn (flatField P β βT) g (closedBall (flatten N (dfe N P)) ρ))
    (hbd : ∀ x : Coordinate N → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i = 0 → 0 ≤ g x i)
    (hf : field P β βT (dfe N P) = 0)
    (hJ : (jacobian (N := N) P β βT).IsHurwitz)
    (hd : HasFDerivAt (flatField P β βT)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian P β βT))) (flatten N (dfe N P))) :
    IsLocallyAsymptoticallyStable (field P β βT) (dfe N P) := by
  let e := flatten N (dfe N P)
  have hg : g e = 0 := by
    rw [← hEq (mem_closedBall_self hρ.le)]
    simp [flatField, hf]
  have hfg : g =ᶠ[𝓝 e] flatField P β βT :=
    Filter.mem_of_superset (closedBall_mem_nhds e hρ) fun _ hx => (hEq hx).symm
  obtain ⟨r, C, a, hr, hC, ha, hdec⟩ :=
    globalSolution_decay_of_hasFDerivAt hg (hd.congr_of_eventuallyEq hfg) hJ
  let δ := min r (ρ / (2 * (C + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmake (y₀ : Coordinate N → ℝ) (hy₀ : ‖y₀ - e‖ < δ) :
      ∃ y : ℝ → Coordinate N → ℝ, y 0 = y₀ ∧
        (∀ t, HasDerivAt y (g (y t)) t) ∧
        ∀ t ≥ 0, ‖y t - e‖ ≤ C * Real.exp (-(a * t)) * ‖y₀ - e‖ := by
    obtain ⟨y, hy, -⟩ := ode_global_exists_of_global_lipschitz (fun _ => g) 0 y₀ K
      (hLip.continuous.comp continuous_snd) fun _ => hLip
    refine ⟨y, hy.1, hy.2, fun t ht => ?_⟩
    rw [← hy.1]
    exact hdec y (fun s _ => hy.2 s) (by rw [hy.1]; exact hy₀.trans_le (min_le_left _ _)) t ht
  have hsmall {y₀ : Coordinate N → ℝ} (hy₀ : ‖y₀ - e‖ < δ) :
      C * ‖y₀ - e‖ < ρ / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).1
      (hy₀.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg (y₀ - e)]
  have hExp {t : ℝ} (ht : 0 ≤ t) : Real.exp (-(a * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le ht))
  have hseg (x : ℝ → Coordinate N → ℝ) (T : ℝ)
      (hx : IsIntegralCurveOn x (fun _ => flatField P β βT) (Icc 0 T))
      (hx₀ : ‖x 0 - e‖ < δ) :
      ∀ t ∈ Icc 0 T, ‖x t - e‖ ≤ C * Real.exp (-(a * t)) * ‖x 0 - e‖ := by
    obtain ⟨y, hy₀, hy, hydec⟩ := hmake (x 0) hx₀
    have hbound (t : ℝ) (ht : 0 ≤ t) : ‖y t - e‖ < ρ / 2 := by
      apply (hydec t ht).trans_lt
      calc C * Real.exp (-(a * t)) * ‖x 0 - e‖ ≤ C * ‖x 0 - e‖ := by
            have h := mul_le_mul_of_nonneg_left (hExp ht) hC.le
            simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (x 0 - e))
        _ < ρ / 2 := hsmall hx₀
    have hstay : ∀ t ∈ Icc 0 T, ‖x t - e‖ ≤ ρ / 2 := by
      apply stays_within_radius hx.continuousOn (by simpa [hy₀] using (hbound 0 le_rfl).le)
      intro t ht hprev
      have hfg' (s : ℝ) (hs : s ∈ Icc 0 t) : flatField P β βT (x s) = g (x s) :=
        hEq (by rw [mem_closedBall, dist_eq_norm]; linarith [hprev s hs])
      have heq := eqOn_Icc_of_eqOn_field hLip (hx.mono (Icc_subset_Icc_right ht.2))
        hy hy₀.symm hfg'
      rw [heq ⟨ht.1, le_rfl⟩]
      exact hbound t ht.1
    have heq := eqOn_Icc_of_eqOn_field hLip hx hy hy₀.symm fun s hs =>
      hEq (by rw [mem_closedBall, dist_eq_norm]; linarith [hstay s hs])
    intro t ht
    rw [heq ht]
    exact hydec t ht.1
  refine ⟨?_, δ, hδ, ?_⟩
  · intro ε hε
    refine ⟨min δ (ε / (C + 1)), by positivity, fun T _ x hx hinit t ht => ?_⟩
    have hinit' : ‖flatten N (x 0) - e‖ < min δ (ε / (C + 1)) := by
      simpa only [e, flatten_norm_sub] using hinit
    have hh := hseg (fun s => flatten N (x s)) T
      ((flatten_integralCurveOn_iff P β βT x _).2 hx.1) (hinit'.trans_le (min_le_left _ _))
      t ht
    have hsmall' := (lt_div_iff₀ (show 0 < C + 1 by positivity)).1
      (hinit'.trans_le (min_le_right _ _))
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hExp ht.1) hC.le) (norm_nonneg (flatten N (x 0) - e))
    rw [mul_one] at hprod
    rw [← flatten_norm_sub (x t) (dfe N P)]
    nlinarith [norm_nonneg (flatten N (x 0) - e)]
  · intro x₀ hphys hnear
    have hnear' : ‖flatten N x₀ - e‖ < δ := by simpa only [e, flatten_norm_sub] using hnear
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy₀, hy, hdy⟩ := hmake (flatten N x₀) hnear'
      let x (t : ℝ) := (flatten N).symm (y t)
      have hxy (t : ℝ) : flatten N (x t) = y t := (flatten N).apply_symm_apply _
      have hyphys := MetaMathlibExt.orthant_invariant_of_boundary_nonneg
        hLip.locallyLipschitz hbd (convex_Ici (0 : ℝ)) (fun t _ => hy t)
        (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (by rw [hy₀]; exact nonneg_flatten_iff.2 hphys)
      refine ⟨x, by simp [x, hy₀], ?_, fun t ht => nonneg_flatten_iff.1
        (by rw [hxy]; exact hyphys t ht ht)⟩
      apply (flatten_integralCurveOn_iff P β βT x _).1
      intro t ht
      have hbound : ‖y t - e‖ ≤ C * ‖flatten N x₀ - e‖ := by
        apply (hdy t ht).trans
        have h := mul_le_mul_of_nonneg_left (hExp ht) hC.le
        simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (flatten N x₀ - e))
      have hEq' := hEq (x := y t) (by
        rw [mem_closedBall, dist_eq_norm]
        linarith [hbound, hsmall hnear'])
      have hxy' : (fun t => flatten N (x t)) = y := funext hxy
      change HasDerivWithinAt (fun t => flatten N (x t))
        (flatField P β βT (flatten N (x t))) (Ici 0) t
      rw [hxy', hxy, hEq']
      exact (hy t).hasDerivWithinAt
    · intro x hx₀ hx
      have hconv : Tendsto (fun t => C * Real.exp (-(a * t)) * ‖x₀ - dfe N P‖)
          atTop (𝓝 0) := by
        have he := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
        simpa [neg_mul, mul_zero, zero_mul] using (he.const_mul C).mul_const ‖x₀ - dfe N P‖
      apply tendsto_iff_dist_tendsto_zero.2
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hconv
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have happly := hseg (fun s => flatten N (x s)) t
        ((flatten_integralCurveOn_iff P β βT x _).2
          (hx.1.mono fun _ h => h.1))
        (by simpa only [hx₀] using hnear') t ⟨ht, le_rfl⟩
      simpa only [dist_eq_norm, e, flatten_norm_sub, hx₀] using happly

private lemma unstable_of_one_lt {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hu : 0 ≤ travel P) (hp : 0 < P.p) (hγT : 0 ≤ P.γT)
    (hb : 0 ≤ cityIncidence P β) (hg : 0 ≤ transitIncidence N P βT)
    (hc : ContDiffAt ℝ 1 β (P.A / P.μ)) (ht : ContDiffAt ℝ 1 βT (transitPopulation N P))
    (he : IsPhysical (dfe N P)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {K : ℝ≥0} {g : (Coordinate N → ℝ) → Coordinate N → ℝ}
    (hLip : LipschitzWith K g)
    (hEq : EqOn (flatField P β βT) g (closedBall (flatten N (dfe N P)) ρ₀))
    (hbd : ∀ x : Coordinate N → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i = 0 → 0 ≤ g x i)
    (hR : 1 < reproductionNumber N P β βT) :
    IsUnstable (field P β βT) (dfe N P) := by
  let e := flatten N (dfe N P)
  let A := exitRate P - transitIncidence N P βT
  let D := cityDiagonal P - cityIncidence P β
  let r := growth A D (travel P * P.p)
  let w := r + A
  have hF : ∀ i j, 0 ≤ nextGenF N P β βT i j := by
    intro i j
    rw [nextGenF, diagonal_apply]
    split_ifs
    · cases i
      · exact hg
      · exact hb
    · exact le_rfl
  have hV := nextGenV_isNonsingularMMatrix hN P hμ hγ hu hp hγT
  have harr : nextGenF N P β βT - nextGenV N P = -arrow A D (travel P) P.p := by
    simpa [A, D] using scaled_F_sub_V (N := N) P β βT 1
  have hr : 0 < r := by
    obtain ⟨ξ, hξ, hξpos⟩ := (exists_re_pos_iff_one_lt_R0 hF hV).2 hR
    rw [harr] at hξ
    exact hξpos.trans_le (arrow_spectrum_le_growth hN (mul_nonneg hu hp.le) hξ)
  obtain ⟨ha, -, hpencil⟩ := growth_spec A D (mul_nonneg hu hp.le)
  have hw : 0 ≤ w := by
    change -A ≤ r at ha
    dsimp only [w]
    linarith
  let weight (y : Coordinate N → ℝ) := P.p * y (infected none) + w * ∑ j : Fin N,
    y (infected (some j))
  have hRate (k : Site N) : ∀ᶠ x in 𝓝 e,
      incidenceRate β βT e k - r / 2 < incidenceRate β βT x k :=
    (incidenceRate_contDiffAt P β βT hc ht k).continuousAt.eventually
      (lt_mem_nhds (sub_lt_self (incidenceRate β βT e k) (half_pos hr)))
  obtain ⟨ρ₁, hρ₁, hclose⟩ := Metric.mem_nhds_iff.1 (Filter.eventually_all.2 hRate)
  let ρ := min (ρ₁ / 2) ρ₀
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hfield {y : Coordinate N → ℝ} (hy : ‖y - e‖ ≤ ρ) : flatField P β βT y = g y :=
    hEq (by rw [mem_closedBall, dist_eq_norm]; exact hy.trans (min_le_right _ _))
  have hRate' {y : Coordinate N → ℝ} (hy : ‖y - e‖ ≤ ρ) (k : Site N) :
      incidenceRate β βT e k - r / 2 ≤ incidenceRate β βT y k := by
    have hlt := (hy.trans (min_le_left _ _)).trans_lt (show ρ₁ / 2 < ρ₁ by linarith)
    exact (hclose (by rwa [mem_ball, dist_eq_norm]) k).le
  have hrateT : incidenceRate β βT e none = transitIncidence N P βT := by
    rw [incidenceRate_dfe]
    simp only [nextGenF, diagonal_apply_eq]
    rfl
  have hrateC (j : Fin N) : incidenceRate β βT e (some j) = cityIncidence P β := by
    rw [incidenceRate_dfe]
    simp only [nextGenF, diagonal_apply_eq]
    rfl
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hgrow (y : Coordinate N → ℝ) (hy : ∀ i, 0 ≤ y i) (hnear : ‖y - e‖ ≤ ρ) :
      r / 2 * weight y ≤ weight (g y) := by
    rw [← hfield hnear]
    let I (j : Site N) := y (infected j)
    let L := ∑ j : Fin N, I (some j)
    have hT : -(A + r / 2) * I none + travel P * L ≤ flatField P β βT y (infected none) := by
      have ht' := hRate' hnear none
      rw [hrateT] at ht'
      have h := mul_le_mul_of_nonneg_right ht' (hy (infected none))
      rw [flatField_infected, nextGenV_eq_arrow, arrow_mulVec_none]
      change _ ≤ incidenceRate β βT y none * I none - (exitRate P * I none - travel P * L)
      dsimp only [A]
      linarith
    have hC : -(D + r / 2) * L + P.p * I none ≤
        ∑ j : Fin N, flatField P β βT y (infected (some j)) := by
      simp only [flatField_infected, nextGenV_eq_arrow, Finset.sum_sub_distrib]
      rw [sum_arrow_mulVec_some hNz]
      have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_right
          (by simpa only [hrateC] using hRate' hnear (some j)) (hy (infected (some j)))
      rw [← Finset.mul_sum] at h
      change (cityIncidence P β - r / 2) * L ≤ _ at h
      change _ ≤ (∑ j : Fin N, incidenceRate β βT y (some j) * I (some j)) -
        (cityDiagonal P * L - P.p * I none)
      dsimp only [D]
      linarith
    have hkey : r / 2 * weight y =
        P.p * (-(A + r / 2) * I none + travel P * L) +
          w * (-(D + r / 2) * L + P.p * I none) := by
      change (r + A) * (r + D) = _ at hpencil
      change r / 2 * (P.p * I none + w * L) = _
      dsimp only [w]
      linear_combination L * hpencil
    rw [hkey]
    exact add_le_add (mul_le_mul_of_nonneg_left hT hp.le) (mul_le_mul_of_nonneg_left hC hw)
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  let s := min δ ρ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsδ : s < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hsρ : s < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  let y₀ : Coordinate N → ℝ := e + fun i => if i = infected none then s else 0
  have hy₀ : ‖y₀ - e‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs.le).2
    intro i
    change ‖e i + (if i = infected none then s else 0) - e i‖ ≤ s
    rw [add_sub_cancel_left]
    split_ifs
    · rw [Real.norm_of_nonneg hs.le]
    · simpa using hs.le
  have hy₀phys : ∀ i, 0 ≤ y₀ i := fun i =>
    add_nonneg (nonneg_flatten_iff.2 he i) (by
      change 0 ≤ if i = infected none then s else 0
      split_ifs <;> positivity)
  have hI (j : Site N) : e (infected j) = 0 := rfl
  have hy₀w : 0 < weight y₀ := by
    have h₁ : y₀ (infected none) = s := by simp [y₀, hI]
    have h₂ : 0 ≤ w * ∑ j : Fin N, y₀ (infected (some j)) :=
      mul_nonneg hw (Finset.sum_nonneg fun _ _ => hy₀phys _)
    dsimp only [weight]
    rw [h₁]
    exact add_pos_of_pos_of_nonneg (mul_pos hp hs) h₂
  obtain ⟨y, hy, -⟩ := ode_global_exists_of_global_lipschitz (fun _ => g) 0 y₀ K
    (hLip.continuous.comp continuous_snd) fun _ => hLip
  have hyphys := MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    hLip.locallyLipschitz hbd (convex_Ici (0 : ℝ)) (fun t _ => hy.2 t)
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) (by rw [hy.1]; exact hy₀phys)
  have hescape (T : ℝ) (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, ‖y t - e‖ ≤ ρ)
      (hesc : ρ ≤ ‖y T - e‖) :
      ∃ T > 0, ∃ x : ℝ → State N, IsPhysicalSolutionOn (field P β βT) x (Icc 0 T) ∧
        ‖x 0 - dfe N P‖ < δ ∧ ρ ≤ ‖x T - dfe N P‖ := by
    have hT' : 0 < T := by
      rcases hT.eq_or_lt with hzero | hpos
      · subst T
        exact False.elim ((not_lt_of_ge hesc) (by rw [hy.1]; exact hy₀.trans_lt hsρ))
      · exact hpos
    let x (t : ℝ) := (flatten N).symm (y t)
    have hxy (t : ℝ) : flatten N (x t) = y t := (flatten N).apply_symm_apply _
    have hnorm (t : ℝ) : ‖y t - e‖ = ‖x t - dfe N P‖ := by
      rw [← hxy, flatten_norm_sub]
    refine ⟨T, hT', x, ⟨?_, ?_⟩, ?_, (hnorm T) ▸ hesc⟩
    · apply (flatten_integralCurveOn_iff P β βT x _).1
      intro t ht
      have hxy' : (fun t => flatten N (x t)) = y := funext hxy
      change HasDerivWithinAt (fun t => flatten N (x t))
        (flatField P β βT (flatten N (x t))) (Icc 0 T) t
      rw [hxy', hxy, hfield (hseg t ht)]
      exact (hy.2 t).hasDerivWithinAt
    · intro t ht
      exact nonneg_flatten_iff.1 (by rw [hxy]; exact hyphys t ht.1 ht.1)
    · rw [← hnorm, hy.1]
      exact hy₀.trans_lt hsδ
  by_contra hno
  have hstay (T : ℝ) (hT : 0 ≤ T) : ‖y T - e‖ ≤ ρ := by
    apply stays_within_radius (fun t _ => (hy.2 t).continuousAt.continuousWithinAt)
      (by rw [hy.1]; exact hy₀.trans hsρ.le) _ T ⟨hT, le_rfl⟩
    intro t ht hseg
    exact lt_of_not_ge fun hesc => hno (hescape t ht.1 hseg hesc)
  have hupper (t : ℝ) (ht : 0 ≤ t) : weight (y t) ≤ (P.p + w * N) * ρ := by
    have hcoord (j : Site N) : y t (infected j) ≤ ρ := by
      have h := (le_abs_self (y t (infected j))).trans
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply, hI, sub_zero] using
          norm_le_pi_norm (y t - e) (infected j))
      exact h.trans (hstay t ht)
    have hsum : (∑ j : Fin N, y t (infected (some j))) ≤ (N : ℝ) * ρ := by
      calc (∑ j : Fin N, y t (infected (some j))) ≤ ∑ _ : Fin N, ρ :=
            Finset.sum_le_sum fun j _ => hcoord (some j)
        _ = _ := by simp [nsmul_eq_mul]
    dsimp only [weight]
    calc P.p * y t (infected none) + w * ∑ j : Fin N, y t (infected (some j))
        ≤ P.p * ρ + w * ((N : ℝ) * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hcoord none) hp.le)
            (mul_le_mul_of_nonneg_left hsum hw)
      _ = _ := by ring
  have hwDeriv (t : ℝ) : HasDerivAt (fun u => weight (y u)) (weight (g (y t))) t := by
    dsimp only [weight]
    have h := hasDerivAt_pi.1 (hy.2 t)
    exact ((h _).const_mul P.p).add
      ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h (infected (some j))).const_mul w)
  have hpos : 0 < weight (y 0) := by rwa [hy.1]
  have hlim : Tendsto (fun t => weight (y 0) * Real.exp (r / 2 * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hr))).const_mul_atTop hpos
  obtain ⟨T, hT, hbig⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually_gt_atTop ((P.p + w * N) * ρ))).exists
  have hlower := MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt (fun t _ => hwDeriv t) hpos
    (fun t ht _ => hgrow (y t) (hyphys t ht ht) (hstay t ht)) hT
  exact (not_lt_of_ge (hlower.trans (hupper T hT))) hbig

private lemma threshold {N : ℕ} (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hη : 0 ≤ P.η)
    (hφ : 0 < P.φ) (hp : 0 < P.p) (hα : 0 ≤ P.α)
    (hγT : 0 ≤ P.γT) (hηT : 0 ≤ P.ηT)
    (hβ : ∀ y ∈ Ioi 0, 0 < β y) (hβT : ∀ y ∈ Ioi 0, 0 < βT y)
    (hβC1 : ContDiffOn ℝ 1 β (Ioi 0)) (hβTC1 : ContDiffOn ℝ 1 βT (Ioi 0)) :
    (reproductionNumber N P β βT < 1 →
      IsLocallyAsymptoticallyStable (field P β βT) (dfe N P)) ∧
    (1 < reproductionNumber N P β βT → IsUnstable (field P β βT) (dfe N P)) := by
  have hcity : 0 < P.A / P.μ := div_pos hA hμ
  have htrans := transitPopulation_pos hN P hA hμ hφ hp
  have hb : 0 < cityIncidence P β := mul_pos (hβ _ hcity) hcity
  have hg : 0 < transitIncidence N P βT := mul_pos (hβT _ htrans) htrans
  have hu : 0 ≤ travel P := mul_nonneg hα hφ.le
  have hC := hβC1.contDiffAt (Ioi_mem_nhds hcity)
  have hT := hβTC1.contDiffAt (Ioi_mem_nhds htrans)
  have he := field_dfe hN P β βT hμ hp
  have hphys := dfe_physical (N := N) P hA.le hμ.le hφ.le hp.le
  have hzero : flatField P β βT (flatten N (dfe N P)) = 0 := by simp [flatField, he]
  obtain ⟨ρ, hρ, K, g, hLip, hEq, hbd⟩ :=
    exists_boundary_preserving_extension (nonneg_flatten_iff.2 hphys) hzero
      (flatField_contDiffAt P β βT hC hT)
      (flatField_boundary P β βT hA.le hγ hη hφ.le hu hp.le hγT hηT)
  exact ⟨fun h => stable_of_hurwitz P β βT hρ hLip hEq hbd he
    (jacobian_hurwitz hN P β βT hμ hγ hη hφ hu hp hγT hηT hb.le hg.le h)
    (flatField_hasFDerivAt P β βT hC hT he),
    unstable_of_one_lt hN P β βT hμ hγ hu hp hγT hb.le hg.le hC hT hphys hρ hLip hEq hbd⟩

/-- **Reproduction number of the hub-and-cities SIRS model.** The disease-free equilibrium
is locally asymptotically stable below `R₀ = 1` and unstable above it. The four refinements
describe fast transit, few travellers, no infected travellers, and clean transit.

There are finitely many, at least one, identical cities. Recruitment, city mortality, travel
and transit exit are positive; recovery and waning rates may be zero. Contacts are positive
and non-increasing on positive populations. `hβC1` and `hβTC1` explicitly supply sufficient
regularity for the nonlinear threshold: contacts are `C¹` on positive populations, as required
by Lyapunov's indirect method (H. K. Khalil, Nonlinear Systems, 3rd ed., 2002, §4.3,
Theorem 4.7). This regularity is additional to positivity and monotonicity.

Stability is relative to nonnegative compartment states, with forward existence included;
instability uses finite segments. At a zero compartment its derivative is nonnegative,
since all incoming flows are nonnegative. All equilibrium populations are positive, so
no regularity at zero population is needed for these local assertions. There is no assertion
at `R₀ = 1`. For varying `p` or `φ`, the transit contact is evaluated at the varying equilibrium
population. Clean transit means scaling the entire contact function by `ε → 0⁺`.

Source: F. Xu, C. Connell McCluskey and R. Cressman, "Spatial spread of an epidemic through
public transportation systems with a hub", Mathematical Biosciences 246(1) (2013), 164–175,
Eqs. (1), (8), (22)–(32), Theorems 1–4, https://doi.org/10.1016/j.mbs.2013.08.014. -/
public theorem reproductionNumber_threshold_and_limits
    (N : ℕ) (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hη : 0 ≤ P.η)
    (hφ : 0 < P.φ) (hp : 0 < P.p) (hα : P.α ∈ Icc 0 1)
    (hγT : 0 ≤ P.γT) (hηT : 0 ≤ P.ηT)
    (hβ : ∀ y ∈ Ioi 0, 0 < β y) (hβT : ∀ y ∈ Ioi 0, 0 < βT y)
    (hβmono : AntitoneOn β (Ioi 0)) (hβTmono : AntitoneOn βT (Ioi 0))
    (hβC1 : ContDiffOn ℝ 1 β (Ioi 0)) (hβTC1 : ContDiffOn ℝ 1 βT (Ioi 0)) :
    let Rstar := isolatedReproductionNumber P β
    let transitR := βT (transitPopulation N P) * P.A * N * P.φ /
      (P.μ * P.p * (P.γT + P.p))
    let cleanR := β (P.A / P.μ) * P.A / P.μ *
      (1 / (P.μ + P.γ + P.α * P.φ * P.γT / (P.γT + P.p)))
    field P β βT (dfe N P) = 0 ∧
    (reproductionNumber N P β βT < 1 →
      IsLocallyAsymptoticallyStable (field P β βT) (dfe N P)) ∧
    (1 < reproductionNumber N P β βT → IsUnstable (field P β βT) (dfe N P)) ∧
    (Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun q => reproductionNumber N { P with p := q } β βT) atTop (𝓝 Rstar) ∧
      (Rstar < 1 → ∀ᶠ q in atTop,
        IsLocallyAsymptoticallyStable (field { P with p := q } β βT)
          (dfe N { P with p := q })) ∧
      (1 < Rstar → ∀ᶠ q in atTop,
        IsUnstable (field { P with p := q } β βT) (dfe N { P with p := q }))) ∧
    (Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun q => reproductionNumber N { P with φ := q } β βT)
        (𝓝[>] 0) (𝓝 Rstar)) ∧
    Tendsto (fun a => reproductionNumber N { P with α := a } β βT)
      (𝓝[>] 0) (𝓝 (max Rstar transitR)) ∧
    (Rstar < 1 → 1 < transitR → ∀ᶠ a in 𝓝[>] 0,
      IsUnstable (field { P with α := a } β βT) (dfe N { P with α := a })) ∧
    Tendsto (fun ε => reproductionNumber N P β (fun y => ε * βT y))
      (𝓝[>] 0) (𝓝 cleanR) ∧
    cleanR ≤ Rstar ∧
    (0 < P.α * P.φ * P.γT → cleanR < Rstar) ∧
    (P.α * P.φ * P.γT = 0 → cleanR = Rstar)
    := by
  let Rstar := isolatedReproductionNumber P β
  let transitR := transitIncidence N P βT / exitRate P
  let cleanR := cityIncidence P β / (cityDiagonal P - coupling P)
  have ht : 0 < exitRate P := by unfold exitRate; positivity
  have hu : 0 ≤ travel P := mul_nonneg hα.1 hφ.le
  have hy := transitPopulation_pos hN P hA hμ hφ hp
  have hc := div_pos hA hμ
  have hβcity : 0 < β (P.A / P.μ) :=
    (hβ _ (by change 0 < P.A / P.μ + 1; positivity)).trans_le
      (hβmono hc (by change 0 < P.A / P.μ + 1; positivity) (le_add_of_nonneg_right zero_le_one))
  have hβtransit : 0 < βT (transitPopulation N P) :=
    (hβT _ (by change 0 < transitPopulation N P + 1; positivity)).trans_le
      (hβTmono hy (by change 0 < transitPopulation N P + 1; positivity)
        (le_add_of_nonneg_right zero_le_one))
  have hb : 0 < cityIncidence P β := mul_pos hβcity hc
  have hg : 0 ≤ transitIncidence N P βT := mul_nonneg hβtransit.le hy.le
  have hcity : 0 < cityRemoval P := by unfold cityRemoval; positivity
  have htransit : transitR = βT (transitPopulation N P) * P.A * N * P.φ /
      (P.μ * P.p * (P.γT + P.p)) := by
    simp only [transitR, transitIncidence, transitPopulation, exitRate, div_eq_mul_inv,
      _root_.mul_inv_rev]
    ring
  have hclean : cleanR = β (P.A / P.μ) * P.A / P.μ *
      (1 / (P.μ + P.γ + P.α * P.φ * P.γT / (P.γT + P.p))) := by
    dsimp only [cleanR]
    rw [cityDiagonal_sub_coupling P ht.ne']
    unfold cityIncidence cityRemoval travel exitRate
    ring
  have hden := cityDiagonal_sub_coupling P ht.ne'
  have hγt : 0 ≤ travel P * P.γT / exitRate P := by positivity
  have hnum : cleanR ≤ Rstar := by
    dsimp only [cleanR, Rstar]
    rw [isolated_eq, hden]
    exact div_le_div_of_nonneg_left hb.le hcity (le_add_of_nonneg_right hγt)
  obtain ⟨hstable, hunstable⟩ :=
    threshold hN P β βT hA hμ hγ hη hφ hp hα.1 hγT hηT hβ hβT hβC1 hβTC1
  dsimp only
  rw [← htransit, ← hclean]
  refine ⟨field_dfe hN P β βT hμ hp, hstable, hunstable, ?_, ?_, ?_, ?_, ?_, hnum, ?_, ?_⟩
  · intro hsmall
    have hlim := tendsto_fastTransit hN P β βT hA hμ hγ hφ hu hγT hb hβT hsmall
    refine ⟨hlim, ?_, ?_⟩
    · intro h
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds h)] with q hq hqR
      exact (threshold hN {P with p := q} β βT hA hμ hγ hη hφ hq hα.1 hγT hηT
        hβ hβT hβC1 hβTC1).1 hqR
    · intro h
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Ioi_mem_nhds h)] with q hq hqR
      exact (threshold hN {P with p := q} β βT hA hμ hγ hη hφ hq hα.1 hγT hηT
        hβ hβT hβC1 hβTC1).2 hqR
  · exact tendsto_fewTravellers hN P β βT hA hμ hγ hp hα.1 hγT hb hβT
  · exact tendsto_noInfectedTravellers hN P β βT hμ hγ hφ hp hγT hb hg
  · intro hstar htrans
    have hlim := tendsto_noInfectedTravellers hN P β βT hμ hγ hφ hp hγT hb hg
    have hmax : max Rstar transitR = transitR := max_eq_right (hstar.trans htrans).le
    rw [show max (isolatedReproductionNumber P β) (transitIncidence N P βT / exitRate P) =
      transitR from hmax] at hlim
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a),
      hlim.eventually (Ioi_mem_nhds htrans)] with a ha haR
    exact (threshold hN {P with α := a} β βT hA hμ hγ hη hφ hp ha.le hγT hηT
      hβ hβT hβC1 hβTC1).2 haR
  · exact tendsto_cleanTransit hN P β βT hμ hγ hu hp hγT hb hg
  · intro h
    dsimp only [cleanR, Rstar]
    rw [isolated_eq, hden]
    exact div_lt_div_of_pos_left hb hcity (lt_add_of_pos_right _ (div_pos h ht))
  · intro h
    dsimp only [cleanR, Rstar]
    rw [isolated_eq, hden]
    change travel P * P.γT = 0 at h
    rw [h, zero_div, add_zero]

end WantedExt.Biology.HubAndCitiesSIRSReproductionNumberWanted
