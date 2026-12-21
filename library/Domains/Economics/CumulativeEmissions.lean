/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Cumulative emissions and first-order conditions

`MathlibExt.Economics.CumulativeEmissionsWanted.outputPerWorker` defines output,
`MathlibExt.Economics.CumulativeEmissionsWanted.effectiveDiscount` defines the
current-value discount rate, and
`MathlibExt.Economics.CumulativeEmissionsWanted.currentValueHamiltonian` defines
the Hamiltonian. `MathlibExt.Economics.CumulativeEmissionsWanted.SatisfiesFirstOrderConditions`
records stationarity and costate identities on an open interval.

## Main results

`MathlibExt.Economics.CumulativeEmissionsWanted.cumulativeEmissions_firstOrderConditions`
derives the multiplier formulas, environmental costate equations, and consumption
Euler identity from the stated positivity, differentiability, state equations,
and first-order conditions. The proof differentiates the Hamiltonian restrictions
and uses equality of the capital multiplier and a consumption power locally on
the interval. It makes no existence or optimality assertion.

## References

S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in
search of general principles", Journal of Environmental Economics and Management
96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003; Section 2
(equations (2)–(10)), and Section 3, the current-value Hamiltonian and the
necessary conditions (12)–(15).
-/

@[expose] public section

namespace MathlibExt.Economics.CumulativeEmissionsWanted

/-- **Output per effective worker.** `q̂(k, E, T) = f(k) exp(-γT²/2 + φE - ϕE²/2)`,
where `f` is the production function, `γ` the damage coefficient, and `φ`, `ϕ`
the abatement-cost coefficients. -/
noncomputable def outputPerWorker (f : ℝ → ℝ) (γ φ ϕ k E T : ℝ) : ℝ :=
  f k * Real.exp (-(γ / 2) * T ^ 2 + φ * E - (ϕ / 2) * E ^ 2)

/-- **Effective discount rate.** `r = ρ - n + (η - 1) * g`, where `ρ` is the utility
discount rate, `n` population growth, `η` the elasticity parameter and `g`
labour-augmenting productivity growth. -/
def effectiveDiscount (ρ n η g : ℝ) : ℝ :=
  ρ - n + (η - 1) * g

/-- **Current-value Hamiltonian.**
`H = ĉ^{1-η}/(1-η) - λ_S E - λ_T ε(ζS - T) + λ_k̂[q̂ - ĉ - (δ+n+g)k̂]`,
where `λ_S` and `λ_T` are the prices of a reduction in `S` and in `T`. The power
is the total real power, and division by zero is taken to be zero; in particular,
at `η = 1` the utility term is zero. -/
noncomputable def currentValueHamiltonian
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ) : ℝ :=
  c ^ (1 - η) / (1 - η) - lamS * E - lamT * (ε * (ζ * S - T))
    + lamK * (outputPerWorker f γ φ ϕ k E T - c - (δ + n + g) * k)

/-- **First-order conditions.** Paths `ĉ`, `E`, `S`, `T`, `k̂`, `λ_S`,
`λ_T`, `λ_k̂` satisfy the first-order conditions on `(a, b)` if, at every time in
the interval, `∂H/∂ĉ = 0`, `∂H/∂E = 0`, `λ̇_S = rλ_S + ∂H/∂S`,
`λ̇_T = rλ_T + ∂H/∂T` and `λ̇_k̂ = rλ_k̂ - ∂H/∂k̂`, where the partial derivatives
are derivatives of the single-variable restrictions of `currentValueHamiltonian`
and `r = effectiveDiscount`. The signs of the first two costate equations reflect
that `λ_S` and `λ_T` enter `H` with a minus sign. By convention, a derivative that
does not exist is taken to be `0`. -/
def SatisfiesFirstOrderConditions
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g ρ η δ a b : ℝ)
    (chat E S T khat lamS lamT lamK : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo a b,
    deriv (fun c => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ c (E t) (S t)
      (T t) (khat t) (lamS t) (lamT t) (lamK t)) (chat t) = 0 ∧
    deriv (fun e => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ (chat t) e (S t)
      (T t) (khat t) (lamS t) (lamT t) (lamK t)) (E t) = 0 ∧
    deriv lamS t = effectiveDiscount ρ n η g * lamS t + deriv (fun s =>
      currentValueHamiltonian f ε ζ γ φ ϕ n g η δ (chat t) (E t) s (T t) (khat t)
        (lamS t) (lamT t) (lamK t)) (S t) ∧
    deriv lamT t = effectiveDiscount ρ n η g * lamT t + deriv (fun w =>
      currentValueHamiltonian f ε ζ γ φ ϕ n g η δ (chat t) (E t) (S t) w (khat t)
        (lamS t) (lamT t) (lamK t)) (T t) ∧
    deriv lamK t = effectiveDiscount ρ n η g * lamK t - deriv (fun k =>
      currentValueHamiltonian f ε ζ γ φ ϕ n g η δ (chat t) (E t) (S t) (T t) k
        (lamS t) (lamT t) (lamK t)) (khat t)

private theorem output_hasDerivAt_emissions (f : ℝ → ℝ) (γ φ ϕ k E T : ℝ) :
    HasDerivAt (fun e => outputPerWorker f γ φ ϕ k e T)
      (outputPerWorker f γ φ ϕ k E T * (φ - ϕ * E)) E := by
  have hp : HasDerivAt (fun e => -(γ / 2) * T ^ 2 + φ * e - (ϕ / 2) * e ^ 2)
      (φ - ϕ * E) E := by
    convert ((hasDerivAt_const E (-(γ / 2) * T ^ 2)).add
      ((hasDerivAt_id E).const_mul φ)).sub
      (((hasDerivAt_id E).mul (hasDerivAt_id E)).const_mul (ϕ / 2)) using 1
    · ext x
      dsimp
      ring
    · dsimp
      ring
  convert hp.exp.const_mul (f k) using 1
  · rfl
  · dsimp [outputPerWorker]
    ring

private theorem output_hasDerivAt_warming (f : ℝ → ℝ) (γ φ ϕ k E T : ℝ) :
    HasDerivAt (fun w => outputPerWorker f γ φ ϕ k E w)
      (-(γ * T) * outputPerWorker f γ φ ϕ k E T) T := by
  have hp : HasDerivAt (fun w => -(γ / 2) * w ^ 2 + φ * E - (ϕ / 2) * E ^ 2)
      (-(γ * T)) T := by
    convert ((((hasDerivAt_id T).mul (hasDerivAt_id T)).const_mul (-(γ / 2))).add_const
      (φ * E)).sub_const ((ϕ / 2) * E ^ 2) using 1
    · ext x
      dsimp
      ring
    · dsimp
      ring
  convert hp.exp.const_mul (f k) using 1
  · rfl
  · dsimp [outputPerWorker]
    ring

private theorem hamiltonian_deriv_consumption
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ)
    (hc : 0 < c) (hη : η ≠ 1) :
    deriv (fun x => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ x E S T k
      lamS lamT lamK) c = c ^ (-η) - lamK := by
  have hn : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hu : HasDerivAt (fun x : ℝ => x ^ (1 - η) / (1 - η)) (c ^ (-η)) c := by
    convert (Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).div_const
      (1 - η) using 1
    rw [show 1 - η - 1 = -η by ring]
    field_simp
  have hd := ((hu.sub_const (lamS * E)).sub_const (lamT * (ε * (ζ * S - T)))).add
    ((((hasDerivAt_id c).const_sub (outputPerWorker f γ φ ϕ k E T)).sub_const
      ((δ + n + g) * k)).const_mul lamK)
  simpa only [currentValueHamiltonian, Pi.add_def, Pi.sub_def, id_eq,
    mul_neg, mul_one, sub_eq_add_neg] using hd.deriv

private theorem hamiltonian_deriv_emissions
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ) :
    deriv (fun e => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ c e S T k
      lamS lamT lamK) E = -lamS + lamK * outputPerWorker f γ φ ϕ k E T
        * (φ - ϕ * E) := by
  have hd := (((hasDerivAt_const E (c ^ (1 - η) / (1 - η))).sub
    ((hasDerivAt_id E).const_mul lamS)).sub_const (lamT * (ε * (ζ * S - T)))).add
    ((((output_hasDerivAt_emissions f γ φ ϕ k E T).sub_const c).sub_const
      ((δ + n + g) * k)).const_mul lamK)
  convert hd.deriv using 1
  · simp only [currentValueHamiltonian, Pi.add_def, Pi.sub_def, id_eq]
  · ring

private theorem hamiltonian_deriv_stock
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ) :
    deriv (fun s => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ c E s T k
      lamS lamT lamK) S = -ε * ζ * lamT := by
  have hd := ((hasDerivAt_const S (c ^ (1 - η) / (1 - η) - lamS * E)).sub
    ((((hasDerivAt_id S).const_mul ζ).sub_const T).const_mul ε |>.const_mul lamT)).add_const
      (lamK * (outputPerWorker f γ φ ϕ k E T - c - (δ + n + g) * k))
  convert hd.deriv using 1
  · simp only [currentValueHamiltonian, Pi.sub_def, id_eq]
  · ring

private theorem hamiltonian_deriv_warming
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ) :
    deriv (fun w => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ c E S w k
      lamS lamT lamK) T = ε * lamT - lamK * outputPerWorker f γ φ ϕ k E T * (γ * T) := by
  have hd := ((hasDerivAt_const T (c ^ (1 - η) / (1 - η) - lamS * E)).sub
    (((hasDerivAt_id T).const_sub (ζ * S)).const_mul ε |>.const_mul lamT)).add
      ((((output_hasDerivAt_warming f γ φ ϕ k E T).sub_const c).sub_const
        ((δ + n + g) * k)).const_mul lamK)
  convert hd.deriv using 1
  · simp only [currentValueHamiltonian, Pi.add_def, Pi.sub_def, id_eq]
  · ring

private theorem hamiltonian_deriv_capital
    (f : ℝ → ℝ) (ε ζ γ φ ϕ n g η δ c E S T k lamS lamT lamK : ℝ)
    (hf : DifferentiableAt ℝ f k) :
    deriv (fun x => currentValueHamiltonian f ε ζ γ φ ϕ n g η δ c E S T x
      lamS lamT lamK) k = lamK *
        (deriv (fun x => outputPerWorker f γ φ ϕ x E T) k - (δ + n + g)) := by
  have hq := hf.hasDerivAt.mul_const
    (Real.exp (-(γ / 2) * T ^ 2 + φ * E - (ϕ / 2) * E ^ 2))
  have hd := (hasDerivAt_const k
    (c ^ (1 - η) / (1 - η) - lamS * E - lamT * (ε * (ζ * S - T)))).add
      (((hq.sub_const c).sub ((hasDerivAt_id k).const_mul (δ + n + g))).const_mul lamK)
  rw [show deriv (fun x => outputPerWorker f γ φ ϕ x E T) k =
    deriv f k * Real.exp (-(γ / 2) * T ^ 2 + φ * E - (ϕ / 2) * E ^ 2) from hq.deriv]
  simpa only [currentValueHamiltonian, outputPerWorker, Pi.add_def, Pi.sub_def,
    id_eq, mul_one, zero_add] using hd.deriv

set_option linter.unusedVariables false in
/-- **The cumulative-emissions climate–economy model and its first-order conditions.**

The parameters are an adjustment rate `ε > 0`, a transient climate response to
cumulative emissions `ζ > 0`, a damage coefficient `γ > 0`, abatement-cost
coefficients `φ > 0` and `ϕ > 0`, population growth `n`, labour-augmenting
productivity growth `g`, a utility discount rate `ρ`, an elasticity parameter
`η > 0` with `η ≠ 1`, and a depreciation rate `δ`. Let `f : (0, ∞) → (0, ∞)` be
differentiable. The state at time `t ≥ 0` is cumulative emissions `S`, warming `T`
and capital per effective worker `k̂ > 0`; the controls are consumption per
effective worker `ĉ > 0` and the emissions flow `E`. Output per effective worker
is `outputPerWorker`, and the state evolves by `Ṡ = E`, `Ṫ = ε(ζS - T)` and
`k̂̇ = q̂ - ĉ - (δ + n + g)k̂`. Write `r = ρ - n + (η - 1)g`.

On a nonempty open interval `(a, b)` of times with `0 ≤ a`, where differentiable
paths satisfy `SatisfiesFirstOrderConditions`, with `q̂` evaluated along the path:
1. `λ_k̂ = ĉ^{-η}` and `λ_S = ĉ^{-η} q̂ (φ - ϕE)`;
2. `λ̇_S = rλ_S - εζλ_T`;
3. `λ̇_T = (r + ε)λ_T - ĉ^{-η} q̂ γT`;
4. `∂q̂/∂k̂ - δ = η(ċ̂/ĉ + g) + ρ`.

The first-order conditions are hypotheses only: no claim is made that a path
satisfying them exists, is optimal, or that optimal paths satisfy them.

Source: S. Dietz and F. Venmans, "Cumulative carbon emissions and economic
policy: in search of general principles", Journal of Environmental Economics and
Management 96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003; Section 2
(equations (2)–(10)), and Section 3, the current-value Hamiltonian and the
necessary conditions (12)–(15). -/
public theorem cumulativeEmissions_firstOrderConditions
    (ε ζ γ φ ϕ n g ρ η δ : ℝ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hγ : 0 < γ) (hφ : 0 < φ) (hϕ : 0 < ϕ)
    (hη : 0 < η) (hη1 : η ≠ 1)
    (f : ℝ → ℝ)
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfpos : ∀ k ∈ Set.Ioi 0, 0 < f k)
    (a b : ℝ) (hab : a < b) (ha : 0 ≤ a)
    (chat E S T khat lamS lamT lamK : ℝ → ℝ)
    (hcpos : ∀ t ∈ Set.Ioo a b, 0 < chat t)
    (hkpos : ∀ t ∈ Set.Ioo a b, 0 < khat t)
    (hchat : DifferentiableOn ℝ chat (Set.Ioo a b))
    (hE : DifferentiableOn ℝ E (Set.Ioo a b))
    (hS : DifferentiableOn ℝ S (Set.Ioo a b))
    (hT : DifferentiableOn ℝ T (Set.Ioo a b))
    (hkhat : DifferentiableOn ℝ khat (Set.Ioo a b))
    (hlamS : DifferentiableOn ℝ lamS (Set.Ioo a b))
    (hlamT : DifferentiableOn ℝ lamT (Set.Ioo a b))
    (hlamK : DifferentiableOn ℝ lamK (Set.Ioo a b))
    (hSeq : ∀ t ∈ Set.Ioo a b, deriv S t = E t)
    (hTeq : ∀ t ∈ Set.Ioo a b, deriv T t = ε * (ζ * S t - T t))
    (hkEq : ∀ t ∈ Set.Ioo a b, deriv khat t
      = outputPerWorker f γ φ ϕ (khat t) (E t) (T t) - chat t - (δ + n + g) * khat t)
    (hfoc : SatisfiesFirstOrderConditions f ε ζ γ φ ϕ n g ρ η δ a b
      chat E S T khat lamS lamT lamK) :
    ∀ t ∈ Set.Ioo a b,
      (lamK t = chat t ^ (-η) ∧
        lamS t = chat t ^ (-η) * outputPerWorker f γ φ ϕ (khat t) (E t) (T t)
          * (φ - ϕ * E t)) ∧
      deriv lamS t = effectiveDiscount ρ n η g * lamS t - ε * ζ * lamT t ∧
      deriv lamT t = (effectiveDiscount ρ n η g + ε) * lamT t
        - chat t ^ (-η) * outputPerWorker f γ φ ϕ (khat t) (E t) (T t) * (γ * T t) ∧
      deriv (fun k => outputPerWorker f γ φ ϕ k (E t) (T t)) (khat t) - δ
        = η * (deriv chat t / chat t + g) + ρ := by
  have hK : ∀ t ∈ Set.Ioo a b, lamK t = chat t ^ (-η) := by
    intro t ht
    have hc := (hfoc t ht).1
    rw [hamiltonian_deriv_consumption f ε ζ γ φ ϕ n g η δ (chat t) (E t)
      (S t) (T t) (khat t) (lamS t) (lamT t) (lamK t) (hcpos t ht) hη1] at hc
    linarith
  intro t ht
  obtain ⟨_, he, hs, hw, hk⟩ := hfoc t ht
  have hKt := hK t ht
  rw [hamiltonian_deriv_emissions f ε ζ γ φ ϕ n g η δ (chat t) (E t)
    (S t) (T t) (khat t) (lamS t) (lamT t) (lamK t), hKt] at he
  have hSt : lamS t = chat t ^ (-η) * outputPerWorker f γ φ ϕ (khat t) (E t)
      (T t) * (φ - ϕ * E t) := by linarith
  rw [hamiltonian_deriv_stock f ε ζ γ φ ϕ n g η δ (chat t) (E t)
    (S t) (T t) (khat t) (lamS t) (lamT t) (lamK t)] at hs
  rw [hamiltonian_deriv_warming f ε ζ γ φ ϕ n g η δ (chat t) (E t)
    (S t) (T t) (khat t) (lamS t) (lamT t) (lamK t), hKt] at hw
  refine ⟨⟨hKt, hSt⟩, ?_, ?_, ?_⟩
  · linarith
  · calc
      deriv lamT t = effectiveDiscount ρ n η g * lamT t +
        (ε * lamT t - chat t ^ (-η) * outputPerWorker f γ φ ϕ (khat t) (E t)
          (T t) * (γ * T t)) := hw
      _ = (effectiveDiscount ρ n η g + ε) * lamT t - chat t ^ (-η) *
        outputPerWorker f γ φ ϕ (khat t) (E t) (T t) * (γ * T t) := by ring
  · have hfk := hf.differentiableAt (isOpen_Ioi.mem_nhds (hkpos t ht))
    rw [hamiltonian_deriv_capital f ε ζ γ φ ϕ n g η δ (chat t) (E t)
      (S t) (T t) (khat t) (lamS t) (lamT t) (lamK t) hfk] at hk
    have hcp := (hchat.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hp := hcp.rpow_const (p := -η) (Or.inl (hcpos t ht).ne')
    have hlocal : lamK =ᶠ[nhds t] (fun u => chat u ^ (-η)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun u hu => hK u hu
    have hderiv : deriv lamK t = -η * (deriv chat t / chat t) * lamK t := by
      rw [(hp.congr_of_eventuallyEq hlocal).deriv, hKt,
        Real.rpow_sub_one (hcpos t ht).ne']
      ring
    have hn : lamK t ≠ 0 := by
      rw [hKt]
      exact (Real.rpow_pos_of_pos (hcpos t ht) (-η)).ne'
    have heuler : (-η * (deriv chat t / chat t)) * lamK t =
        (effectiveDiscount ρ n η g -
          deriv (fun k => outputPerWorker f γ φ ϕ k (E t) (T t)) (khat t) +
            (δ + n + g)) * lamK t := by
      calc
        (-η * (deriv chat t / chat t)) * lamK t = deriv lamK t := hderiv.symm
        _ = effectiveDiscount ρ n η g * lamK t - lamK t *
          (deriv (fun k => outputPerWorker f γ φ ϕ k (E t) (T t)) (khat t) -
            (δ + n + g)) := hk
        _ = _ := by ring
    have hcancel := mul_right_cancel₀ hn heuler
    dsimp [effectiveDiscount] at hcancel
    linarith

end MathlibExt.Economics.CumulativeEmissionsWanted
