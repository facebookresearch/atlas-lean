/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Tactic.FieldSimp

/-!
# Basic reproductive ratio with gamma-distributed maturation

The finite chain and the fixed delay use the same expected infection count, evaluated at
one of two laws for the time to maturity. The threshold concerns nonnegative trajectories
at constant infectivity, with no assertion at the critical value.
-/

open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped NNReal

namespace WantedExt.Biology.ErlangMaturation

noncomputable section

-- The law comes with its interpretation as the sum of the stage waiting times.
private def maturationLaw (m : ℝ) (hm : 0 < m) (k : ℕ) :
    {μ : Measure ℝ // ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ),
      (∀ i, HasLaw (T i) (expMeasure ((k + 1 : ℝ) * m)) P) → iIndepFun T P →
        HasLaw (PoissonProcess.arrivalTime T (k + 1)) μ P} := by
  let r : ℝ≥0 := ⟨(k + 1 : ℝ) * m, by positivity⟩
  refine ⟨gammaMeasure (k + 1) r, ?_⟩
  intro Ω _ P T hT hi
  have hr : 0 < r := show (0 : ℝ) < (k + 1 : ℝ) * m by positivity
  exact PoissonProcess.hasLaw_arrivalTime hr hT hi k

-- Survival through the chain, with its fixed-delay limit.
private def survival (m dw : ℝ) (hm : 0 < m) :
    {p : ℕ → ℝ // Tendsto p atTop (𝓝 (Real.exp (-dw / m)))} := by
  refine ⟨fun n => (n * m / (n * m + dw)) ^ n, ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  have hlim := NormedSpace.tendsto_one_add_inv_smul_pow
    (Y := fun _ => dw / m) (m := fun n => n) tendsto_const_nhds h
  rw [one_smul, ← Real.exp_eq_exp_ℝ] at hlim
  rw [neg_div, Real.exp_neg]
  apply (hlim.inv₀ (Real.exp_ne_zero _)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [smul_eq_mul, ← inv_pow]
  congr 1
  rw [← inv_div (n * m + dw) (n * m)]
  congr 1
  field_simp

-- Conditional on a maturation time, a survivor spends 1/dy time units mature on average.
private def expected (lam β dx dw dy : ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ τ, Real.exp (-dw * τ) * (β * (lam / dx)) * (1 / dy) ∂μ

private abbrev State (n : ℕ) := ℝ × (Fin n → ℝ) × ℝ

-- With no intermediate coordinates the input is delayed instead of passing through a chain.
private def field (lam β dx dw dy m : ℝ) (n : ℕ) (u : ℝ → State n) (t : ℝ) : State n :=
  let (x, w, y) := u t
  let flow : Fin (n + 1) → ℝ := Fin.cases (β * x * y) (fun i => n * m * w i)
  let z := u (t - 1 / m)
  let input := if n = 0 then β * z.1 * z.2.2 * Real.exp (-dw / m) else flow (Fin.last n)
  (lam - dx * x - β * x * y, fun i => flow i.castSucc - (n * m + dw) * w i, input - dy * y)

private def Solution (lam β dx dw dy m : ℝ) (n : ℕ) (u : ℝ → State n) : Prop :=
  let start := if n = 0 then -(1 / m) else 0
  ContinuousOn u (Ici start) ∧ (∀ t ≥ start, 0 ≤ u t) ∧
    ∀ t ≥ 0, HasDerivWithinAt u (field lam β dx dw dy m n u t) (Ici 0) t

private def Threshold (lam β dx dw dy m : ℝ) (n : ℕ) (R : ℝ) : Prop :=
  ∀ u : ℝ → State n, Solution lam β dx dw dy m n u →
    (1 < R → (∃ t ≥ 0, (u t).2 ≠ 0) → ∃ z : State n, 0 < z.2.2 ∧
      Solution lam β dx dw dy m n (fun _ => z) ∧ Tendsto u atTop (𝓝 z)) ∧
    (R < 1 → Tendsto (fun t => (u t).2) atTop (𝓝 0))

/-- **Basic reproductive ratio with gamma-distributed maturation.** In the model attributed to
Neagu et al., target supply `lam` and constant infectivity `β` are nonnegative. The death rates
`dx, dy` for target and mature cells are positive, and `dw` for immature cells is nonnegative.
For `m > 0` and `n = k + 1` independent exponential stages of rate `r = n m`, their claim is
that the maturation density on `τ ≥ 0` is `r^n τ^(n-1) exp(-r τ) / (n-1)!`, with mean `1/m`
and standard deviation `1/(m √n)`, and that one infection at target level `lam/dx` produces
`lam β / (dx dy)` times `(r/(r+dw))^n` new infections in expectation. The proposed limit has
maturation times concentrating at `1/m` and ratios converging to the fixed-delay count,
with survival factor `exp(-dw/m)`.

In either formulation, the threshold claim concerns continuous nonnegative solutions for
`t ≥ 0` (with continuous nonnegative history from `-1/m` for the fixed delay). Above one,
any trajectory with infection present at some `t ≥ 0` tends to a constant equilibrium with
positive mature population; below one all infected coordinates tend to zero.

Source: [I. A. Neagu et al., *Life cycle synchronization is a viral drug resistance mechanism*
(Eqs. (2)–(5))][neagu2018life] (not read; unverified). -/
theorem_wanted reproductiveRatio_and_threshold (lam β dx dw dy m : ℝ)
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hdx : 0 < dx) (hdw : 0 ≤ dw) (hdy : 0 < dy) (hm : 0 < m) :
    let μ := fun k => (maturationLaw m hm k).val
    let R := expected lam β dx dw dy
    let Rfixed := R (Measure.dirac (1 / m))
    (∀ k : ℕ, let n := k + 1; let r := (n : ℝ) * m
      μ k = volume.withDensity (fun τ : ℝ => ENNReal.ofReal
        (if 0 ≤ τ then r ^ n * τ ^ k * Real.exp (-(r * τ)) / k.factorial else 0)) ∧
      (∫ τ, τ ∂μ k) = 1 / m ∧
      Real.sqrt (variance id (μ k)) = 1 / (m * Real.sqrt n) ∧
      R (μ k) = lam * β / (dx * dy) * (survival m dw hm).val n ∧
      Threshold lam β dx dw dy m n (R (μ k))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun k => (μ k).real {τ | ε ≤ |τ - 1 / m|}) atTop (𝓝 0)) ∧
    Tendsto (fun k => R (μ k)) atTop (𝓝 Rfixed) ∧
    Rfixed = lam * β / (dx * dy) * Real.exp (-dw / m) ∧
    Threshold lam β dx dw dy m 0 Rfixed

end

end WantedExt.Biology.ErlangMaturation
