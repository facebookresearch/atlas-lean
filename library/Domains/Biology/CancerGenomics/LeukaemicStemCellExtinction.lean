/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Threshold for extinction of the leukaemic stem cell population

Doumic-Jauffret, Kim and Perthame's reduced PDE version (Approximation 3) of the Roeder–Loeffler
agent-based model of haematopoiesis in chronic myeloid leukaemia. `A(t) ≥ 0` is the number of
quiescent, fully immature stem cells and `Ω(x, t) ≥ 0` the density of proliferating cells at
maturity `x ∈ [0, 1]`. Proliferating cells mature at speed `ρd > 0`, divide at net rate `b > 0`
and return to quiescence at rate `α(x, A)`; quiescent cells activate at rate `ω(Ω_tot)`, where
`Ω_tot(t) = ∫₀¹ Ω(x, t) dx`:

  `dA/dt = -ω(Ω_tot) A + ∫₀¹ α(x, A) Ω(x, t) dx`, `∂ₜΩ + ρd ∂ₓΩ = (b - α(x, A)) Ω`,
  `Ω(0, t) = (ω(Ω_tot) / ρd) A(t)`.

The reproduction threshold is
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, the value at `A = 0` of the
reproduction integral `ℛ(A) = (1/ρd) ∫₀¹ α(x, A) exp ((1/ρd) ∫₀ˣ (b - α(s, A)) ds) dx`.

## Conventions

* `Model` records the standing assumptions on the biological domain `x ∈ [0, 1]`, `A, y ≥ 0`:
  `α` and `ω` are continuous, positive, strictly decreasing (`α` in `A`) and tend to zero.
  Values outside this domain play no role.
* Steady states and solutions are nonnegative (`Model.IsSteadyState`, `Model.IsSolution`).
  A steady state is continuous on `[0, 1]` and solves `ρd Ω' = (b - α(x, A)) Ω` on `(0, 1)`; the
  steady states are exactly the time-independent solutions (`Model.isSolution_const_iff`). In a
  solution the transport equation is read as the derivative along the characteristic direction
  `(ρd, 1)`. A steady state is nonzero unless `A = 0` and `Ω = 0` on `[0, 1]`; uniqueness is up to
  values of `Ω` outside `[0, 1]`.
* The linearized eigenvalue problem freezes the return rate at a function `α` of maturity,
  continuous and positive on `[0, 1]`, and the activation rate at a constant `ω > 0`
  (`IsEigenSolution`, equations (5.8)–(5.10) of the source); at the zero state
  `α(x) = α(x, 0)` and `ω = ω(0)`.
* `ℛ(A)` is not monotone in `A` in general. The uniqueness of the nonzero steady state uses the
  source's auxiliary integral `H(A) = ∫₀¹ exp (-(1/ρd) ∫ₓ¹ (b - α(s, A)) ds) dx`, strictly
  decreasing in `A`, with `ℛ(A) - 1` of the sign of `b H(A) - ρd`.
* The conjugate rate `b* = conjugateRate ρd b` is the second root of
  `b exp (-b / ρd) = b* exp (-b* / ρd)`, and `b* = ρd` when `b = ρd`.

## Main definitions

* `Model`, `Model.reproductionIntegral` (`ℛ(A)`), `Model.reproductionNumber` (`ℛ`).
* `Model.IsSteadyState`, `Model.IsSolution`, `Model.ZeroGloballyAttractive`, `Model.ZeroStable`.
* `charFun`: `f(λ) = ρd (λ / ω + 1) - ∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s) - λ) ds) dx`.
* `IsEigenSolution`, `conjugateRate`.

## Main results

* `Model.steadyState_threshold`: zero is a steady state, and a nonzero steady state exists, and is
  unique, if and only if `ℛ > 1` (`Model.exists_nonzero_steadyState_iff`,
  `Model.nonzero_steadyState_unique`); it has `A > 0`, `Ω > 0` and `ℛ(A) = 1`
  (`Model.IsSteadyState.pos_of_nonzero`). `ℛ(A)` is continuous on `[0, ∞)` and tends to `0`.
* `linearization_eigenvalue`: the eigenvalue problem has a unique real eigenvalue `λ`, the unique
  root of `f`, with a positive normalized eigenvector, and `λ > 0` iff
  `∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s)) ds) dx > ρd`; `charFun_root_neg_iff` gives `λ < 0`.
  `Model.zero_eigenvalue_pos_iff`: at the zero state, `λ > 0` iff `ℛ > 1`.
* `lt_integral_const_iff`, `Model.one_lt_reproductionNumber_iff_of_const`: for an
  `x`-independent return rate `a`, `ℛ > 1` iff `a > b*`.

The time-dependent extinction result `zeroGloballyAttractive_of_reproductionNumber_le_one` is
proved in `Domains.Biology.CancerGenomics.LeukaemicStemCellAttractivity`, and the instability result
`not_zeroStable_of_one_lt_reproductionNumber` in
`Domains.Biology.CancerGenomics.LeukaemicStemCellExtinctionNotZeroStableOfOneLtReproductionNumber`.

## References

* [M. Doumic-Jauffret, P. S. Kim and B. Perthame, *Stability Analysis of a Simplified Yet Complete
  Model for Chronic Myelegenous Leukemia* (§§3.3–3.4, (3.10)–(3.12); Props. 5.1, 5.2, 5.3 and
  5.5)][doumicKimPerthame2009leukemia].
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

/-- FTC at an interior point of `[0, 1]` for a function continuous on `[0, 1]`. -/
private theorem hasDerivAt_primitive {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, g s) (g x) x := by
  refine integral_hasDerivAt_right ?_ ?_ ?_
  · exact (hg.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  · exact hg.continuousAt (Icc_mem_nhds hx.1 hx.2)

private theorem continuousOn_primitive {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (fun y => ∫ s in (0 : ℝ)..y, g s) (Icc 0 1) := by
  have h := continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := g) (by rw [uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc)
  rwa [uIcc_of_le zero_le_one] at h

/-- **Characteristic formula.** For $\rho\ne 0$ and continuous $g$ and $\Omega$ on $[0,1]$,
if $\rho\Omega'=g\Omega$ on $(0,1)$, then
$\Omega(x)=\Omega(0)\exp(\rho^{-1}\int_0^x g(s)\,ds)$ throughout $[0,1]$. -/
theorem eq_mul_exp_of_hasDerivAt {ρ : ℝ} (hρ : ρ ≠ 0) {g Ω : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hΩc : ContinuousOn Ω (Icc 0 1))
    (hΩ : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ω (g x * Ω x / ρ) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, Ω x = Ω 0 * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, g s) := by
  set V : ℝ → ℝ := fun y => (1 / ρ) * ∫ s in (0 : ℝ)..y, g s with hV
  set φ : ℝ → ℝ := fun y => Ω y * Real.exp (-V y) with hφ
  have hVc : ContinuousOn V (Icc 0 1) := (continuousOn_primitive hg).const_smul (1 / ρ)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    hΩc.mul (Real.continuous_exp.comp_continuousOn hVc.neg)
  have hφd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ 0 x := by
    intro x hx
    have hVd : HasDerivAt V ((1 / ρ) * g x) x := (hasDerivAt_primitive hg hx).const_mul _
    have h := (hΩ x hx).mul (hVd.neg.exp)
    convert h using 1
    field_simp
    ring
  intro y hy
  have hconst : φ y = φ 0 := by
    rcases eq_or_lt_of_le hy.1 with h0 | hpos
    · rw [← h0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => (0 : ℝ)) hpos
        (hφc.mono (Icc_subset_Icc le_rfl hy.2))
        (fun x hx => hφd x ⟨hx.1, hx.2.trans_le hy.2⟩)
      have : φ y - φ 0 = 0 := by
        have hne : y - 0 ≠ 0 := by linarith
        field_simp at hslope
        linarith
      linarith
  have hV0 : V 0 = 0 := by simp [hV]
  simp only [hφ, hV0, neg_zero, Real.exp_zero, mul_one] at hconst
  have := congrArg (fun z => z * Real.exp (V y)) hconst
  simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  simpa [hV] using this

private theorem intervalIntegrable01 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable g volume 0 1 :=
  hg.intervalIntegrable_of_Icc zero_le_one

private theorem intervalIntegrable0x {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable g volume 0 x :=
  (hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1

/-- The clamp of `x` to `[0, 1]`, used to extend functions continuous on `[0, 1]`. -/
private noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, hx.1, hx.2]

/-- **Unnormalized reproduction integral.** For return rate $r$, integrate $r(x)e^{U(x)}$
over $[0,1]$, where $U(x)=\rho^{-1}\int_0^x(b-r(s))\,ds$. -/
noncomputable def kInt (ρ b : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, r x * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))

/-- **Auxiliary threshold integral.** For $U(x)=\rho^{-1}\int_0^x(b-r(s))\,ds$, integrate
$e^{U(x)-U(1)}$ over $[0,1]$. -/
noncomputable def hInt (ρ b : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    Real.exp ((1 / ρ) * ((∫ s in (0 : ℝ)..x, (b - r s)) - ∫ s in (0 : ℝ)..1, (b - r s)))

private theorem continuousOn_expo {ρ b : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1)) :
    ContinuousOn (fun x => Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) (Icc 0 1) :=
  Real.continuous_exp.comp_continuousOn
    ((continuousOn_primitive (continuousOn_const.sub hr)).const_smul (1 / ρ))

/-- `∫₀¹ (b - r x) exp (U x) dx = ρ (exp (U 1) - 1)` for `U x = (1/ρ) ∫₀ˣ (b - r)`. -/
private theorem integral_sub_mul_expo {ρ b : ℝ} (hρ : ρ ≠ 0) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, (b - r x) * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) =
      ρ * (Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s)) - 1) := by
  have hg : ContinuousOn (fun s => b - r s) (Icc 0 1) := continuousOn_const.sub hr
  have hE := continuousOn_expo (ρ := ρ) (b := b) hr
  have h := integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    (f := fun y => ρ * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..y, (b - r s)))
    (f' := fun x => (b - r x) * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s)))
    (continuousOn_const.mul hE) ?_ (intervalIntegrable01 (hg.mul hE))
  · rw [h]; simp only [integral_same, mul_zero, Real.exp_zero]; ring
  · intro x hx
    have := (((hasDerivAt_primitive hg hx).const_mul (1 / ρ)).exp).const_mul ρ
    convert this using 1
    field_simp

/-- **Factorization at the threshold.** For $r$ continuous on $[0,1]$ and $\rho\ne0$, the difference
$K-\rho$ equals $e^{U(1)}(bH-\rho)$, where $K$ is `kInt`, $H$ is `hInt`, and
$U(1)=\rho^{-1}\int_0^1(b-r(s))\,ds$. -/
theorem kInt_sub {ρ b : ℝ} (hρ : ρ ≠ 0) {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1)) :
    kInt ρ b r - ρ =
      Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s)) * (b * hInt ρ b r - ρ) := by
  have hE := continuousOn_expo (ρ := ρ) (b := b) hr
  have h1 := integral_sub_mul_expo (b := b) hρ hr
  set U1 := (1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s)
  have hsplit : (∫ x in (0 : ℝ)..1, (b - r x) * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s)))
      = b * (∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) -
        kInt ρ b r := by
    have hA : IntervalIntegrable
        (fun x => b * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) volume 0 1 :=
      intervalIntegrable01 (continuousOn_const.mul hE)
    have hB : IntervalIntegrable
        (fun x => r x * Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) volume 0 1 :=
      intervalIntegrable01 (hr.mul hE)
    rw [kInt, ← intervalIntegral.integral_const_mul, ← integral_sub hA hB]
    congr 1; funext x; ring
  have hE1 : (∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..x, (b - r s))) =
      Real.exp U1 * hInt ρ b r := by
    rw [hInt, ← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, hE1] at h1
  linear_combination -h1

/-- **Comparison of auxiliary integrals.** At positive maturation speed, a strictly larger
return rate at every maturity gives a strictly larger `hInt` for continuous rates on $[0,1]$. -/
theorem hInt_lt_hInt {ρ b : ℝ} (hρ : 0 < ρ) {r₁ r₂ : ℝ → ℝ}
    (h₁ : ContinuousOn r₁ (Icc 0 1)) (h₂ : ContinuousOn r₂ (Icc 0 1))
    (hlt : ∀ x ∈ Icc (0 : ℝ) 1, r₁ x < r₂ x) : hInt ρ b r₁ < hInt ρ b r₂ := by
  have hg₁ : ContinuousOn (fun s => b - r₁ s) (Icc 0 1) := continuousOn_const.sub h₁
  have hg₂ : ContinuousOn (fun s => b - r₂ s) (Icc 0 1) := continuousOn_const.sub h₂
  -- the exponent at `x` is `-(1/ρ) ∫ₓ¹ g`
  have hform : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 1) → ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..x, g s) - ∫ s in (0 : ℝ)..1, g s = -∫ s in x..1, g s := by
    intro g hg x hx
    rw [integral_interval_sub_left (intervalIntegrable0x hg hx) (intervalIntegrable01 hg),
      integral_symm]
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, (∫ s in x..1, (b - r₂ s)) ≤ ∫ s in x..1, (b - r₁ s) := by
    intro x hx
    refine integral_mono_on hx.2 ?_ ?_ ?_
    · exact (hg₂.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
    · exact (hg₁.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
    · intro s hs
      have := hlt s ⟨hx.1.trans hs.1, hs.2⟩
      linarith
  have hlt0 : (∫ s in (0 : ℝ)..1, (b - r₂ s)) < ∫ s in (0 : ℝ)..1, (b - r₁ s) := by
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one hg₂ hg₁ ?_ ?_
    · intro s hs
      have := hlt s (Ioc_subset_Icc_self hs)
      linarith
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by have := hlt 0 (left_mem_Icc.2 zero_le_one); linarith⟩
  have hc : ∀ {r : ℝ → ℝ}, ContinuousOn r (Icc 0 1) → ContinuousOn (fun x =>
      Real.exp ((1 / ρ) * ((∫ s in (0 : ℝ)..x, (b - r s)) - ∫ s in (0 : ℝ)..1, (b - r s))))
      (Icc 0 1) := by
    intro r hr
    exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        ((continuousOn_primitive (continuousOn_const.sub hr)).sub continuousOn_const))
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (hc h₁) (hc h₂) ?_ ?_
  · intro x hx
    have hx' := Ioc_subset_Icc_self hx
    rw [Real.exp_le_exp, hform hg₁ x hx', hform hg₂ x hx']
    have := hle x hx'
    have h1ρ : 0 < 1 / ρ := by positivity
    nlinarith
  · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [Real.exp_lt_exp]
    simp only [integral_same, zero_sub]
    have h1ρ : 0 < 1 / ρ := by positivity
    nlinarith

private theorem kInt_congr {ρ b : ℝ} {r₁ r₂ : ℝ → ℝ} (h : EqOn r₁ r₂ (Icc 0 1)) :
    kInt ρ b r₁ = kInt ρ b r₂ := by
  unfold kInt
  refine integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hin : (∫ s in (0 : ℝ)..x, (b - r₁ s)) = ∫ s in (0 : ℝ)..x, (b - r₂ s) := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hx.1] at hs
    simp only [h ⟨hs.1, hs.2.trans hx.2⟩]
  simp only [hin, h hx]

/-! ### The conjugate rate `b*` -/

private theorem mul_exp_lt {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 < z) (hne : z ≠ ρ) :
    z * Real.exp (-z / ρ) < ρ * Real.exp (-ρ / ρ) := by
  have ht : z / ρ - 1 ≠ 0 := by
    intro h; apply hne; field_simp at h; linarith
  have h1 := Real.add_one_lt_exp ht
  have h2 : Real.exp (z / ρ - 1) = Real.exp (z / ρ) * Real.exp (-ρ / ρ) := by
    rw [← Real.exp_add, neg_div, div_self hρ.ne']; ring_nf
  have h3 : z = ρ * (z / ρ - 1 + 1) := by rw [sub_add_cancel]; field_simp
  have h4 : Real.exp (z / ρ) * Real.exp (-z / ρ) = 1 := by
    rw [← Real.exp_add, neg_div]; simp
  have hpos := Real.exp_pos (-z / ρ)
  calc z * Real.exp (-z / ρ) = ρ * (z / ρ - 1 + 1) * Real.exp (-z / ρ) := by rw [← h3]
    _ < ρ * Real.exp (z / ρ - 1) * Real.exp (-z / ρ) := by gcongr
    _ = ρ * Real.exp (-ρ / ρ) * (Real.exp (z / ρ) * Real.exp (-z / ρ)) := by rw [h2]; ring
    _ = ρ * Real.exp (-ρ / ρ) := by rw [h4, mul_one]

private theorem exists_conjugate {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hne : b ≠ ρ) :
    ∃ z, 0 < z ∧ z ≠ b ∧ z * Real.exp (-z / ρ) = b * Real.exp (-b / ρ) := by
  set F : ℝ → ℝ := fun z => z * Real.exp (-z / ρ) with hF
  have hFc : Continuous F := continuous_id.mul (Real.continuous_exp.comp
    (continuous_id.neg.div_const ρ))
  have hFb : 0 < F b := mul_pos hb (Real.exp_pos _)
  have hFρ : F b < F ρ := mul_exp_lt hρ hb hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht : Tendsto F atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const hρ)).const_mul ρ
      rw [mul_zero] at h
      refine h.congr fun z => ?_
      simp only [Function.comp_apply, id, pow_one, hF]
      rw [neg_div]; field_simp
    obtain ⟨Z, hZb, hZρ⟩ := ((ht.eventually (gt_mem_nhds hFb)).and (eventually_ge_atTop ρ)).exists
    obtain ⟨z, hz, hzF⟩ := intermediate_value_Icc' hZρ hFc.continuousOn ⟨hZb.le, hFρ.le⟩
    exact ⟨z, hρ.trans_le hz.1, (hlt.trans_le hz.1).ne', hzF⟩
  · have h0 : F 0 = 0 := by simp [hF]
    obtain ⟨z, hz, hzF⟩ := intermediate_value_Icc hρ.le hFc.continuousOn
      ⟨by rw [h0]; exact hFb.le, hFρ.le⟩
    refine ⟨z, ?_, (hz.2.trans_lt hgt).ne, hzF⟩
    rcases eq_or_lt_of_le hz.1 with h | h
    · exfalso; rw [← h, h0] at hzF; exact hFb.ne' hzF.symm
    · exact h

/-- The conjugate rate `b*` of a division rate `b` for maturation speed `ρd`: a chosen root `z` of
`z * exp (-z / ρd) = b * exp (-b / ρd)` with `z > 0` and `z ≠ b` if one exists, and `b` otherwise.
-/
noncomputable def conjugateRate (ρd b : ℝ) : ℝ :=
  open Classical in
  if h : ∃ z, 0 < z ∧ z ≠ b ∧ z * Real.exp (-z / ρd) = b * Real.exp (-b / ρd) then h.choose
  else b

/-- For `ρd > 0` and `b > 0`, the conjugate rate `b*` is either a positive root `b* ≠ b` of
`b* * exp (-b* / ρd) = b * exp (-b / ρd)`, or `b* = b = ρd`. -/
theorem conjugateRate_spec {ρd b : ℝ} (hρ : 0 < ρd) (hb : 0 < b) :
    (0 < conjugateRate ρd b ∧ conjugateRate ρd b ≠ b ∧
        conjugateRate ρd b * Real.exp (-conjugateRate ρd b / ρd) = b * Real.exp (-b / ρd)) ∨
      (conjugateRate ρd b = b ∧ b = ρd) := by
  unfold conjugateRate
  split_ifs with h
  · exact Or.inl h.choose_spec
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hne
    exact h (exists_conjugate hρ hb hne)

/-- For `b = ρd > 0` the conjugate rate is `ρd`. -/
theorem conjugateRate_self {ρd : ℝ} (hρ : 0 < ρd) : conjugateRate ρd ρd = ρd := by
  unfold conjugateRate
  split_ifs with h
  · exfalso
    obtain ⟨z, hz, hne, hF⟩ := h
    exact (mul_exp_lt hρ hz hne).ne hF
  · rfl

private theorem kInt_conjugate {ρ b z : ℝ} (hρ : 0 < ρ)
    (hz : (0 < z ∧ z ≠ b ∧ z * Real.exp (-z / ρ) = b * Real.exp (-b / ρ)) ∨ (z = b ∧ b = ρ)) :
    kInt ρ b (fun _ => z) = ρ := by
  rcases hz with ⟨hz, hne, hF⟩ | ⟨rfl, rfl⟩
  · have h1 := integral_sub_mul_expo (b := b) hρ.ne' (r := fun _ => z) continuousOn_const
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    have hk : kInt ρ b (fun _ => z) =
        z * ∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * (x * (b - z))) := by
      simp only [kInt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
    have hexp : Real.exp (1 / ρ * (b - z)) * z = b := by
      rw [show 1 / ρ * (b - z) = b / ρ + -z / ρ by ring, Real.exp_add]
      calc Real.exp (b / ρ) * Real.exp (-z / ρ) * z
          = Real.exp (b / ρ) * (z * Real.exp (-z / ρ)) := by ring
        _ = Real.exp (b / ρ) * (b * Real.exp (-b / ρ)) := by rw [hF]
        _ = b * Real.exp (b / ρ + -b / ρ) := by rw [Real.exp_add]; ring
        _ = b := by rw [neg_div, add_neg_cancel, Real.exp_zero, mul_one]
    have hbz : b - z ≠ 0 := sub_ne_zero.2 hne.symm
    rw [hk]
    have h2 : (b - z) * (z * ∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * (x * (b - z)))) =
        (b - z) * ρ := by
      calc (b - z) * (z * ∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * (x * (b - z))))
          = z * ((b - z) * ∫ x in (0 : ℝ)..1, Real.exp ((1 / ρ) * (x * (b - z)))) := by ring
        _ = z * (ρ * (Real.exp (1 / ρ * (b - z)) - 1)) := by rw [h1]
        _ = ρ * (Real.exp (1 / ρ * (b - z)) * z - z) := by ring
        _ = (b - z) * ρ := by rw [hexp]; ring
    exact mul_left_cancel₀ hbz h2
  · simp [kInt]

private theorem strictMono_hInt_const {ρ b : ℝ} (hρ : 0 < ρ) :
    StrictMono fun a : ℝ => hInt ρ b (fun _ => a) :=
  fun _ _ h => hInt_lt_hInt hρ continuousOn_const continuousOn_const fun _ _ => h

/-- **Supercriticality criterion.** For $\rho>0$ and continuous $r$ on $[0,1]$, the
unnormalized reproduction integral $K$ exceeds $\rho$ exactly when $bH>\rho$, for $H$ the
auxiliary threshold integral. -/
theorem kInt_sub_pos_iff {ρ b : ℝ} (hρ : 0 < ρ) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) : ρ < kInt ρ b r ↔ ρ < b * hInt ρ b r := by
  have h := kInt_sub (b := b) hρ.ne' hr
  have hpos := Real.exp_pos ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s))
  constructor
  · intro hk
    have : 0 < Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s)) * (b * hInt ρ b r - ρ) := by
      rw [← h]; linarith
    have := (pos_iff_pos_of_mul_pos this).1 hpos
    linarith
  · intro hk
    have : 0 < Real.exp ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s)) * (b * hInt ρ b r - ρ) :=
      mul_pos hpos (by linarith)
    rw [← h] at this; linarith

private theorem kInt_eq_iff {ρ b : ℝ} (hρ : 0 < ρ) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) : kInt ρ b r = ρ ↔ b * hInt ρ b r = ρ := by
  have h := kInt_sub (b := b) hρ.ne' hr
  have hpos := Real.exp_pos ((1 / ρ) * ∫ s in (0 : ℝ)..1, (b - r s))
  constructor
  · intro hk
    rw [hk, sub_self] at h
    have := (mul_eq_zero.1 h.symm).resolve_left hpos.ne'
    linarith
  · intro hk
    rw [hk, sub_self, mul_zero] at h
    linarith

/-- **Closed form for an `x`-independent rate.** For `ρd > 0`, `b > 0` and a constant return
rate `a`, `ρd < ∫₀¹ a * exp ((1/ρd) ∫₀ˣ (b - a) ds) dx` holds exactly when `a > b*`, where
`b* = conjugateRate ρd b`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.3. -/
theorem lt_integral_const_iff {ρd b : ℝ} (hρ : 0 < ρd) (hb : 0 < b) (a : ℝ) :
    ρd < (∫ x in (0 : ℝ)..1, a * Real.exp ((1 / ρd) * ∫ _ in (0 : ℝ)..x, (b - a))) ↔
      conjugateRate ρd b < a := by
  change ρd < kInt ρd b (fun _ => a) ↔ _
  have hc := kInt_conjugate hρ (conjugateRate_spec hρ hb)
  rw [kInt_eq_iff hρ continuousOn_const] at hc
  rw [kInt_sub_pos_iff hρ continuousOn_const]
  nth_rewrite 1 [← hc]
  rw [mul_lt_mul_iff_of_pos_left hb]
  exact (strictMono_hInt_const hρ).lt_iff_lt

/-- For `ρd > 0` and `b > 0`, `b*` is the only positive root `z ≠ b` of
`z * exp (-z / ρd) = b * exp (-b / ρd)`. -/
theorem conjugateRate_unique {ρd b z : ℝ} (hρ : 0 < ρd) (hb : 0 < b) (hz : 0 < z) (hne : z ≠ b)
    (hF : z * Real.exp (-z / ρd) = b * Real.exp (-b / ρd)) : z = conjugateRate ρd b := by
  have h₁ := kInt_conjugate hρ (Or.inl ⟨hz, hne, hF⟩)
  have h₂ := kInt_conjugate hρ (conjugateRate_spec hρ hb)
  rw [kInt_eq_iff hρ continuousOn_const] at h₁ h₂
  have : hInt ρd b (fun _ => z) = hInt ρd b (fun _ => conjugateRate ρd b) := by
    have := h₁.trans h₂.symm
    exact mul_left_cancel₀ hb.ne' this
  exact (strictMono_hInt_const hρ).injective this

/-! ### The eigenvalue problem of the linearization -/

/-- The characteristic function of the eigenvalue problem linearized at a state where the return
rate is the function `α` of maturity and the activation rate is the constant `ω`:
`f(λ) = ρd (λ / ω + 1) - ∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s) - λ) ds) dx`. -/
noncomputable def charFun (ρd b ω : ℝ) (α : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ρd * (lam / ω + 1) -
    ∫ x in (0 : ℝ)..1, α x * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam))

/-- `(λ, Ω, A)` solves the eigenvalue problem of the linearization, equations (5.8)–(5.10) of the
source without the normalization `∫₀¹ Ω = 1`: `Ω` is continuous on `[0, 1]`,
`ρd Ω' = (b - α(x) - λ) Ω` on `(0, 1)`, `∫₀¹ α Ω dx = (λ + ω) A`, and `Ω(0) = (ω / ρd) A`. -/
structure IsEigenSolution (ρd b ω : ℝ) (α : ℝ → ℝ) (lam : ℝ) (Ω : ℝ → ℝ) (A : ℝ) : Prop where
  continuousOn : ContinuousOn Ω (Icc 0 1)
  hasDerivAt : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ω ((b - α x - lam) * Ω x / ρd) x
  balance : (∫ x in (0 : ℝ)..1, α x * Ω x) = (lam + ω) * A
  boundary : Ω 0 = ω / ρd * A

section Eigen

variable {ρd b ω : ℝ} {α : ℝ → ℝ}

private noncomputable def lInt (ρd b : ℝ) (α : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, α x * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam))

private theorem charFun_eq (lam : ℝ) :
    charFun ρd b ω α lam = ρd * (lam / ω + 1) - lInt ρd b α lam :=
  rfl

private theorem continuousOn_rate0 (hαc : ContinuousOn α (Icc 0 1)) :
    ContinuousOn (fun s => b - α s) (Icc 0 1) :=
  continuousOn_const.sub hαc

private theorem continuousOn_rate (hαc : ContinuousOn α (Icc 0 1)) (lam : ℝ) :
    ContinuousOn (fun s => b - α s - lam) (Icc 0 1) :=
  (continuousOn_const.sub hαc).sub continuousOn_const

private theorem continuousOn_eigenExp (hαc : ContinuousOn α (Icc 0 1)) (lam : ℝ) :
    ContinuousOn (fun x => Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam))) (Icc 0 1) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (continuousOn_primitive (continuousOn_rate (b := b) hαc lam)))

private theorem inner_eq (hαc : ContinuousOn α (Icc 0 1)) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..x, (b - α s - lam)) = (∫ s in (0 : ℝ)..x, (b - α s)) - x * lam := by
  have h1 : IntervalIntegrable (fun s => b - α s) volume 0 x :=
    intervalIntegrable0x (continuousOn_rate0 hαc) hx
  have h2 : IntervalIntegrable (fun _ => lam) volume 0 x := intervalIntegrable_const
  rw [integral_sub h1 h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem lInt_antitone (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) (hρ : 0 < ρd) {l₁ l₂ : ℝ} (h : l₁ ≤ l₂) :
    lInt ρd b α l₂ ≤ lInt ρd b α l₁ := by
  refine integral_mono_on zero_le_one
    (intervalIntegrable01 (hαc.mul (continuousOn_eigenExp hαc _)))
    (intervalIntegrable01 (hαc.mul (continuousOn_eigenExp hαc _))) fun x hx => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hαp x hx).le
  rw [Real.exp_le_exp, inner_eq hαc _ hx, inner_eq hαc _ hx]
  have : x * l₁ ≤ x * l₂ := mul_le_mul_of_nonneg_left h hx.1
  have h1ρ : 0 < 1 / ρd := by positivity
  nlinarith

private theorem lInt_nonneg (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) (lam : ℝ) :
    0 ≤ lInt ρd b α lam :=
  integral_nonneg zero_le_one fun x hx => mul_nonneg (hαp x hx).le (Real.exp_pos _).le

private theorem continuous_lInt (hαc : ContinuousOn α (Icc 0 1)) :
    Continuous (lInt ρd b α) := by
  set P : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, (b - α s)
  have hP : Continuous (P ∘ clamp01) :=
    (continuousOn_primitive (continuousOn_rate0 (b := b) hαc)).comp_continuous continuous_clamp01
      clamp01_mem
  have hα' : Continuous (α ∘ clamp01) := hαc.comp_continuous continuous_clamp01 clamp01_mem
  have hq : Continuous (Function.uncurry fun (lam x : ℝ) =>
      (α ∘ clamp01) x * Real.exp ((1 / ρd) * ((P ∘ clamp01) x - clamp01 x * lam))) := by
    exact (hα'.comp continuous_snd).mul (Real.continuous_exp.comp (continuous_const.mul
      ((hP.comp continuous_snd).sub ((continuous_clamp01.comp continuous_snd).mul
        continuous_fst))))
  have h := continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hq 0 1
  refine h.congr fun lam => ?_
  refine integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [Function.comp_apply, clamp01_of_mem hx]
  rw [inner_eq hαc lam hx]

/-- For `α` continuous on `[0, 1]`, the characteristic function is continuous. -/
theorem continuous_charFun (hαc : ContinuousOn α (Icc 0 1)) : Continuous (charFun ρd b ω α) := by
  have := continuous_lInt (ρd := ρd) (b := b) hαc
  exact (continuous_const.mul ((continuous_id.div_const ω).add continuous_const)).sub this

/-- For `ρd > 0`, `ω > 0` and `α` continuous and positive on `[0, 1]`, the characteristic function
is strictly increasing. -/
theorem strictMono_charFun (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) : StrictMono (charFun ρd b ω α) := by
  intro l₁ l₂ h
  rw [charFun_eq, charFun_eq]
  have h1 := lInt_antitone (b := b) hαc hαp hρ h.le
  have h2 : l₁ / ω < l₂ / ω := div_lt_div_of_pos_right h hω
  have h3 : ρd * (l₁ / ω + 1) < ρd * (l₂ / ω + 1) := mul_lt_mul_of_pos_left (by linarith) hρ
  linarith

/-- For `ρd > 0`, `ω > 0` and `α` continuous and positive on `[0, 1]`, the characteristic function
has exactly one real root. -/
theorem existsUnique_charFun_eq_zero (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) : ∃! lam, charFun ρd b ω α lam = 0 := by
  have hmono := strictMono_charFun (b := b) hρ hω hαc hαp
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h₁ h₂ => hmono.injective (h₁.trans h₂.symm)
  set L0 := lInt ρd b α 0
  have hL0 : 0 ≤ L0 := lInt_nonneg hαp 0
  set lp := ω * L0 / ρd
  have hlp : 0 ≤ lp := by positivity
  have hneg : charFun ρd b ω α (-(ω + 1)) < 0 := by
    rw [charFun_eq]
    have := lInt_nonneg (ρd := ρd) (b := b) hαp (-(ω + 1))
    have h : ρd * (-(ω + 1) / ω + 1) = -(ρd / ω) := by field_simp; ring
    have : 0 < ρd / ω := div_pos hρ hω
    linarith
  have hpos : 0 < charFun ρd b ω α lp := by
    rw [charFun_eq]
    have := lInt_antitone (b := b) hαc hαp hρ hlp
    have h : ρd * (lp / ω + 1) = L0 + ρd := by simp only [lp]; field_simp
    linarith
  obtain ⟨lam, -, hlam⟩ := intermediate_value_Icc (by linarith : -(ω + 1) ≤ lp)
    (continuous_charFun hαc).continuousOn ⟨hneg.le, hpos.le⟩
  exact ⟨lam, hlam⟩

/-- For `ρd > 0`, `ω > 0` and `α` continuous and positive on `[0, 1]`, at a root `λ` of the
characteristic function, `λ > 0` exactly when
`∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s)) ds) dx > ρd` (the source's condition (5.12)). -/
theorem charFun_root_pos_iff (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) {lam : ℝ} (hlam : charFun ρd b ω α lam = 0) :
    0 < lam ↔
      ρd < ∫ x in (0 : ℝ)..1, α x * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s)) := by
  have hmono := strictMono_charFun (b := b) hρ hω hαc hαp
  rw [← hmono.lt_iff_lt, hlam, charFun]
  simp only [zero_div, zero_add, mul_one, sub_zero, sub_neg]

/-- For `ρd > 0`, `ω > 0` and `α` continuous and positive on `[0, 1]`, at a root `λ` of the
characteristic function, `λ < 0` exactly when
`∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s)) ds) dx < ρd` (the source's condition (5.13)). -/
theorem charFun_root_neg_iff (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) {lam : ℝ} (hlam : charFun ρd b ω α lam = 0) :
    lam < 0 ↔
      (∫ x in (0 : ℝ)..1, α x * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s))) < ρd := by
  have hmono := strictMono_charFun (b := b) hρ hω hαc hαp
  rw [← hmono.lt_iff_lt, hlam, charFun]
  simp only [zero_div, zero_add, mul_one, sub_zero, sub_pos]

/-- For `ρd > 0` and `α` continuous on `[0, 1]`, every solution of the eigenvalue problem is the
explicit eigenvector `Ω(x) = (ω / ρd) A exp ((1/ρd) ∫₀ˣ (b - α(s) - λ) ds)` on `[0, 1]`. -/
theorem IsEigenSolution.eq_eigenvector (hρ : 0 < ρd) (hαc : ContinuousOn α (Icc 0 1)) {lam A : ℝ}
    {Ω : ℝ → ℝ} (h : IsEigenSolution ρd b ω α lam Ω A) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      Ω x = ω / ρd * A * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam)) := by
  intro x hx
  rw [eq_mul_exp_of_hasDerivAt hρ.ne' (continuousOn_rate (b := b) hαc lam)
    h.continuousOn h.hasDerivAt x hx, h.boundary]

/-- **Real eigenvalues.** For `ρd > 0`, `ω > 0` and `α` continuous on `[0, 1]`, a real
`λ` has a nontrivial solution `(Ω, A)` of the eigenvalue problem exactly when it is a root of the
characteristic function, that is, when `ρd (λ / ω + 1) = ∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α - λ))`. -/
theorem exists_eigenSolution_iff (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (lam : ℝ) :
    (∃ Ω A, IsEigenSolution ρd b ω α lam Ω A ∧ ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ↔
      charFun ρd b ω α lam = 0 := by
  constructor
  · rintro ⟨Ω, A, h, hne⟩
    have heq := h.eq_eigenvector hρ hαc
    have hA : A ≠ 0 := by
      intro hA
      exact hne ⟨hA, fun x hx => by rw [heq x hx, hA]; ring⟩
    have hbal := h.balance
    have hint : (∫ x in (0 : ℝ)..1, α x * Ω x) = ω / ρd * A * lInt ρd b α lam := by
      rw [lInt, ← intervalIntegral.integral_const_mul]
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [heq x hx]; ring
    rw [hint] at hbal
    have h2 : ω / ρd * lInt ρd b α lam = lam + ω :=
      mul_right_cancel₀ hA (by linear_combination hbal)
    rw [charFun_eq]
    field_simp at h2 ⊢
    linarith
  · intro hroot
    refine ⟨fun x => Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam)), ρd / ω,
      ⟨continuousOn_eigenExp hαc lam, fun x hx => ?_, ?_, ?_⟩, fun h => ?_⟩
    · have := ((hasDerivAt_primitive (continuousOn_rate (b := b) hαc lam)
        hx).const_mul (1 / ρd)).exp
      convert this using 1
      field_simp
    · rw [charFun_eq] at hroot
      change lInt ρd b α lam = _
      field_simp at hroot ⊢
      linarith
    · simp only [integral_same, mul_zero, Real.exp_zero]
      field_simp
    · exact (div_pos hρ hω).ne' h.1

/-- For `ρd > 0`, `ω > 0` and `α` continuous on `[0, 1]`, at a root `λ` of the characteristic
function there is a normalized solution of the eigenvalue problem with `∫₀¹ Ω = 1`, `Ω > 0` on
`[0, 1]` and `A > 0`. -/
theorem exists_pos_eigenSolution (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    {lam : ℝ} (hroot : charFun ρd b ω α lam = 0) :
    ∃ Ω A, IsEigenSolution ρd b ω α lam Ω A ∧ (∫ x in (0 : ℝ)..1, Ω x) = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < Ω x) ∧ 0 < A := by
  set E : ℝ → ℝ := fun x => Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - lam))
  set N := ∫ x in (0 : ℝ)..1, E x
  have hN : 0 < N := intervalIntegral_pos_of_pos_on
    (intervalIntegrable01 (continuousOn_eigenExp hαc lam)) (fun x _ => Real.exp_pos _) zero_lt_one
  refine ⟨fun x => E x / N, ρd / (ω * N),
    ⟨(continuousOn_eigenExp hαc lam).div_const N, fun x hx => ?_, ?_, ?_⟩, ?_,
    fun x _ => div_pos (Real.exp_pos _) hN, by positivity⟩
  · have := (((hasDerivAt_primitive (continuousOn_rate (b := b) hαc lam)
      hx).const_mul (1 / ρd)).exp).div_const N
    simp only [E]
    convert this using 1
    field_simp
  · rw [charFun_eq] at hroot
    have : (∫ x in (0 : ℝ)..1, α x * (E x / N)) = lInt ρd b α lam / N := by
      rw [lInt, ← intervalIntegral.integral_div]
      congr 1; funext x; ring
    rw [this]
    field_simp at hroot ⊢
    linarith
  · simp only [E, integral_same, mul_zero, Real.exp_zero]
    field_simp
  · rw [intervalIntegral.integral_div, div_self hN.ne']

/-- For `ρd > 0`, `ω > 0` and `α` continuous and positive on `[0, 1]`, normalized solutions of the
eigenvalue problem are unique: two solutions with `∫₀¹ Ω = 1` have the same eigenvalue, the same
`A`, and agree on `[0, 1]`. -/
theorem eigenSolution_unique (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) {l₁ l₂ A₁ A₂ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : IsEigenSolution ρd b ω α l₁ Ω₁ A₁) (hn₁ : (∫ x in (0 : ℝ)..1, Ω₁ x) = 1)
    (h₂ : IsEigenSolution ρd b ω α l₂ Ω₂ A₂) (hn₂ : (∫ x in (0 : ℝ)..1, Ω₂ x) = 1) :
    l₁ = l₂ ∧ A₁ = A₂ ∧ EqOn Ω₁ Ω₂ (Icc 0 1) := by
  have hnt : ∀ {l A : ℝ} {Ω : ℝ → ℝ}, (∫ x in (0 : ℝ)..1, Ω x) = 1 →
      ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0) := by
    intro l A Ω hn h
    have : (∫ x in (0 : ℝ)..1, Ω x) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact h.2 x hx
    rw [hn, intervalIntegral.integral_zero] at this
    exact one_ne_zero this
  have r₁ := (exists_eigenSolution_iff hρ hω hαc l₁).1 ⟨Ω₁, A₁, h₁, hnt (l := l₁) hn₁⟩
  have r₂ := (exists_eigenSolution_iff hρ hω hαc l₂).1 ⟨Ω₂, A₂, h₂, hnt (l := l₂) hn₂⟩
  have hl : l₁ = l₂ := (strictMono_charFun hρ hω hαc hαp).injective (r₁.trans r₂.symm)
  subst hl
  set E : ℝ → ℝ := fun x => Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s - l₁))
  have hint : ∀ {A : ℝ} {Ω : ℝ → ℝ}, IsEigenSolution ρd b ω α l₁ Ω A →
      (∫ x in (0 : ℝ)..1, Ω x) = ω / ρd * A * ∫ x in (0 : ℝ)..1, E x := by
    intro A Ω h
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact h.eq_eigenvector hρ hαc x hx
  have hA : A₁ = A₂ := by
    have e₁ := hint h₁
    have e₂ := hint h₂
    rw [hn₁] at e₁
    rw [hn₂] at e₂
    have hne : ω / ρd * ∫ x in (0 : ℝ)..1, E x ≠ 0 := by
      intro h0; rw [mul_right_comm, h0, zero_mul] at e₁; exact one_ne_zero e₁
    exact mul_right_cancel₀ hne (by linear_combination e₂ - e₁)
  refine ⟨rfl, hA, fun x hx => ?_⟩
  rw [h₁.eq_eigenvector hρ hαc x hx, h₂.eq_eigenvector hρ hαc x hx, hA]

/-- **Linearization (Proposition 5.3 of the source).** For `ρd > 0`, a constant `ω > 0` and a return
rate `α` continuous and positive on `[0, 1]`, the eigenvalue problem (5.8)–(5.10) has a unique real
eigenvalue `λ`: the unique root of
`ρd (λ / ω + 1) = ∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s) - λ) ds) dx`. It has a solution with
`∫₀¹ Ω = 1`, `Ω > 0` on `[0, 1]` and `A > 0`, and `λ > 0` exactly when
`∫₀¹ α(x) exp ((1/ρd) ∫₀ˣ (b - α(s)) ds) dx > ρd`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.3. -/
theorem linearization_eigenvalue (hρ : 0 < ρd) (hω : 0 < ω) (hαc : ContinuousOn α (Icc 0 1))
    (hαp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x) :
    ∃ lam, charFun ρd b ω α lam = 0 ∧
      (∀ l, (∃ Ω A, IsEigenSolution ρd b ω α l Ω A ∧ ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ↔
        l = lam) ∧
      (∃ Ω A, IsEigenSolution ρd b ω α lam Ω A ∧ (∫ x in (0 : ℝ)..1, Ω x) = 1 ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 < Ω x) ∧ 0 < A) ∧
      (0 < lam ↔
        ρd < ∫ x in (0 : ℝ)..1, α x * Real.exp ((1 / ρd) * ∫ s in (0 : ℝ)..x, (b - α s))) := by
  obtain ⟨lam, hlam, huniq⟩ := existsUnique_charFun_eq_zero (b := b) hρ hω hαc hαp
  refine ⟨lam, hlam, fun l => ?_, exists_pos_eigenSolution hρ hω hαc hlam,
    charFun_root_pos_iff hρ hω hαc hαp hlam⟩
  rw [exists_eigenSolution_iff hρ hω hαc]
  exact ⟨huniq l, fun h => h ▸ hlam⟩

end Eigen

/-! ### The model -/

/-- The reduced PDE model of leukaemic stem cells (Approximation 3 of the source), as its
parameters and feedback functions: maturation speed `ρd > 0`, net division rate `b > 0`, the rate
`α x A` at which proliferating cells of maturity `x ∈ [0, 1]` return to quiescence when there are
`A ≥ 0` quiescent cells, and the activation rate `ω y` of quiescent cells when there are `y ≥ 0`
proliferating cells in total. The feedback functions are continuous, positive, strictly
decreasing (in `A` for `α`) and tend to zero, on the biological domain `x ∈ [0, 1]`, `A, y ≥ 0`;
their values elsewhere play no role. -/
structure Model where
  /-- The maturation speed `ρd`. -/
  ρd : ℝ
  /-- The net division rate `b` of proliferating cells. -/
  b : ℝ
  /-- The return rate `α x A` to quiescence at maturity `x` with `A` quiescent cells. -/
  α : ℝ → ℝ → ℝ
  /-- The activation rate `ω y` of quiescent cells with `y` proliferating cells. -/
  ω : ℝ → ℝ
  ρd_pos : 0 < ρd
  b_pos : 0 < b
  α_continuousOn : ContinuousOn (Function.uncurry α) (Icc 0 1 ×ˢ Ici 0)
  α_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ A : ℝ, 0 ≤ A → 0 < α x A
  α_strictAntiOn : ∀ x ∈ Icc (0 : ℝ) 1, StrictAntiOn (α x) (Ici 0)
  α_tendsto : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (α x) atTop (𝓝 0)
  ω_continuousOn : ContinuousOn ω (Ici 0)
  ω_pos : ∀ y : ℝ, 0 ≤ y → 0 < ω y
  ω_strictAntiOn : StrictAntiOn ω (Ici 0)
  ω_tendsto : Tendsto ω atTop (𝓝 0)

namespace Model

variable (M : Model)

/-- The reproduction integral with `A` quiescent cells,
`ℛ(A) = (1/ρd) ∫₀¹ α(x, A) exp ((1/ρd) ∫₀ˣ (b - α(s, A)) ds) dx`. -/
noncomputable def reproductionIntegral (A : ℝ) : ℝ :=
  (1 / M.ρd) * ∫ x in (0 : ℝ)..1,
    M.α x A * Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A))

/-- The reproduction threshold `ℛ = ℛ(0)
= (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`. -/
noncomputable def reproductionNumber : ℝ := M.reproductionIntegral 0

/-- `(A, Ω)` is a steady state of the model: a time-independent nonnegative solution, with
`A ≥ 0` quiescent cells and density `Ω ≥ 0` of proliferating cells on `[0, 1]`, continuous on
`[0, 1]`, solving `ρd Ω' = (b - α(x, A)) Ω` on `(0, 1)`, the quiescent balance
`ω(Ω_tot) A = ∫₀¹ α(x, A) Ω(x) dx` and the boundary condition `Ω(0) = (ω(Ω_tot) / ρd) A`, where
`Ω_tot = ∫₀¹ Ω`. Values of `Ω` outside `[0, 1]` play no role. -/
structure IsSteadyState (A : ℝ) (Ω : ℝ → ℝ) : Prop where
  quiescent_nonneg : 0 ≤ A
  proliferating_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Ω x
  continuousOn : ContinuousOn Ω (Icc 0 1)
  hasDerivAt : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ω ((M.b - M.α x A) * Ω x / M.ρd) x
  balance : M.ω (∫ x in (0 : ℝ)..1, Ω x) * A = ∫ x in (0 : ℝ)..1, M.α x A * Ω x
  boundary : Ω 0 = M.ω (∫ x in (0 : ℝ)..1, Ω x) / M.ρd * A

/-- `(A, Ω)` is a nonnegative solution of the model for times `t ≥ 0`: `A t ≥ 0` quiescent cells
and density `Ω x t ≥ 0` of proliferating cells at maturity `x ∈ [0, 1]`, `A` continuous on
`[0, ∞)` and `Ω` continuous on `[0, 1] × [0, ∞)`, with, for `t > 0`,
`dA/dt = -ω(Ω_tot(t)) A + ∫₀¹ α(x, A(t)) Ω(x, t) dx`, the transport equation
`∂ₜΩ + ρd ∂ₓΩ = (b - α(x, A(t))) Ω` for `x ∈ (0, 1)`, read as the derivative of `Ω` along the
characteristic direction `(ρd, 1)`, and the boundary condition `Ω(0, t) = (ω(Ω_tot(t)) / ρd) A(t)`,
where `Ω_tot(t) = ∫₀¹ Ω(x, t) dx`. -/
structure IsSolution (A : ℝ → ℝ) (Ω : ℝ → ℝ → ℝ) : Prop where
  quiescent_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ A t
  proliferating_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Ω x t
  continuousOn_quiescent : ContinuousOn A (Ici 0)
  continuousOn_proliferating : ContinuousOn (Function.uncurry Ω) (Icc 0 1 ×ˢ Ici 0)
  hasDerivAt_quiescent : ∀ t : ℝ, 0 < t → HasDerivAt A
    (-M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t + ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t) t
  transport : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun s => Ω (x + M.ρd * s) (t + s)) ((M.b - M.α x (A t)) * Ω x t) 0
  boundary : ∀ t : ℝ, 0 < t → Ω 0 t = M.ω (∫ x in (0 : ℝ)..1, Ω x t) / M.ρd * A t

/-- The zero steady state is globally attractive: every nonnegative solution has
`A(t) → 0` and `Ω_tot(t) = ∫₀¹ Ω(x, t) dx → 0` as `t → ∞`. -/
def ZeroGloballyAttractive : Prop :=
  ∀ A : ℝ → ℝ, ∀ Ω : ℝ → ℝ → ℝ, M.IsSolution A Ω →
    Tendsto A atTop (𝓝 0) ∧ Tendsto (fun t => ∫ x in (0 : ℝ)..1, Ω x t) atTop (𝓝 0)

/-- The zero steady state is (Lyapunov) stable among nonnegative solutions, for the total
population `A(t) + ∫₀¹ Ω(x, t) dx`: for every `ε > 0` there is `δ > 0` such that every
nonnegative solution starting with total population below `δ` keeps it below `ε` for all
`t ≥ 0`. -/
def ZeroStable : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ A : ℝ → ℝ, ∀ Ω : ℝ → ℝ → ℝ, M.IsSolution A Ω →
    A 0 + (∫ x in (0 : ℝ)..1, Ω x 0) < δ →
      ∀ t : ℝ, 0 ≤ t → A t + (∫ x in (0 : ℝ)..1, Ω x t) < ε

/-- Steady states are exactly the time-independent nonnegative solutions. -/
theorem isSolution_const_iff (A : ℝ) (Ω : ℝ → ℝ) :
    M.IsSolution (fun _ => A) (fun x _ => Ω x) ↔ M.IsSteadyState A Ω := by
  constructor
  · intro h
    refine ⟨h.quiescent_nonneg 0 le_rfl, fun x hx => h.proliferating_nonneg 0 le_rfl x hx, ?_,
      fun x hx => ?_, ?_, h.boundary 1 one_pos⟩
    · exact h.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, le_rfl⟩
    · have ht := h.transport 1 one_pos x hx
      have hlin : HasDerivAt (fun y : ℝ => (y - x) / M.ρd) (1 / M.ρd) x := by
        simpa using ((hasDerivAt_id x).sub_const x).div_const M.ρd
      have hcomp := (show HasDerivAt (fun s => Ω (x + M.ρd * s)) ((M.b - M.α x A) * Ω x)
          ((x - x) / M.ρd) by rw [sub_self, zero_div]; exact ht).comp x hlin
      have hfun : ((fun s => Ω (x + M.ρd * s)) ∘ fun y : ℝ => (y - x) / M.ρd) = Ω := by
        funext y
        simp only [Function.comp_apply]
        congr 1
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ M.ρd_pos.ne']
        ring
      rw [hfun] at hcomp
      exact hcomp.congr_deriv (by rw [mul_one_div])
    · have h1 := h.hasDerivAt_quiescent 1 one_pos
      have h2 := (hasDerivAt_const (1 : ℝ) A).unique h1
      linarith
  · intro h
    refine ⟨fun _ _ => h.quiescent_nonneg, fun _ _ x hx => h.proliferating_nonneg x hx,
      continuousOn_const, ?_, fun t _ => ?_, fun t _ x hx => ?_, fun _ _ => h.boundary⟩
    · exact h.continuousOn.comp continuousOn_fst fun p hp => hp.1
    · have h0 : -M.ω (∫ x in (0 : ℝ)..1, Ω x) * A + ∫ x in (0 : ℝ)..1, M.α x A * Ω x = 0 := by
        rw [← h.balance]; ring
      rw [h0]
      exact hasDerivAt_const t A
    · have hlin : HasDerivAt (fun s : ℝ => x + M.ρd * s) M.ρd 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul M.ρd).const_add x
      have hΩ := h.hasDerivAt x hx
      rw [show x = x + M.ρd * 0 by ring] at hΩ
      have := hΩ.comp 0 hlin
      simp only [mul_zero, add_zero] at this
      exact this.congr_deriv (div_mul_cancel₀ _ M.ρd_pos.ne')

/-- **Continuity in maturity.** At each fixed quiescent population $A\ge0$, the return rate
$x\mapsto\alpha(x,A)$ is continuous on $[0,1]$. -/
theorem continuousOn_rateAt {A : ℝ} (hA : 0 ≤ A) :
    ContinuousOn (fun x => M.α x A) (Icc 0 1) :=
  M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, hA⟩

private theorem reproductionIntegral_eq (A : ℝ) :
    M.reproductionIntegral A = (1 / M.ρd) * kInt M.ρd M.b (fun x => M.α x A) :=
  rfl

/-- **Threshold normalization.** The reproduction integral at $A$ exceeds one exactly when
the unnormalized integral for $x\mapsto\alpha(x,A)$ exceeds the maturation speed. -/
theorem one_lt_reproductionIntegral_iff (A : ℝ) :
    1 < M.reproductionIntegral A ↔ M.ρd < kInt M.ρd M.b (fun x => M.α x A) := by
  rw [reproductionIntegral_eq, one_div, lt_inv_mul_iff₀ M.ρd_pos, mul_one]

private theorem reproductionIntegral_eq_one_iff (A : ℝ) :
    M.reproductionIntegral A = 1 ↔ kInt M.ρd M.b (fun x => M.α x A) = M.ρd := by
  rw [reproductionIntegral_eq, one_div, inv_mul_eq_one₀ M.ρd_pos.ne']
  exact eq_comm

/-- **Strict decrease with the quiescent population.** The auxiliary integral for the rate
$x\mapsto\alpha(x,A)$ decreases strictly as $A$ increases on $[0,\infty)$. -/
theorem strictAntiOn_hInt :
    StrictAntiOn (fun A => hInt M.ρd M.b (fun x => M.α x A)) (Ici 0) := by
  intro A₁ h₁ A₂ h₂ hlt
  exact hInt_lt_hInt M.ρd_pos (M.continuousOn_rateAt h₂) (M.continuousOn_rateAt h₁)
    fun x hx => M.α_strictAntiOn x hx h₁ h₂ hlt

/-- The extension of `α` to all of `ℝ²`, continuous, agreeing with `α` on `[0, 1] × [0, ∞)`. -/
private noncomputable def αbar (x A : ℝ) : ℝ := M.α (clamp01 x) (max 0 A)

private theorem continuous_αbar : Continuous (Function.uncurry M.αbar) := by
  have hmap : Continuous fun p : ℝ × ℝ => (clamp01 p.1, max 0 p.2) :=
    (continuous_clamp01.comp continuous_fst).prodMk (continuous_const.max continuous_snd)
  exact M.α_continuousOn.comp_continuous hmap fun p => ⟨clamp01_mem p.1, le_max_left _ _⟩

private theorem αbar_eq {x A : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A) : M.αbar x A = M.α x A := by
  simp [αbar, clamp01_of_mem hx, max_eq_right hA]

/-- `A ↦ ℛ(A)` is continuous on `[0, ∞)`. -/
theorem continuousOn_reproductionIntegral : ContinuousOn M.reproductionIntegral (Ici 0) := by
  have hα := M.continuous_αbar
  have hin : Continuous fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, (M.b - M.αbar s p.1) := by
    refine continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (f := fun p s => M.b - M.αbar s p.1) ?_ continuous_snd
    exact continuous_const.sub (hα.comp (continuous_snd.prodMk
      (continuous_fst.comp continuous_fst)))
  have hout : Continuous (Function.uncurry fun (A x : ℝ) =>
      M.αbar x A * Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.αbar s A))) :=
    (hα.comp (continuous_snd.prodMk continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.mul hin))
  have hc := (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hout 0
    1).const_mul (1 / M.ρd)
  refine hc.continuousOn.congr fun A hA => ?_
  simp only [reproductionIntegral]
  congr 1
  refine integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hin' : (∫ s in (0 : ℝ)..x, (M.b - M.α s A)) = ∫ s in (0 : ℝ)..x, (M.b - M.αbar s A) := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hx.1] at hs
    simp only [M.αbar_eq ⟨hs.1, hs.2.trans hx.2⟩ hA]
  simp only [hin', M.αbar_eq hx hA]

/-- `ℛ(A) → 0` as `A → ∞`. -/
theorem tendsto_reproductionIntegral_atTop : Tendsto M.reproductionIntegral atTop (𝓝 0) := by
  -- `∫₀¹ α(x, A) dx → 0` by dominated convergence
  have hα := M.continuous_αbar
  have hdom : Tendsto (fun A => ∫ x in (0 : ℝ)..1, M.αbar x A) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => M.αbar x 0) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun A => (hα.comp
        (continuous_id.prodMk (continuous_const (y := A)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with A hA
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := Ioc_subset_Icc_self hx
      rw [M.αbar_eq hx' hA, M.αbar_eq hx' le_rfl, Real.norm_eq_abs,
        abs_of_pos (M.α_pos x hx' A hA)]
      rcases eq_or_lt_of_le hA with h | h
      · rw [← h]
      · exact (M.α_strictAntiOn x hx' (le_refl (0 : ℝ)) hA h).le
    · exact (hα.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).intervalIntegrable
        0 1
    · refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := Ioc_subset_Icc_self hx
      refine (M.α_tendsto x hx').congr' ?_
      filter_upwards [eventually_ge_atTop 0] with A hA
      rw [M.αbar_eq hx' hA]
  rw [intervalIntegral.integral_zero] at hdom
  have hαA : ∀ A : ℝ, Continuous fun x => M.αbar x A := fun A =>
    hα.comp (continuous_id.prodMk continuous_const)
  have hbound : ∀ A, 0 ≤ A → M.reproductionIntegral A ≤
      (1 / M.ρd) * (Real.exp (M.b / M.ρd) * ∫ x in (0 : ℝ)..1, M.αbar x A) := by
    intro A hA
    rw [reproductionIntegral]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 M.ρd_pos).le
    rw [← intervalIntegral.integral_const_mul]
    have hc := M.continuousOn_rateAt hA
    refine integral_mono_on zero_le_one
      (intervalIntegrable01 (hc.mul (continuousOn_expo (ρ := M.ρd) (b := M.b) hc)))
      ((continuous_const.mul (hαA A)).intervalIntegrable 0 1) fun x hx => ?_
    simp only [M.αbar_eq hx hA]
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (M.α_pos x hx A hA).le
    rw [Real.exp_le_exp]
    have hle : (∫ s in (0 : ℝ)..x, (M.b - M.α s A)) ≤ M.b := by
      calc (∫ s in (0 : ℝ)..x, (M.b - M.α s A)) ≤ ∫ _ in (0 : ℝ)..x, M.b := by
            refine integral_mono_on hx.1 (intervalIntegrable0x (continuousOn_const.sub hc) hx)
              intervalIntegrable_const fun s hs => ?_
            have := M.α_pos s ⟨hs.1, hs.2.trans hx.2⟩ A hA
            linarith
        _ = x * M.b := by simp
        _ ≤ M.b := by have := M.b_pos; nlinarith [hx.2]
    have h1 := mul_le_mul_of_nonneg_left hle (one_div_pos.2 M.ρd_pos).le
    linarith [show (1 / M.ρd) * M.b = M.b / M.ρd by ring]
  have hlim : Tendsto (fun A => (1 / M.ρd) * (Real.exp (M.b / M.ρd) *
      ∫ x in (0 : ℝ)..1, M.αbar x A)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hdom.const_mul (Real.exp (M.b / M.ρd))).const_mul (1 / M.ρd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with A hA
    rw [reproductionIntegral]
    refine mul_nonneg (by have := M.ρd_pos; positivity) (integral_nonneg zero_le_one fun x hx => ?_)
    exact mul_nonneg (M.α_pos x hx A hA).le (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 0] with A hA
    exact hbound A hA

private theorem continuousOn_growth {A : ℝ} (hA : 0 ≤ A) :
    ContinuousOn (fun s => M.b - M.α s A) (Icc 0 1) :=
  continuousOn_const.sub (M.continuousOn_rateAt hA)

variable {M} in
private theorem IsSteadyState.formula {A : ℝ} {Ω : ℝ → ℝ} (h : M.IsSteadyState A Ω) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      Ω x = Ω 0 * Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A)) :=
  eq_mul_exp_of_hasDerivAt M.ρd_pos.ne' (M.continuousOn_growth h.quiescent_nonneg) h.continuousOn
    h.hasDerivAt

private theorem integrals_of_formula {A c : ℝ} {Ω : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1,
      Ω x = c * Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A))) :
    (∫ x in (0 : ℝ)..1, Ω x) =
        c * ∫ x in (0 : ℝ)..1, Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A)) ∧
      (∫ x in (0 : ℝ)..1, M.α x A * Ω x) = c * kInt M.ρd M.b (fun x => M.α x A) := by
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact hf x hx
  · rw [kInt, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hf x hx]; ring

variable {M} in
/-- In the leukaemic stem cell model (`Model`: maturation speed `ρd > 0`, net division rate
`b > 0`, return rate `α(x, A)` and activation rate `ω(y)` continuous, positive, strictly
decreasing in `A` and in `y`, and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), with the
reproduction integral `ℛ(A) = (1/ρd) ∫₀¹ α(x, A) exp ((1/ρd) ∫₀ˣ (b - α(s, A)) ds) dx`, a nonzero
steady state `(A, Ω)` has `A > 0`, `Ω > 0` on `[0, 1]` and `ℛ(A) = 1`. -/
theorem IsSteadyState.pos_of_nonzero {A : ℝ} {Ω : ℝ → ℝ} (h : M.IsSteadyState A Ω)
    (hne : ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) :
    0 < A ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < Ω x) ∧ M.reproductionIntegral A = 1 := by
  have hf := h.formula
  have hc0 : 0 ≤ Ω 0 := h.proliferating_nonneg 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨-, hK⟩ := M.integrals_of_formula hf
  have hTnn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x := integral_nonneg zero_le_one h.proliferating_nonneg
  have hω := M.ω_pos _ hTnn
  have hcpos : 0 < Ω 0 := by
    rcases eq_or_lt_of_le hc0 with h0 | h0
    · exfalso
      apply hne
      refine ⟨?_, fun x hx => by rw [hf x hx, ← h0, zero_mul]⟩
      have hb := h.balance
      rw [hK, ← h0, zero_mul] at hb
      exact (mul_eq_zero.1 hb).resolve_left hω.ne'
    · exact h0
  have hApos : 0 < A := by
    rcases eq_or_lt_of_le h.quiescent_nonneg with h0 | h0
    · exfalso
      have hb := h.boundary
      rw [← h0, mul_zero] at hb
      linarith
    · exact h0
  refine ⟨hApos, fun x hx => by rw [hf x hx]; positivity, ?_⟩
  rw [reproductionIntegral_eq_one_iff]
  have hb := h.balance
  have hbd : M.ω (∫ x in (0 : ℝ)..1, Ω x) * A = M.ρd * Ω 0 := by
    rw [h.boundary]; field_simp [M.ρd_pos.ne']
  rw [hK, hbd] at hb
  exact mul_left_cancel₀ hcpos.ne' (by linarith)

/-- Zero is a steady state. -/
theorem isSteadyState_zero : M.IsSteadyState 0 (fun _ => 0) where
  quiescent_nonneg := le_rfl
  proliferating_nonneg _ _ := le_rfl
  continuousOn := continuousOn_const
  hasDerivAt x _ := by simpa using hasDerivAt_const x (0 : ℝ)
  balance := by simp
  boundary := by simp

private theorem hInt_eq_of_nonzero {A : ℝ} {Ω : ℝ → ℝ} (h : M.IsSteadyState A Ω)
    (hne : ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) :
    0 < A ∧ M.b * hInt M.ρd M.b (fun x => M.α x A) = M.ρd := by
  obtain ⟨hA, -, hR⟩ := h.pos_of_nonzero hne
  rw [reproductionIntegral_eq_one_iff, kInt_eq_iff M.ρd_pos (M.continuousOn_rateAt hA.le)] at hR
  exact ⟨hA, hR⟩

/-- **Steady states (Proposition 5.2 of the source).** In the leukaemic stem cell model (`Model`:
maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and activation rate
`ω(y)` continuous, positive, strictly decreasing in `A` and in `y`, and tending to `0`, on
`x ∈ [0, 1]` and `A, y ≥ 0`), with `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, a
nonzero steady state exists if and only if `ℛ > 1`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.2. -/
theorem exists_nonzero_steadyState_iff :
    (∃ A Ω, M.IsSteadyState A Ω ∧ ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ↔
      1 < M.reproductionNumber := by
  constructor
  · rintro ⟨A, Ω, h, hne⟩
    obtain ⟨hA, hH⟩ := M.hInt_eq_of_nonzero h hne
    have hlt := M.strictAntiOn_hInt (le_refl (0 : ℝ)) hA.le hA
    simp only at hlt
    rw [reproductionNumber, one_lt_reproductionIntegral_iff,
      kInt_sub_pos_iff M.ρd_pos (M.continuousOn_rateAt le_rfl)]
    nth_rewrite 1 [← hH]
    exact mul_lt_mul_of_pos_left hlt M.b_pos
  · intro hR
    obtain ⟨A₁, hA₁, hA₁0⟩ := ((M.tendsto_reproductionIntegral_atTop.eventually
      (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 0)).exists
    obtain ⟨A, hAI, hA1⟩ := intermediate_value_Icc' hA₁0
      (M.continuousOn_reproductionIntegral.mono Icc_subset_Ici_self) ⟨hA₁.le, hR.le⟩
    have hApos : 0 < A := by
      rcases eq_or_lt_of_le hAI.1 with h0 | h0
      · exfalso; rw [← h0] at hA1; exact hR.ne' hA1
      · exact h0
    have hc := M.continuousOn_rateAt hApos.le
    have hK : kInt M.ρd M.b (fun x => M.α x A) = M.ρd := (M.reproductionIntegral_eq_one_iff A).1 hA1
    set E := ∫ x in (0 : ℝ)..1, Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A))
    have hE : 0 < E := intervalIntegral_pos_of_pos_on
      (intervalIntegrable01 (continuousOn_expo hc)) (fun _ _ => Real.exp_pos _) zero_lt_one
    set g : ℝ → ℝ := fun c => c - M.ω (c * E) / M.ρd * A
    set C := M.ω 0 / M.ρd * A
    have hω0 := M.ω_pos 0 le_rfl
    have hC : 0 ≤ C := by have := M.ρd_pos; positivity
    have hgc : ContinuousOn g (Icc 0 C) := by
      refine continuousOn_id.sub (((M.ω_continuousOn.comp (continuousOn_id.mul continuousOn_const)
        fun c hc => ?_).div_const _).mul continuousOn_const)
      exact mul_nonneg hc.1 hE.le
    have hg0 : g 0 < 0 := by
      simp only [g, zero_mul, zero_sub, neg_lt_zero]
      have := M.ρd_pos
      positivity
    have hgC : 0 ≤ g C := by
      have hle : M.ω (C * E) ≤ M.ω 0 :=
        M.ω_strictAntiOn.antitoneOn (le_refl (0 : ℝ)) (mul_nonneg hC hE.le) (mul_nonneg hC hE.le)
      have : M.ω (C * E) / M.ρd * A ≤ M.ω 0 / M.ρd * A :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle M.ρd_pos.le) hApos.le
      simp only [g]
      linarith
    obtain ⟨c, hcI, hgc0⟩ := intermediate_value_Icc hC hgc ⟨hg0.le, hgC⟩
    have hcpos : 0 < c := by
      rcases eq_or_lt_of_le hcI.1 with h0 | h0
      · exfalso; rw [← h0] at hgc0; exact hg0.ne hgc0
      · exact h0
    have hfix : c = M.ω (c * E) / M.ρd * A := by simp only [g] at hgc0; linarith
    set Ω : ℝ → ℝ := fun x => c * Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A))
    obtain ⟨hT, hKΩ⟩ := M.integrals_of_formula (Ω := Ω) (c := c) (A := A) fun _ _ => rfl
    refine ⟨A, Ω, ⟨hApos.le, fun x _ => by positivity,
      continuousOn_const.mul (continuousOn_expo hc), fun x hx => ?_, ?_, ?_⟩,
      fun h => hApos.ne' h.1⟩
    · have := ((hasDerivAt_primitive (M.continuousOn_growth hApos.le) hx).const_mul
        (1 / M.ρd)).exp.const_mul c
      simp only [Ω]
      convert this using 1
      field_simp
    · rw [hKΩ, hK, hT]
      have : M.ω (c * E) * A = M.ρd * c := by
        nth_rewrite 2 [hfix]; field_simp [M.ρd_pos.ne']
      linarith
    · rw [hT]
      simp only [Ω, integral_same, mul_zero, Real.exp_zero, mul_one]
      exact hfix

/-- **Uniqueness of the nonzero steady state.** In the leukaemic stem cell model (`Model`:
maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and activation rate
`ω(y)` continuous, positive, strictly decreasing in `A` and in `y`, and tending to `0`, on
`x ∈ [0, 1]` and `A, y ≥ 0`), two nonzero steady states have the same number of quiescent cells
and agree on `[0, 1]`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.2. -/
theorem nonzero_steadyState_unique {A₁ A₂ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} (h₁ : M.IsSteadyState A₁ Ω₁)
    (hne₁ : ¬ (A₁ = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω₁ x = 0)) (h₂ : M.IsSteadyState A₂ Ω₂)
    (hne₂ : ¬ (A₂ = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω₂ x = 0)) :
    A₁ = A₂ ∧ EqOn Ω₁ Ω₂ (Icc 0 1) := by
  obtain ⟨hA₁, hH₁⟩ := M.hInt_eq_of_nonzero h₁ hne₁
  obtain ⟨hA₂, hH₂⟩ := M.hInt_eq_of_nonzero h₂ hne₂
  have hA : A₁ = A₂ := M.strictAntiOn_hInt.injOn hA₁.le hA₂.le
    (mul_left_cancel₀ M.b_pos.ne' (hH₁.trans hH₂.symm))
  subst hA
  set E := ∫ x in (0 : ℝ)..1, Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s A₁))
  have hfix : ∀ {Ω : ℝ → ℝ}, M.IsSteadyState A₁ Ω → Ω 0 = M.ω (Ω 0 * E) / M.ρd * A₁ := by
    intro Ω h
    have hT := (M.integrals_of_formula h.formula).1
    rw [← hT]
    exact h.boundary
  have key : ∀ {c c' : ℝ}, 0 ≤ c → c ≤ c' → c = M.ω (c * E) / M.ρd * A₁ →
      c' = M.ω (c' * E) / M.ρd * A₁ → c' ≤ c := by
    intro c c' hc hcc' e e'
    have hE : 0 ≤ E := integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
    have hle : M.ω (c' * E) ≤ M.ω (c * E) :=
      M.ω_strictAntiOn.antitoneOn (mul_nonneg hc hE) (mul_nonneg (hc.trans hcc') hE)
        (mul_le_mul_of_nonneg_right hcc' hE)
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle M.ρd_pos.le) hA₁.le
  have hc₁ := h₁.proliferating_nonneg 0 (left_mem_Icc.2 zero_le_one)
  have hc₂ := h₂.proliferating_nonneg 0 (left_mem_Icc.2 zero_le_one)
  have hc : Ω₁ 0 = Ω₂ 0 := by
    rcases le_total (Ω₁ 0) (Ω₂ 0) with h | h
    · exact le_antisymm h (key hc₁ h (hfix h₁) (hfix h₂))
    · exact le_antisymm (key hc₂ h (hfix h₂) (hfix h₁)) h
  refine ⟨rfl, fun x hx => ?_⟩
  rw [h₁.formula x hx, h₂.formula x hx, hc]

/-- **Steady states and the threshold (Proposition 5.2 of the source).** In the leukaemic stem cell
model (`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and
activation rate `ω(y)` continuous, positive, strictly decreasing in `A` and in `y`, and tending to
`0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), with
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, zero is always a steady state; a
nonzero steady state exists if and only if `ℛ > 1`; two nonzero steady states agree; and a nonzero
steady state `(A, Ω)` has `A > 0`, `Ω > 0` on `[0, 1]` and `ℛ(A) = 1`, where
`ℛ(A) = (1/ρd) ∫₀¹ α(x, A) exp ((1/ρd) ∫₀ˣ (b - α(s, A)) ds) dx`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.2. -/
theorem steadyState_threshold :
    M.IsSteadyState 0 (fun _ => 0) ∧
      ((∃ A Ω, M.IsSteadyState A Ω ∧ ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ↔
        1 < M.reproductionNumber) ∧
      (∀ A₁ A₂ : ℝ, ∀ Ω₁ Ω₂ : ℝ → ℝ, M.IsSteadyState A₁ Ω₁ →
        ¬ (A₁ = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω₁ x = 0) → M.IsSteadyState A₂ Ω₂ →
        ¬ (A₂ = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω₂ x = 0) → A₁ = A₂ ∧ EqOn Ω₁ Ω₂ (Icc 0 1)) ∧
      (∀ A : ℝ, ∀ Ω : ℝ → ℝ, M.IsSteadyState A Ω → ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0) →
        0 < A ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < Ω x) ∧ M.reproductionIntegral A = 1) :=
  ⟨M.isSteadyState_zero, M.exists_nonzero_steadyState_iff,
    fun _ _ _ _ h₁ hne₁ h₂ hne₂ => M.nonzero_steadyState_unique h₁ hne₁ h₂ hne₂,
    fun _ _ h hne => h.pos_of_nonzero hne⟩

/-- **Linearization at zero.** In the leukaemic stem cell model (`Model`: maturation speed `ρd > 0`,
net division rate `b > 0`, return rate `α(x, A)` and activation rate `ω(y)` continuous, positive,
strictly decreasing in `A` and in `y`, and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), with
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, the eigenvalue `λ` of the problem
linearized at zero, the root of `charFun ρd b ω(0) α(·, 0)`, is positive exactly when `ℛ > 1`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Propositions 5.3 and 5.5. -/
theorem zero_eigenvalue_pos_iff {lam : ℝ}
    (hlam : charFun M.ρd M.b (M.ω 0) (fun x => M.α x 0) lam = 0) :
    0 < lam ↔ 1 < M.reproductionNumber := by
  rw [charFun_root_pos_iff M.ρd_pos (M.ω_pos 0 le_rfl) (M.continuousOn_rateAt le_rfl)
    (fun x hx => M.α_pos x hx 0 le_rfl) hlam, reproductionNumber, one_lt_reproductionIntegral_iff]
  rfl

/-- **`x`-independent return rate.** In the leukaemic stem cell model (`Model`: maturation speed
`ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and activation rate `ω(y)` continuous,
positive, strictly decreasing in `A` and in `y`, and tending to `0`, on `x ∈ [0, 1]` and
`A, y ≥ 0`), with `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`: if `α(x, 0) = a`
for all `x ∈ [0, 1]`, then `ℛ > 1` exactly when `a > b*`, where `b* = conjugateRate ρd b` is the
second root of `b exp (-b / ρd) = b* exp (-b* / ρd)` (with `b* = ρd` when `b = ρd`).

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Propositions 5.1 and 5.2. -/
theorem one_lt_reproductionNumber_iff_of_const {a : ℝ} (ha : ∀ x ∈ Icc (0 : ℝ) 1, M.α x 0 = a) :
    1 < M.reproductionNumber ↔ conjugateRate M.ρd M.b < a := by
  rw [reproductionNumber, one_lt_reproductionIntegral_iff, kInt_congr (r₂ := fun _ => a) ha]
  exact lt_integral_const_iff M.ρd_pos M.b_pos a

end Model

end Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction
