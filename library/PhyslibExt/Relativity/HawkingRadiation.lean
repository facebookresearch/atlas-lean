/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import PhyslibExt.Relativity.HawkingBogoliubov
public import PhyslibExt.Relativity.OppenheimerSnyder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hawking radiation and the Hawking temperature of a black hole

This module formalizes the Fock-space particle creation, two-mode Hawking–Unruh squeezed-state
distribution, and temperature-uniqueness theorems associated with Hawking radiation for a
Schwarzschild black hole of mass `M > 0`, building on `PhyslibExt.Relativity.HawkingBogoliubov`
and `PhyslibExt.Relativity.OppenheimerSnyder`.

## i. Overview

Four components connect classical Schwarzschild horizon kinematics to quantum thermal emission:

1. **Surface gravity and dust-collapse peeling.** For the Schwarzschild lapse `f(r) = 1 - 2 M / r`,
   `f'(2 M) / 2 = 1 / (4 M) = κ`. Using `OppenheimerSnyder.retardedTime` from homogeneous dust
   collapse, `exp(-κ · retardedTime M C τ) / (τ_H - τ)` converges to a strictly positive finite
   limit as the surface proper time `τ` approaches horizon crossing `τ_H = C - 4 M / 3` from below.
   (Relating emission proper time `τ` to past-null-infinity advanced time `v` requires tracing the
   null ray across the collapsing interior, which is outside this scalar model.)
2. **Fock-space Bogoliubov particle creation.** On the single-mode bosonic Fock domain `ℕ →₀ ℂ`
   with canonical operators `[a, a†] = id` and in-vacuum `a |0_in⟩ = 0`, a Bogoliubov
   transformation `b = α a + β a†` preserves `[b, b†] = id` if and only if `‖α‖² - ‖β‖² = 1`, and
   yields `⟨0_in | b† b | 0_in⟩ = ‖β‖²`. Assuming `[b, b†] = id` and the Boltzmann ratio
   `‖β‖² = exp(-2 π ω / κ) ‖α‖²`, `blackHole_radiates_fock` gives strictly positive outgoing
   particle expectation `⟨0_in | b† b | 0_in⟩ = (exp(2 π ω / κ) - 1)⁻¹ > 0` at every `ω > 0`.
3. **Two-mode squeezed vacuum and occupation marginal.** In the bipartite Fock Hilbert space
   `ℓ²(ℕ × ℕ, ℂ)`, the unit vector `Ψ_{ω,κ}(n, m) = δ_{n,m} √(1 - e^{-2πω/κ}) e^{-π n ω/κ}`
   is symmetric and satisfies both coefficientwise Kruskal/in-vacuum annihilation recurrences.
   Summing `‖Ψ_{ω,κ}(n, m)‖²` over the interior occupation number `m` gives the normalized
   geometric/Gibbs probability distribution `P(n) = (1 - e^{-2πω/κ}) e^{-2π n ω/κ}` on `ℕ`, with
   emission probability `P(N ≥ 1) = e^{-2πω/κ} > 0`, mean `(e^{2πω/κ} - 1)⁻¹`, and Bose–Einstein
   variance `μ (μ + 1)`.
4. **Hawking temperature uniqueness and thermodynamics.** Matching the emitted Planckian mean
   occupation (or full occupation distribution `hawkingThermalProb ω κ`) to a thermal
   Bose–Einstein law at temperature `T > 0` holds if and only if `T = κ / (2 π)`, hence
   `T_H(M) = 1 / (8 π M)` for Schwarzschild mass `M > 0` in geometric/natural units
   (`G = c = ħ = k_B = 1`), and `T_H = ħ c³ / (8 π G M k_B)` in SI units. Smaller holes are
   strictly hotter, `dT_H / dM = -1 / (8 π M²)`, and `d(4 π M²) / dM = 1 / T_H(M)`.

## ii. Key results

- `HawkingRadiation.oppenheimerSnyder_exponential_peeling`: late-time exponential peeling of
  `OppenheimerSnyder.retardedTime` in emission proper time `τ` with rate `κ = 1 / (4 M)`.
- `HawkingRadiation.blackHole_radiates_fock`: conditional strictly positive expected outgoing
  particle number `⟨0_in | b† b | 0_in⟩ = (exp(2 π ω / κ) - 1)⁻¹ > 0` in the in-vacuum.
- `HawkingRadiation.hawkingSqueezedVacuum_annihilated`,
  `HawkingRadiation.hawkingSqueezedVacuum_exterior_marginal`,
  `HawkingRadiation.hawkingThermalProb_mean_eq_planck`, and
  `HawkingRadiation.hawkingThermalProb_variance_eq_bose_einstein`: unit bipartite squeezed state,
  both annihilation recurrences, and thermal exterior occupation distribution.
- `HawkingRadiation.hawkingTemperature_iff_planck`,
  `HawkingRadiation.schwarzschild_hawkingTemperature_iff`, and
  `HawkingRadiation.schwarzschild_hawkingTemperature_SI_iff`: uniqueness of the Hawking
  temperature `κ / (2 π)`, `1 / (8 π M)`, and `ħ c³ / (8 π G M k_B)`.

## iii. Table of contents

- A. Schwarzschild surface gravity and dust-collapse exponential peeling
- B. Bosonic Fock-space Bogoliubov particle creation
- C. Two-mode Hawking–Unruh squeezed vacuum and exterior occupation distribution
- D. Hawking temperature theorems and black-hole thermodynamics

## iv. References

S. W. Hawking, "Black hole explosions?", *Nature* **248** (1974), 30–31.
https://doi.org/10.1038/248030a0

S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics*
**43** (1975), 199–220. https://doi.org/10.1007/BF02345020

R. M. Wald, "On particle creation by black holes", *Communications in Mathematical Physics*
**45** (1975), 9–34. https://doi.org/10.1007/BF01609863

J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review*
**56** (1939), 455–459. https://doi.org/10.1103/PhysRev.56.455

D. Harlow, "Jerusalem lectures on black holes and quantum information", *Reviews of Modern
Physics* **88** (2016), 015002; arXiv:1409.1231v5, Sections 4.1–4.3.
https://doi.org/10.1103/RevModPhys.88.015002
-/

open Filter Set Topology
open scoped ComplexConjugate lp

namespace HawkingRadiation

/-! ## A. Schwarzschild surface gravity and dust-collapse exponential peeling -/

/-- Surface gravity `κ = 1 / (4 M)` of a Schwarzschild black hole of mass `M > 0` in geometric
units `G = c = 1`. -/
@[expose] public noncomputable def schwarzschildSurfaceGravity (M : ℝ) : ℝ :=
  1 / (4 * M)

/-- Surface gravity `κ_SI = c⁴ / (4 G M)` of a Schwarzschild black hole in SI acceleration units
(m s⁻²), for `G, c, M > 0`. -/
@[expose] public noncomputable def schwarzschildSurfaceGravitySI (G c M : ℝ) : ℝ :=
  c ^ 4 / (4 * G * M)

/-- Angular-frequency surface gravity `κ_freq = c³ / (4 G M)` of a Schwarzschild black hole in SI
frequency units (s⁻¹), for `G, c, M > 0`. -/
@[expose] public noncomputable def schwarzschildFrequencyScaleSI (G c M : ℝ) : ℝ :=
  c ^ 3 / (4 * G * M)

/-- Relation between SI frequency surface gravity and SI acceleration surface gravity:
`κ_freq = κ_SI / c` for `c ≠ 0`. -/
public lemma schwarzschildFrequencyScaleSI_eq_div_c {G c M : ℝ} (hc : c ≠ 0) :
    schwarzschildFrequencyScaleSI G c M = schwarzschildSurfaceGravitySI G c M / c := by
  unfold schwarzschildFrequencyScaleSI schwarzschildSurfaceGravitySI
  field_simp [hc]

/-- For a Schwarzschild black hole of mass `M > 0`, the metric lapse `f(r) = 1 - 2 M / r`
vanishes at `r = 2 M` and satisfies `f'(2 M) / 2 = 1 / (4 M) = schwarzschildSurfaceGravity M`. -/
public lemma schwarzschild_surfaceGravity_from_lapse {M : ℝ} (hM : 0 < M) :
    (1 - 2 * M / (2 * M) = 0) ∧
      HasDerivAt (fun r : ℝ => 1 - 2 * M / r) (2 * schwarzschildSurfaceGravity M) (2 * M) := by
  have h2M : (2 * M : ℝ) ≠ 0 := by positivity
  refine ⟨by field_simp [h2M]; ring, ?_⟩
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-((2 * M) ^ 2)⁻¹) (2 * M) :=
    hasDerivAt_inv h2M
  have hdiv : HasDerivAt (fun r : ℝ => 1 - 2 * M * r⁻¹) (-(2 * M * (-((2 * M) ^ 2)⁻¹))) (2 * M) :=
    (hinv.const_mul (2 * M)).const_sub 1
  convert hdiv using 1
  · ext r; simp [div_eq_mul_inv]
  · unfold schwarzschildSurfaceGravity
    field_simp [h2M]
    ring

/-- **Exponential late-time peeling in Oppenheimer–Snyder dust collapse (in surface proper time).**

For a collapsing homogeneous dust ball of mass `M > 0` and collapse time `C`, let `τ_H = C - 4M/3`
be the horizon-crossing proper time of the surface and `κ = 1 / (4 M)` the Schwarzschild surface
gravity. As emission proper time `τ` of the surface approaches `τ_H` from below,
`exp(-κ · retardedTime M C τ) / (τ_H - τ)` converges to the strictly positive constant
`κ exp(3 / 2 - κ τ_H)`. This gives the late-time logarithmic peeling
`retardedTime M C τ = -κ⁻¹ log(τ_H - τ) + c_0 + o(1)` in surface proper time `τ`.

Source: J. R. Oppenheimer and H. Snyder (1939), §II. https://doi.org/10.1103/PhysRev.56.455 -/
public theorem oppenheimerSnyder_exponential_peeling {M : ℝ} (hM : 0 < M) (C : ℝ) :
    let τH := C - 4 * M / 3
    let κ := schwarzschildSurfaceGravity M
    Tendsto (fun τ : ℝ => Real.exp (-(κ * OppenheimerSnyder.retardedTime M C τ)) / (τH - τ))
      (𝓝[<] τH) (𝓝 (κ * Real.exp (3 / 2 - κ * τH))) ∧
      0 < κ * Real.exp (3 / 2 - κ * τH) := by
  dsimp only
  set τH : ℝ := C - 4 * M / 3
  set κ : ℝ := schwarzschildSurfaceGravity M
  have hκ_pos : 0 < κ := by unfold κ schwarzschildSurfaceGravity; positivity
  have hx_cont : Continuous (OppenheimerSnyder.surfaceParameter M C) := by
    unfold OppenheimerSnyder.surfaceParameter; fun_prop
  have hx_at : OppenheimerSnyder.surfaceParameter M C τH = 1 := by
    unfold OppenheimerSnyder.surfaceParameter
    rw [show 3 * (C - τH) / (4 * M) = 1 by simp only [τH]; field_simp [hM.ne']; ring,
      Real.one_rpow]
  have hx_lim : Tendsto (OppenheimerSnyder.surfaceParameter M C) (𝓝[<] τH) (𝓝 1) := by
    rw [← hx_at]
    exact hx_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hτ_lim : Tendsto (fun τ : ℝ => τ) (𝓝[<] τH) (𝓝 τH) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun τ : ℝ =>
      3 / (4 * M * (OppenheimerSnyder.surfaceParameter M C τ ^ 2 +
        OppenheimerSnyder.surfaceParameter M C τ + 1))) (𝓝[<] τH) (𝓝 κ) := by
    have hden : Tendsto (fun τ : ℝ =>
        4 * M * (OppenheimerSnyder.surfaceParameter M C τ ^ 2 +
          OppenheimerSnyder.surfaceParameter M C τ + 1)) (𝓝[<] τH) (𝓝 (4 * M * (1 ^ 2 + 1 + 1))) :=
      (((hx_lim.pow 2).add hx_lim).add tendsto_const_nhds).const_mul (4 * M)
    have hq := tendsto_const_nhds (x := (3 : ℝ)) |>.div hden (by positivity)
    have hval : (3 : ℝ) / (4 * M * (1 ^ 2 + 1 + 1)) = κ := by
      unfold κ schwarzschildSurfaceGravity
      field_simp [hM.ne']
      ring
    rwa [hval] at hq
  have hexp_lim : Tendsto (fun τ : ℝ =>
      Real.exp (OppenheimerSnyder.surfaceParameter M C τ +
        OppenheimerSnyder.surfaceParameter M C τ ^ 2 / 2 - κ * τ))
      (𝓝[<] τH) (𝓝 (Real.exp (3 / 2 - κ * τH))) := by
    have harg := (hx_lim.add ((hx_lim.pow 2).div_const 2)).sub (hτ_lim.const_mul κ)
    have h1 := (Real.continuous_exp.tendsto _).comp harg
    have hlim_arg : (1 : ℝ) + 1 ^ 2 / 2 - κ * τH = 3 / 2 - κ * τH := by ring
    simpa only [Function.comp_def, hlim_arg] using h1
  have hprod := hpoly.mul hexp_lim
  refine ⟨hprod.congr' ?_, mul_pos hκ_pos (Real.exp_pos _)⟩
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  change τ < τH at hτ
  have hτC : τ < C := by simp only [τH] at hτ; linarith
  set x : ℝ := OppenheimerSnyder.surfaceParameter M C τ
  have hq_pos : 0 < 3 * (C - τ) / (4 * M) := by positivity [sub_pos.mpr hτC]
  have hx_cube : x ^ 3 = 3 * (C - τ) / (4 * M) :=
    Real.rpow_inv_natCast_pow hq_pos.le (by decide : (3 : ℕ) ≠ 0)
  have hdiff_cube : x ^ 3 - 1 = 3 * (τH - τ) / (4 * M) := by
    rw [hx_cube]; simp only [τH]; field_simp [hM.ne']; ring
  have h1x : 1 < x := by
    have h3 : (1 : ℝ) < x ^ 3 := by
      have : 0 < 3 * (τH - τ) / (4 * M) := by positivity [sub_pos.mpr hτ]
      linarith
    by_contra hle
    push Not at hle
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hq_pos.le _
    have : x ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hx_nonneg hle 3
    linarith
  have hx_sub : 0 < x - 1 := sub_pos.mpr h1x
  have hquad_pos : 0 < x ^ 2 + x + 1 := by nlinarith
  have hratio : (x - 1) / (τH - τ) = 3 / (4 * M * (x ^ 2 + x + 1)) := by
    have hfac : (x - 1) * (x ^ 2 + x + 1) * (4 * M) = 3 * (τH - τ) := by
      have h1 : (x - 1) * (x ^ 2 + x + 1) = 3 * (τH - τ) / (4 * M) := by linarith [hdiff_cube]
      rw [h1]
      field_simp [hM.ne']
    have hne : τH - τ ≠ 0 := (sub_pos.mpr hτ).ne'
    rw [div_eq_div_iff hne (by positivity)]
    linarith [hfac]
  have hret : OppenheimerSnyder.retardedTime M C τ =
      τ - 4 * M * x - 2 * M * x ^ 2 - 4 * M * Real.log (x - 1) := by
    unfold OppenheimerSnyder.retardedTime OppenheimerSnyder.schwarzschildTime
      OppenheimerSnyder.surfaceRadius
    change τ - 4 * M * x + 2 * M * Real.log ((x + 1) / (x - 1)) -
      (2 * M * x ^ 2 + 2 * M * Real.log (2 * M * x ^ 2 / (2 * M) - 1)) = _
    have hp : x + 1 ≠ 0 := by linarith
    have hn : x - 1 ≠ 0 := hx_sub.ne'
    rw [show 2 * M * x ^ 2 / (2 * M) - 1 = (x + 1) * (x - 1) by field_simp [hM.ne']; ring,
      Real.log_mul hp hn, Real.log_div hp hn]
    ring
  have harg_eq : -(κ * OppenheimerSnyder.retardedTime M C τ) =
      Real.log (x - 1) + (x + x ^ 2 / 2 - κ * τ) := by
    rw [hret]
    unfold κ schwarzschildSurfaceGravity
    field_simp [hM.ne']
    ring
  rw [harg_eq, Real.exp_add, Real.exp_log hx_sub, mul_div_right_comm, hratio]

/-! ## B. Bosonic Fock-space Bogoliubov particle creation -/

/-- Finite-particle bosonic Fock domain for a single mode: finitely supported complex
superpositions over occupation numbers `n : ℕ`. -/
public abbrev FockDomain := ℕ →₀ ℂ

/-- Orthonormal occupation-number ket `|n⟩` in the single-mode Fock domain. -/
@[expose] public noncomputable def fockKet (n : ℕ) : FockDomain :=
  Finsupp.single n 1

/-- The in-vacuum state `|0_in⟩` with zero incoming quanta. -/
@[expose] public noncomputable def inVacuum : FockDomain :=
  fockKet 0

/-- Conjugate-first inner product `⟨v | w⟩ = ∑_n conj(v n) * w n` on the single-mode Fock
domain. -/
@[expose] public noncomputable def fockInner (v w : FockDomain) : ℂ :=
  v.sum fun n c => conj c * w n

/-- Single-mode bosonic annihilation operator `a`: `a |0⟩ = 0` and `a |n + 1⟩ = √(n + 1) |n⟩`. -/
@[expose] public noncomputable def annihilOp : Module.End ℂ FockDomain :=
  Finsupp.linearCombination ℂ fun n =>
    match n with
    | 0 => 0
    | k + 1 => ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) • fockKet k

/-- Single-mode bosonic creation operator `a†`: `a† |n⟩ = √(n + 1) |n + 1⟩`. -/
@[expose] public noncomputable def createOp : Module.End ℂ FockDomain :=
  Finsupp.linearCombination ℂ fun n =>
    ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet (n + 1)

/-- Out-mode Bogoliubov annihilation operator `b = α a + β a†`. -/
@[expose] public noncomputable def bogoliubovAnnihil (α β : ℂ) : Module.End ℂ FockDomain :=
  α • annihilOp + β • createOp

/-- Out-mode Bogoliubov creation operator `b† = conj α a† + conj β a`. -/
@[expose] public noncomputable def bogoliubovCreate (α β : ℂ) : Module.End ℂ FockDomain :=
  conj α • createOp + conj β • annihilOp

/-- Out-mode particle number operator `N_out = b† b`. -/
@[expose] public noncomputable def bogoliubovNumber (α β : ℂ) : Module.End ℂ FockDomain :=
  (bogoliubovCreate α β).comp (bogoliubovAnnihil α β)

private lemma annihilOp_ket_zero : annihilOp (fockKet 0) = 0 := by
  change (Finsupp.linearCombination ℂ _) (Finsupp.single 0 1) = 0
  rw [Finsupp.linearCombination_single, one_smul]

private lemma annihilOp_ket_succ (n : ℕ) :
    annihilOp (fockKet (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet n := by
  change (Finsupp.linearCombination ℂ _) (Finsupp.single (n + 1) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private lemma createOp_ket (n : ℕ) :
    createOp (fockKet n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet (n + 1) := by
  change (Finsupp.linearCombination ℂ _) (Finsupp.single n 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Canonical commutation relation `[a, a†] = id` on the finite-particle bosonic Fock domain. -/
public lemma annihilOp_createOp_commutator :
    annihilOp.comp createOp - createOp.comp annihilOp = LinearMap.id := by
  apply Finsupp.basisSingleOne.ext
  intro n
  change annihilOp (createOp (fockKet n)) - createOp (annihilOp (fockKet n)) = fockKet n
  cases n with
  | zero =>
    rw [createOp_ket 0, annihilOp_ket_zero, map_zero, map_smul, annihilOp_ket_succ 0,
      smul_smul, sub_zero]
    norm_num
  | succ k =>
    rw [createOp_ket (k + 1), annihilOp_ket_succ k, map_smul, map_smul,
      annihilOp_ket_succ (k + 1), createOp_ket k, smul_smul, smul_smul, ← sub_smul]
    have h1 : ((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) *
        ((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) = (((k : ℝ) + 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    have h2 : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) *
        ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [h1, h2]
    have hsub : (((k : ℝ) + 2 : ℝ) : ℂ) - (((k : ℝ) + 1 : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [hsub, one_smul]

/-- **Bogoliubov commutator identity.**

For `b = α a + β a†` and `b† = conj α a† + conj β a`,
`[b, b†] = (‖α‖² - ‖β‖²) · id`. -/
public lemma bogoliubov_commutator (α β : ℂ) :
    (bogoliubovAnnihil α β).comp (bogoliubovCreate α β) -
      (bogoliubovCreate α β).comp (bogoliubovAnnihil α β) =
      (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)) • LinearMap.id := by
  apply Finsupp.basisSingleOne.ext
  intro n
  have hccr : annihilOp (createOp (fockKet n)) - createOp (annihilOp (fockKet n)) = fockKet n := by
    have := LinearMap.congr_fun annihilOp_createOp_commutator (fockKet n)
    simpa [LinearMap.sub_apply, LinearMap.comp_apply] using this
  have hα : α * conj α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hβ : β * conj β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change (bogoliubovAnnihil α β) ((bogoliubovCreate α β) (fockKet n)) -
    (bogoliubovCreate α β) ((bogoliubovAnnihil α β) (fockKet n)) =
    (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)) • fockKet n
  simp only [bogoliubovAnnihil, bogoliubovCreate, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, smul_add, smul_smul]
  have h1 : α * conj β = conj β * α := mul_comm _ _
  have h2 : β * conj α = conj α * β := mul_comm _ _
  have h3 : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hα]
  have h4 : conj β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hβ]
  rw [hα, hβ, h3, h4, h1, h2]
  conv_rhs => rw [← hccr]
  ext k
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- A single-mode bosonic Bogoliubov transformation preserves the canonical commutation relation
`[b, b†] = id` if and only if `‖α‖² - ‖β‖² = 1`. -/
public lemma bogoliubov_preserves_ccr_iff (α β : ℂ) :
    (bogoliubovAnnihil α β).comp (bogoliubovCreate α β) -
      (bogoliubovCreate α β).comp (bogoliubovAnnihil α β) = LinearMap.id ↔
      ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
  rw [bogoliubov_commutator]
  constructor
  · intro h
    have h0 := congrArg (fun f : Module.End ℂ FockDomain => f (fockKet 0) 0) h
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, fockKet, Finsupp.single_eq_same, mul_one] at h0
    exact Complex.ofReal_injective (by simpa using h0)
  · intro h
    rw [h, Complex.ofReal_one, one_smul]

/-- **Bogoliubov particle creation in the in-vacuum.**

Although the in-vacuum `|0_in⟩` has zero incoming quanta (`a |0_in⟩ = 0`), the expected number of
outgoing Bogoliubov quanta in `|0_in⟩` is `⟨0_in | b† b | 0_in⟩ = ‖β‖²`. -/
public lemma bogoliubov_inVacuum_number_expectation (α β : ℂ) :
    fockInner inVacuum (bogoliubovNumber α β inVacuum) = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
  have hb0 : bogoliubovAnnihil α β inVacuum = β • fockKet 1 := by
    simp only [bogoliubovAnnihil, inVacuum, LinearMap.add_apply, LinearMap.smul_apply,
      annihilOp_ket_zero, smul_zero, zero_add, createOp_ket 0]
    norm_num
  have hbb0 : bogoliubovNumber α β inVacuum =
      (β * conj α * ((Real.sqrt 2 : ℝ) : ℂ)) • fockKet 2 +
        (β * conj β) • fockKet 0 := by
    change bogoliubovCreate α β (bogoliubovAnnihil α β inVacuum) = _
    rw [hb0, map_smul]
    simp only [bogoliubovCreate, LinearMap.add_apply, LinearMap.smul_apply,
      createOp_ket 1, annihilOp_ket_succ 0, smul_add, smul_smul]
    norm_num
    ext k
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hbb0]
  unfold fockInner inVacuum fockKet
  rw [Finsupp.sum_single_index (by simp)]
  simp only [map_one, one_mul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    mul_zero, zero_add, mul_one]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Conditional single-mode Fock-space particle creation.**

For `ω > 0` and `κ > 0`, suppose a single-mode bosonic Bogoliubov transformation
`b = α a + β a†` preserves the canonical commutation relation `[b, b†] = id` and satisfies the
Boltzmann ratio `‖β‖² = exp(-2 π ω / κ) ‖α‖²`. Then in the in-vacuum `|0_in⟩`, the expected
outgoing particle number is `⟨0_in | b† b | 0_in⟩ = (exp(2 π ω / κ) - 1)⁻¹ > 0`.

Source: S. W. Hawking, "Particle creation by black holes", *Commun. Math. Phys.* 43 (1975),
§2. https://doi.org/10.1007/BF02345020 -/
public theorem blackHole_radiates_fock {ω κ : ℝ} {α β : ℂ}
    (hω : 0 < ω) (hκ : 0 < κ)
    (hccr : (bogoliubovAnnihil α β).comp (bogoliubovCreate α β) -
      (bogoliubovCreate α β).comp (bogoliubovAnnihil α β) = LinearMap.id)
    (hratio : ‖β‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) * ‖α‖ ^ 2) :
    fockInner inVacuum (bogoliubovNumber α β inVacuum) =
        (((Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹ : ℝ) : ℂ) ∧
      0 < (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹ := by
  have hunit : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := (bogoliubov_preserves_ccr_iff α β).mp hccr
  have ⟨hspec, hpos⟩ := bogoliubov_planck_spectrum hω hκ zero_lt_one hunit hratio
  rw [one_div] at hspec
  rw [bogoliubov_inVacuum_number_expectation, hspec]
  exact ⟨rfl, hspec ▸ hpos⟩

/-! ## C. Two-mode Hawking–Unruh squeezed vacuum and exterior occupation distribution -/

/-- Geometric / Bose–Einstein occupation probability
`P(n) = (1 - exp(-2 π ω / κ)) exp(-2 π ω / κ)^n` of detecting `n` outgoing Hawking quanta in an
idealized unattenuated bosonic mode of frequency `ω` for surface gravity `κ`.
This defines a probability distribution on `ℕ` for `ω > 0` and `κ > 0`; at `ω = 0` or `κ = 0` the
totalized formula vanishes identically and is not a probability distribution. -/
@[expose] public noncomputable def hawkingThermalProb (ω κ : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-(2 * Real.pi * ω / κ))) * Real.exp (-(2 * Real.pi * ω / κ)) ^ n

/-- Coefficient function of the bipartite exterior–interior Hawking–Unruh squeezed vacuum
`Ψ_{ω,κ}(n, m) = δ_{n,m} √(1 - exp(-2 π ω / κ)) exp(-π ω / κ)^n`, physically meaningful for
`ω > 0` and `κ > 0`. -/
@[expose] public noncomputable def hawkingVacuumCoeff (ω κ : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then
    ((Real.sqrt (1 - Real.exp (-(2 * Real.pi * ω / κ))) *
      Real.exp (-(Real.pi * ω / κ)) ^ p.1 : ℝ) : ℂ)
  else 0

private lemma norm_sq_hawkingVacuumCoeff {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) (n m : ℕ) :
    ‖hawkingVacuumCoeff ω κ (n, m)‖ ^ 2 = if n = m then hawkingThermalProb ω κ n else 0 := by
  have hlt : Real.exp (-(2 * Real.pi * ω / κ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hnonneg : 0 ≤ 1 - Real.exp (-(2 * Real.pi * ω / κ)) := by linarith
  by_cases hnm : n = m
  · subst hnm
    simp only [hawkingVacuumCoeff, ↓reduceIte, hawkingThermalProb, Complex.norm_real]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.exp_pos _).le _)),
      mul_pow, Real.sq_sqrt hnonneg, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; congr 1
    rw [show (n * 2 : ℕ) = 2 * n by ring, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp [hawkingVacuumCoeff, hnm]

/-- Membership of the Hawking–Unruh squeezed vacuum coefficient function in the bipartite Fock
Hilbert space `ℓ²(ℕ × ℕ, ℂ)` for `ω > 0` and `κ > 0`. -/
public lemma memℓp_hawkingVacuumCoeff {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    Memℓp (hawkingVacuumCoeff ω κ) 2 := by
  apply memℓp_gen
  have hr_nonneg : 0 ≤ Real.exp (-(2 * Real.pi * ω / κ)) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-(2 * Real.pi * ω / κ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hdiag : Summable (fun n : ℕ => hawkingThermalProb ω κ n) :=
    (hasSum_geometric_of_lt_one hr_nonneg hr_lt).summable.mul_left _
  have hsum : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then hawkingThermalProb ω κ p.1 else 0) := by
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    exact (hinj.summable_iff (f := fun p : ℕ × ℕ =>
      if p.1 = p.2 then hawkingThermalProb ω κ p.1 else 0) (fun p hp => by
        rcases p with ⟨a, b⟩
        have hne : a ≠ b := fun h => hp ⟨a, by simp [h]⟩
        simp [hne])).mp (by simpa [Function.comp_def] using hdiag)
  refine hsum.congr fun p => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (norm_sq_hawkingVacuumCoeff hω hκ p.1 p.2).symm

/-- The bipartite exterior–interior Hawking–Unruh squeezed vacuum state in `ℓ²(ℕ × ℕ, ℂ)`. -/
@[expose] public noncomputable def hawkingSqueezedVacuum {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    ℓ²(ℕ × ℕ, ℂ) :=
  ⟨hawkingVacuumCoeff ω κ, memℓp_hawkingVacuumCoeff hω hκ⟩

/-- **Normalization and positivity of the Hawking thermal occupation distribution.**

For every `ω > 0` and `κ > 0`, `hawkingThermalProb ω κ` is a strictly positive probability
distribution on `ℕ` with strictly positive emission probability
`1 - P(0) = exp(-2 π ω / κ) > 0`. -/
public lemma hawkingThermalProb_is_prob {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    (∀ n : ℕ, 0 < hawkingThermalProb ω κ n) ∧
      HasSum (hawkingThermalProb ω κ) 1 ∧
      1 - hawkingThermalProb ω κ 0 = Real.exp (-(2 * Real.pi * ω / κ)) ∧
      0 < 1 - hawkingThermalProb ω κ 0 := by
  set q : ℝ := Real.exp (-(2 * Real.pi * ω / κ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  refine ⟨fun n => mul_pos h1q (pow_pos hq_pos n), ?_, ?_, ?_⟩
  · have h : HasSum (fun n : ℕ => (1 - q) * q ^ n) ((1 - q) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left (1 - q)
    rw [mul_inv_cancel₀ h1q.ne'] at h
    exact h
  · simp [hawkingThermalProb, q]
  · simp [hawkingThermalProb, q, hq_pos]

/-- **Unit norm of the Hawking–Unruh squeezed vacuum in `ℓ²(ℕ × ℕ, ℂ)`.** -/
public lemma norm_hawkingSqueezedVacuum {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    ‖hawkingSqueezedVacuum hω hκ‖ = 1 := by
  have hsq : ‖hawkingSqueezedVacuum hω hκ‖ ^ 2 = 1 := by
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
      (hawkingSqueezedVacuum hω hκ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [h2]
    have hcongr : (fun p : ℕ × ℕ => ‖hawkingSqueezedVacuum hω hκ p‖ ^ 2) =
        fun p : ℕ × ℕ => if p.1 = p.2 then hawkingThermalProb ω κ p.1 else 0 := by
      ext ⟨n, m⟩
      exact norm_sq_hawkingVacuumCoeff hω hκ n m
    rw [hcongr]
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    have hhas : HasSum (fun p : ℕ × ℕ =>
        if p.1 = p.2 then hawkingThermalProb ω κ p.1 else 0) 1 :=
      (hinj.hasSum_iff (f := fun p : ℕ × ℕ =>
        if p.1 = p.2 then hawkingThermalProb ω κ p.1 else 0) (fun p hp => by
          rcases p with ⟨a, b⟩
          have hne : a ≠ b := fun h => hp ⟨a, by simp [h]⟩
          simp [hne])).mp
        (by simpa [Function.comp_def] using (hawkingThermalProb_is_prob hω hκ).2.1)
    exact hhas.tsum_eq
  nlinarith [norm_nonneg (hawkingSqueezedVacuum hω hκ)]

/-- **Coefficientwise Kruskal annihilation recurrences for the Hawking–Unruh squeezed vacuum.**

With squeezing coefficients `c = (1 - exp(-2 π ω / κ))⁻¹/²` and `s = exp(-π ω / κ) · c`,
satisfying `c² - s² = 1` and `s² / c² = exp(-2 π ω / κ)`, the bipartite coefficient function
`Ψ = hawkingVacuumCoeff ω κ` is symmetric (`Ψ(n, m) = Ψ(m, n)`) and satisfies both
coefficientwise annihilation recurrences corresponding to `c b_ext - s b_int†` and
`c b_int - s b_ext†` on the occupation basis `|n, m⟩`.

Source: R. M. Wald, "On particle creation by black holes", *Commun. Math. Phys.* 45 (1975);
D. Harlow, *Rev. Mod. Phys.* 88 (2016), §4.2. -/
public theorem hawkingSqueezedVacuum_annihilated {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    let c : ℝ := (Real.sqrt (1 - Real.exp (-(2 * Real.pi * ω / κ))))⁻¹
    let s : ℝ := Real.exp (-(Real.pi * ω / κ)) * c
    c ^ 2 - s ^ 2 = 1 ∧
      s ^ 2 / c ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) ∧
      (∀ n m : ℕ, hawkingVacuumCoeff ω κ (n, m) = hawkingVacuumCoeff ω κ (m, n)) ∧
      (∀ n : ℕ, hawkingVacuumCoeff ω κ (n + 1, 0) = 0 ∧ hawkingVacuumCoeff ω κ (0, n + 1) = 0) ∧
      (∀ n m : ℕ,
        (c : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n + 1, m + 1) =
          (s : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n, m)) ∧
      (∀ n m : ℕ,
        (c : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n + 1, m + 1) =
          (s : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n, m)) := by
  dsimp only
  set q : ℝ := Real.exp (-(2 * Real.pi * ω / κ))
  set r : ℝ := Real.exp (-(Real.pi * ω / κ))
  have hr2 : r ^ 2 = q := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  have hsqrt_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  set c : ℝ := (Real.sqrt (1 - q))⁻¹
  set s : ℝ := r * c
  have hc_pos : 0 < c := inv_pos.mpr hsqrt_pos
  have hc2 : c ^ 2 = (1 - q)⁻¹ := by rw [inv_pow, hsq]
  have hsymm : ∀ n m : ℕ, hawkingVacuumCoeff ω κ (n, m) = hawkingVacuumCoeff ω κ (m, n) := by
    intro n m
    by_cases hnm : n = m
    · subst hnm; rfl
    · have hmn : m ≠ n := Ne.symm hnm
      simp [hawkingVacuumCoeff, hnm, hmn]
  have hrec : ∀ n m : ℕ,
      (c : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n + 1, m + 1) =
        (s : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * hawkingVacuumCoeff ω κ (n, m) := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      simp only [hawkingVacuumCoeff, ↓reduceIte, pow_succ, s, r]
      push_cast
      ring
    · simp [hawkingVacuumCoeff, hnm]
  refine ⟨?_, ?_, hsymm, fun n => ⟨by simp [hawkingVacuumCoeff], by simp [hawkingVacuumCoeff]⟩,
    hrec, fun n m => ?_⟩
  · have hs2 : s ^ 2 = q * (1 - q)⁻¹ := by rw [mul_pow, hr2, hc2]
    rw [hc2, hs2]
    field_simp [h1q.ne']
  · rw [mul_pow, mul_div_cancel_right₀ _ (pow_pos hc_pos 2).ne', hr2]
  · rw [hsymm (n + 1) (m + 1), hsymm n m]
    exact hrec m n

/-- **Exterior occupation-number marginal of the Hawking–Unruh squeezed vacuum.**

Summing `‖Ψ_{ω,κ}(n, m)‖²` over the interior occupation number `m : ℕ` yields the geometric/Gibbs
occupation probability `hawkingThermalProb ω κ n` for every exterior occupation number `n : ℕ`. -/
public theorem hawkingSqueezedVacuum_exterior_marginal {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ)
    (n : ℕ) :
    ∑' m : ℕ, ‖hawkingSqueezedVacuum hω hκ (n, m)‖ ^ 2 = hawkingThermalProb ω κ n := by
  have hcongr : (fun m : ℕ => ‖hawkingSqueezedVacuum hω hκ (n, m)‖ ^ 2) =
      fun m : ℕ => if m = n then hawkingThermalProb ω κ n else 0 := by
    ext m
    rw [show hawkingSqueezedVacuum hω hκ (n, m) = hawkingVacuumCoeff ω κ (n, m) from rfl,
      norm_sq_hawkingVacuumCoeff hω hκ n m]
    simp only [eq_comm]
  rw [hcongr, tsum_ite_eq]

/-- **Mean Hawking occupation equals the Planck / Bose–Einstein spectrum.**

For every `ω > 0` and `κ > 0`, the expected exterior particle number under `hawkingThermalProb ω κ`
is strictly positive and equals `(exp(2 π ω / κ) - 1)⁻¹`. -/
public theorem hawkingThermalProb_mean_eq_planck {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    HasSum (fun n : ℕ => (n : ℝ) * hawkingThermalProb ω κ n)
      (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹ ∧
      0 < (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹ := by
  set x : ℝ := 2 * Real.pi * ω / κ
  set q : ℝ := Real.exp (-x)
  have hx : 0 < x := by positivity
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_pos.le]
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hden : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hmul : Real.exp x * q = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbase := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).mul_left (1 - q)
  have hval : (1 - q) * (q / (1 - q) ^ 2) = (Real.exp x - 1)⁻¹ := by
    field_simp [h1q.ne', hden.ne']
    nlinarith [hmul]
  rw [hval] at hbase
  refine ⟨hbase.congr_fun fun n => ?_, inv_pos.mpr hden⟩
  unfold hawkingThermalProb
  change (n : ℝ) * ((1 - q) * q ^ n) = (1 - q) * ((n : ℝ) * q ^ n)
  ring

/-- **Thermal Bose–Einstein variance (super-Poissonian bunching).**

For every `ω > 0` and `κ > 0`, with mean occupation `μ = (exp(2 π ω / κ) - 1)⁻¹`, the variance of
the emitted Hawking particle number is `∑_n (n - μ)² P(n) = μ (μ + 1)`. -/
public theorem hawkingThermalProb_variance_eq_bose_einstein {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    let μ := (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹
    HasSum (fun n : ℕ => ((n : ℝ) - μ) ^ 2 * hawkingThermalProb ω κ n) (μ * (μ + 1)) := by
  dsimp only
  set x : ℝ := 2 * Real.pi * ω / κ
  set q : ℝ := Real.exp (-x)
  set μ : ℝ := (Real.exp x - 1)⁻¹
  have hx : 0 < x := by positivity
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_pos.le]
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hden : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hmul : Real.exp x * q = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hμq : μ = q / (1 - q) := by
    unfold μ
    field_simp [h1q.ne', hden.ne']
    nlinarith [hmul]
  have h0 : HasSum (fun n : ℕ => μ ^ 2 * hawkingThermalProb ω κ n) (μ ^ 2 * 1) :=
    (hawkingThermalProb_is_prob hω hκ).2.1.mul_left (μ ^ 2)
  have h1 : HasSum (fun n : ℕ => (2 * μ) * ((n : ℝ) * hawkingThermalProb ω κ n))
      ((2 * μ) * μ) :=
    (hawkingThermalProb_mean_eq_planck hω hκ).1.mul_left (2 * μ)
  have h2_raw := (hasSum_sq_mul_geometric_of_norm_lt_one hq_norm).mul_left (1 - q)
  have h2_val : (1 - q) * (q * (1 + q) / (1 - q) ^ 3) = 2 * μ ^ 2 + μ := by
    rw [hμq]
    field_simp [h1q.ne']
    ring
  rw [h2_val] at h2_raw
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * hawkingThermalProb ω κ n) (2 * μ ^ 2 + μ) :=
    h2_raw.congr_fun fun n => by
      unfold hawkingThermalProb
      change (n : ℝ) ^ 2 * ((1 - q) * q ^ n) = (1 - q) * ((n : ℝ) ^ 2 * q ^ n)
      ring
  have hcomb := (h2.sub h1).add h0
  convert hcomb using 1
  · ext n; ring
  · ring

/-! ## D. Hawking temperature theorems and black-hole thermodynamics -/

/-- Thermal Bose–Einstein / Planck mean occupation number `(exp(E / kT) - 1)⁻¹` for a bosonic
mode of quantum energy `E > 0` at thermal energy `kT > 0`. -/
@[expose] public noncomputable def planckOccupation (E kT : ℝ) : ℝ :=
  (Real.exp (E / kT) - 1)⁻¹

/-- Thermal Gibbs occupation probability `(1 - exp(-E / kT)) exp(-E / kT)^n` for a bosonic mode
of quantum energy `E > 0` at thermal energy `kT > 0`. At `E = 0` or `kT = 0`, the totalized
formula vanishes identically and does not define a probability distribution. -/
@[expose] public noncomputable def gibbsBosonProb (E kT : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-(E / kT))) * Real.exp (-(E / kT)) ^ n

/-- Hawking temperature `T_H = κ / (2 π)` associated with a horizon of surface gravity `κ > 0` in
natural units `ħ = c = k_B = 1`. -/
@[expose] public noncomputable def hawkingTemperatureOfSurfaceGravity (κ : ℝ) : ℝ :=
  κ / (2 * Real.pi)

/-- Hawking temperature `T_H(M) = 1 / (8 π M)` of a Schwarzschild black hole of mass `M > 0` in
geometric/natural units `G = c = ħ = k_B = 1`. -/
@[expose] public noncomputable def schwarzschildHawkingTemperature (M : ℝ) : ℝ :=
  1 / (8 * Real.pi * M)

/-- Hawking temperature `T_H(M) = ħ c³ / (8 π G M k_B)` of a Schwarzschild black hole of mass
`M > 0` in SI units (`G, c, ħ, k_B > 0`). -/
@[expose] public noncomputable def schwarzschildHawkingTemperatureSI (G c hbar kB M : ℝ) : ℝ :=
  hbar * c ^ 3 / (8 * Real.pi * G * M * kB)

/-- **Uniqueness of the Hawking temperature from the Planck occupation spectrum.**

For `κ > 0`, `ω > 0`, and `T > 0`:
1. `(exp(2 π ω / κ) - 1)⁻¹ = planckOccupation ω T` if and only if `T = κ / (2 π)`;
2. `hawkingThermalProb ω κ n = gibbsBosonProb ω T n` for all `n : ℕ` if and only if
   `T = κ / (2 π)`.

Source: S. W. Hawking, "Particle creation by black holes", *Commun. Math. Phys.* 43 (1975),
§2. https://doi.org/10.1007/BF02345020 -/
public theorem hawkingTemperature_iff_planck {ω κ T : ℝ} (hω : 0 < ω) (hκ : 0 < κ) (hT : 0 < T) :
    ((Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹ = planckOccupation ω T ↔
      T = hawkingTemperatureOfSurfaceGravity κ) ∧
    ((∀ n : ℕ, hawkingThermalProb ω κ n = gibbsBosonProb ω T n) ↔
      T = hawkingTemperatureOfSurfaceGravity κ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_iff : 2 * Real.pi * ω / κ = ω / T ↔ T = κ / (2 * Real.pi) := by
    constructor
    · intro h
      have h1 : (2 * Real.pi * ω / κ) * (κ * T) = (ω / T) * (κ * T) := congrArg (· * (κ * T)) h
      field_simp [hκ.ne', hT.ne'] at h1
      rw [eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      nlinarith
    · intro h
      rw [h]
      field_simp [hκ.ne', hpi.ne']
  constructor
  · unfold planckOccupation hawkingTemperatureOfSurfaceGravity
    rw [inv_inj, sub_left_inj, Real.exp_eq_exp]
    exact hexp_iff
  · unfold hawkingThermalProb gibbsBosonProb hawkingTemperatureOfSurfaceGravity
    constructor
    · intro hall
      have h0 := hall 0
      simp only [pow_zero, mul_one, sub_right_inj, Real.exp_eq_exp, neg_inj] at h0
      exact hexp_iff.mp h0
    · intro h n
      rw [hexp_iff.mpr h]

/-- **Hawking temperature of a Schwarzschild black hole (natural units).**

In geometric/natural units `G = c = ħ = k_B = 1`, for mass `M > 0`, frequency `ω > 0`, and
temperature `T > 0`:
1. `(exp(2 π ω / schwarzschildSurfaceGravity M) - 1)⁻¹ = planckOccupation ω T` holds if and only
   if `T = schwarzschildHawkingTemperature M`;
2. `hawkingTemperatureOfSurfaceGravity (schwarzschildSurfaceGravity M) = 1 / (8 π M) > 0`.

Source: S. W. Hawking, "Black hole explosions?", *Nature* 248 (1974), 30–31;
"Particle creation by black holes", *Commun. Math. Phys.* 43 (1975), 199–220. -/
public theorem schwarzschild_hawkingTemperature_iff {M ω T : ℝ}
    (hM : 0 < M) (hω : 0 < ω) (hT : 0 < T) :
    ((Real.exp (2 * Real.pi * ω / schwarzschildSurfaceGravity M) - 1)⁻¹ = planckOccupation ω T ↔
      T = schwarzschildHawkingTemperature M) ∧
    hawkingTemperatureOfSurfaceGravity (schwarzschildSurfaceGravity M) =
      schwarzschildHawkingTemperature M ∧
    schwarzschildHawkingTemperature M = (8 * Real.pi * M)⁻¹ ∧
    0 < schwarzschildHawkingTemperature M := by
  have hκ : 0 < schwarzschildSurfaceGravity M := by
    unfold schwarzschildSurfaceGravity; positivity
  have heq : hawkingTemperatureOfSurfaceGravity (schwarzschildSurfaceGravity M) =
      schwarzschildHawkingTemperature M := by
    unfold hawkingTemperatureOfSurfaceGravity schwarzschildSurfaceGravity
      schwarzschildHawkingTemperature
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hM.ne', hpi]
    ring
  refine ⟨?_, heq, ?_, ?_⟩
  · rw [← heq]
    exact (hawkingTemperature_iff_planck hω hκ hT).1
  · unfold schwarzschildHawkingTemperature; rw [one_div]
  · unfold schwarzschildHawkingTemperature; positivity

/-- **Hawking temperature of a Schwarzschild black hole (SI units).**

For positive physical constants `G, c, ħ, k_B > 0`, mass `M > 0`, angular frequency `ω > 0`, and
temperature `T > 0`, the spectrum `(exp(2 π ω / schwarzschildFrequencyScaleSI G c M) - 1)⁻¹`
equals `planckOccupation (ħ * ω) (k_B * T)` if and only if
`T = ħ c³ / (8 π G M k_B) > 0`.

Source: S. W. Hawking, "Black hole explosions?", *Nature* 248 (1974), 30–31.
https://doi.org/10.1038/248030a0 -/
public theorem schwarzschild_hawkingTemperature_SI_iff {G c hbar kB M ω T : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hhbar : 0 < hbar) (hkB : 0 < kB)
    (hM : 0 < M) (hω : 0 < ω) (hT : 0 < T) :
    ((Real.exp (2 * Real.pi * ω / schwarzschildFrequencyScaleSI G c M) - 1)⁻¹ =
        planckOccupation (hbar * ω) (kB * T) ↔
      T = schwarzschildHawkingTemperatureSI G c hbar kB M) ∧
    0 < schwarzschildHawkingTemperatureSI G c hbar kB M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, by unfold schwarzschildHawkingTemperatureSI; positivity⟩
  unfold planckOccupation schwarzschildFrequencyScaleSI schwarzschildHawkingTemperatureSI
  rw [inv_inj, sub_left_inj, Real.exp_eq_exp]
  constructor
  · intro h
    have hc3 : c ^ 3 ≠ 0 := by positivity
    have hden : (8 * Real.pi * G * M * kB : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    have h1 : 2 * Real.pi * ω / (c ^ 3 / (4 * G * M)) = 8 * Real.pi * G * M * ω / c ^ 3 := by
      field_simp [hG.ne', hc3, hM.ne']
      ring
    rw [h1] at h
    have h2 : (8 * Real.pi * G * M * ω / c ^ 3) * (c ^ 3 * (kB * T)) =
        (hbar * ω / (kB * T)) * (c ^ 3 * (kB * T)) :=
      congrArg (· * (c ^ 3 * (kB * T))) h
    field_simp [hc3, hkB.ne', hT.ne'] at h2
    nlinarith
  · intro h
    rw [h]
    have hc3 : c ^ 3 ≠ 0 := by positivity
    field_simp [hG.ne', hc3, hhbar.ne', hkB.ne', hM.ne', hpi.ne']
    ring

/-- **Schwarzschild black-hole thermodynamic scaling laws.**

In geometric/natural units `G = c = ħ = k_B = 1`, for every mass `M > 0`:
1. `schwarzschildHawkingTemperature` is strictly decreasing on `(0, ∞)` (smaller holes are hotter),
2. its derivative is `dT_H / dM = -1 / (8 π M²) < 0` (negative heat capacity `-8 π M²`),
3. the Bekenstein–Hawking entropy `S_BH(M) = 4 π M²` satisfies `dS_BH / dM = 1 / T_H(M)`. -/
public theorem schwarzschild_hawking_thermodynamics {M : ℝ} (hM : 0 < M) :
    StrictAntiOn schwarzschildHawkingTemperature (Ioi 0) ∧
      HasDerivAt schwarzschildHawkingTemperature (-(1 / (8 * Real.pi * M ^ 2))) M ∧
      HasDerivAt (fun m : ℝ => 4 * Real.pi * m ^ 2) (1 / schwarzschildHawkingTemperature M) M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    unfold schwarzschildHawkingTemperature
    have ha' : 0 < 8 * Real.pi * a := by positivity [Set.mem_Ioi.mp ha]
    have hb' : 0 < 8 * Real.pi * b := by positivity [Set.mem_Ioi.mp hb]
    exact one_div_lt_one_div_of_lt ha' (by nlinarith)
  · have hinv : HasDerivAt (fun m : ℝ => m⁻¹) (-(M ^ 2)⁻¹) M := hasDerivAt_inv hM.ne'
    have hd := hinv.const_mul (1 / (8 * Real.pi))
    convert hd using 1
    · ext m; unfold schwarzschildHawkingTemperature; field_simp [hpi.ne']
    · field_simp [hM.ne', hpi.ne']
  · have hsq : HasDerivAt (fun m : ℝ => m ^ 2) (2 * M) M := by
      simpa using hasDerivAt_pow 2 M
    convert hsq.const_mul (4 * Real.pi) using 1
    unfold schwarzschildHawkingTemperature
    field_simp [hpi.ne', hM.ne']
    ring

end HawkingRadiation
