/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-similar heat profiles with two fixed endstates

A classical solution `u` of the heat equation `u_t = u_xx` on the whole line, for `t > 0`, that is
self-similar with amplitude exponent `β`, `u(x, t) = s^β u(sx, s²t)` for every `s > 0`, and has
finite, unequal limits at `x → ±∞` that do not depend on `t`, has `β = 0`, and its profile
`φ(ξ) = u(ξ, 1)` solves `φ'' = -ξφ'/2` and is an affine function of `erf(ξ/2)`, with nonzero slope.

## Main results

* `MathlibExt.Analysis.PDE.HeatSimilarityProfile.heat_similarity_profile`: the classification.

## Implementation notes

The field is `u : ℝ → ℝ → ℝ`, position first; its values for `t ≤ 0` play no role. Partial
derivatives are `deriv` of the one-variable slices. Letting `x → ±∞` in the scaling identity at
`s = 2` gives `L = 2^β L` for both limits `L`, one of which is nonzero, so `β = 0`; then
`u(x, t) = φ(x/√t)`, and the chain rule at `t = 1` turns the heat equation into the profile
equation. The product `φ'(ξ) e^{ξ²/4}` has zero derivative, so `φ'(ξ) = φ'(0) e^{-ξ²/4}`, and
integrating from `0` with the substitution `ξ = 2η` gives the error function
`ProbabilityTheory.erf`.

The parabolic rescaling and the similarity variable `x/√t` also appear on PhyslibExt's diffusion
pages (`CondensedMatter.Diffusion.scaledSol`, `CondensedMatter.Diffusion.simVar`); MathlibExt
cannot import PhyslibExt, so the statement writes them out.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.HeatSimilarityProfile

open Filter Topology Set ProbabilityTheory

/-- **Heat similarity profiles with two fixed endstates.** Let $u$ be a real classical solution of
$$u_t = u_{xx}$$
on the whole line for $t > 0$: for every $t > 0$ the function $x \mapsto u(x, t)$ is twice
continuously differentiable, for every $x$ the function $t \mapsto u(x, t)$ is differentiable at
every $t > 0$, and the equation holds at every point $(x, t)$ with $t > 0$. Suppose it is
self-similar with real amplitude exponent $\beta$: for every $s > 0$,
$$u(x, t) = s^\beta u(s x, s^2 t).$$
Suppose also that the limits of $u(x, t)$ at $x \to -\infty$ and $x \to +\infty$ are finite,
different from each other, and independent of $t$. Then $\beta = 0$. Writing $\xi = x / \sqrt t$
and $\varphi(\xi) = u(\xi, 1)$, the profile satisfies
$$\varphi''(\xi) = -\tfrac12 \xi \varphi'(\xi), \qquad
\varphi(\xi) = A \operatorname{erf}(\xi / 2) + B$$
for real constants $A \ne 0$ and $B$. The differentiability of $u$ in $t$ is part of the
statement; the proof does not use it, since self-similarity already gives it.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 3.B, Example 3.B.1, Condition 3.B.1
and (3.B.5), p. 116) (not read; unverified)][ivrii2021pde]. -/
theorem heat_similarity_profile {u : ℝ → ℝ → ℝ} {β : ℝ}
    (hux : ∀ t > 0, ContDiff ℝ 2 (fun x => u x t))
    (_hut : ∀ x, ∀ t > 0, DifferentiableAt ℝ (fun τ => u x τ) t)
    (heq : ∀ x, ∀ t > 0,
      deriv (fun τ => u x τ) t = deriv (fun y => deriv (fun y' => u y' t) y) x)
    (hself : ∀ s > 0, ∀ x, ∀ t > 0, u x t = s ^ β * u (s * x) (s ^ 2 * t))
    {L₁ L₂ : ℝ} (hL : L₁ ≠ L₂)
    (hbot : ∀ t > 0, Tendsto (fun x => u x t) atBot (𝓝 L₁))
    (htop : ∀ t > 0, Tendsto (fun x => u x t) atTop (𝓝 L₂)) :
    let φ : ℝ → ℝ := fun ξ => u ξ 1
    β = 0 ∧ (∀ ξ, deriv (deriv φ) ξ = -(1 / 2) * ξ * deriv φ ξ) ∧
      ∃ A B : ℝ, A ≠ 0 ∧ ∀ ξ, φ ξ = A * erf (ξ / 2) + B := by
  intro φ
  -- Step 1: each limit `L` satisfies `L = 2 ^ β * L`, so `2 ^ β = 1` and `β = 0`.
  have hscale2 : (fun x => u x 1) = fun x => (2 : ℝ) ^ β * u (2 * x) ((2 : ℝ) ^ 2 * 1) :=
    funext fun x => hself 2 two_pos x 1 one_pos
  have h4 : (0 : ℝ) < (2 : ℝ) ^ 2 * 1 := by norm_num
  have hrel_top : L₂ = (2 : ℝ) ^ β * L₂ := by
    have h1 := htop 1 one_pos
    rw [hscale2] at h1
    exact tendsto_nhds_unique h1
      (((htop _ h4).comp (Tendsto.const_mul_atTop two_pos tendsto_id)).const_mul _)
  have hrel_bot : L₁ = (2 : ℝ) ^ β * L₁ := by
    have h1 := hbot 1 one_pos
    rw [hscale2] at h1
    exact tendsto_nhds_unique h1
      (((hbot _ h4).comp (Tendsto.const_mul_atBot two_pos tendsto_id)).const_mul _)
  have hpow : (2 : ℝ) ^ β = 1 := by
    have key : ∀ L : ℝ, L = (2 : ℝ) ^ β * L → L ≠ 0 → (2 : ℝ) ^ β = 1 := fun L hL' h0 => by
      have h : ((2 : ℝ) ^ β - 1) * L = 0 := by linear_combination (-1 : ℝ) * hL'
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right h0)
    by_cases h0 : L₂ = 0
    · exact key L₁ hrel_bot (h0 ▸ hL)
    · exact key L₂ hrel_top h0
  have hβ : β = 0 := by
    have h := congrArg Real.log hpow
    rw [Real.log_rpow two_pos, Real.log_one] at h
    exact (mul_eq_zero.1 h).resolve_right (Real.log_pos one_lt_two).ne'
  -- Step 2: `u(x, t) = φ(x / √t)` for `t > 0`.
  have hsim : ∀ x, ∀ t > 0, u x t = u (x / Real.sqrt t) 1 := by
    intro x t ht
    have h := hself (1 / Real.sqrt t) (by positivity) x t ht
    rw [hβ, Real.rpow_zero, one_mul] at h
    have e1 : 1 / Real.sqrt t * x = x / Real.sqrt t := by ring
    have e2 : (1 / Real.sqrt t) ^ 2 * t = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt ht.le, one_div_mul_cancel ht.ne']
    rwa [e1, e2] at h
  -- Step 3: regularity of the profile.
  have hφ : ContDiff ℝ 2 φ := hux 1 one_pos
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (by rw [one_add_one_eq_two]; exact hφ)).2.2
  have hφ'd : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
  have hφ'c : Continuous (deriv φ) := hφ1.continuous
  -- Step 4: the profile equation, from the heat equation at time `1`.
  have hode : ∀ ξ, deriv (deriv φ) ξ = -(1 / 2) * ξ * deriv φ ξ := by
    intro ξ
    have hin : HasDerivAt (fun τ => ξ / Real.sqrt τ) (-(ξ / 2)) 1 := by
      have h := (hasDerivAt_const (1 : ℝ) ξ).div (Real.hasDerivAt_sqrt one_ne_zero)
        (by simp)
      convert h using 1
      simp
      ring
    have hout : HasDerivAt φ (deriv φ ξ) (ξ / Real.sqrt 1) := by
      rw [Real.sqrt_one, div_one]
      exact (hφd ξ).hasDerivAt
    have hτ : HasDerivAt (fun τ => u ξ τ) (deriv φ ξ * -(ξ / 2)) 1 := by
      refine (hout.comp 1 hin).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds one_pos] with τ hτ
      exact hsim ξ τ hτ
    have h := heq ξ 1 one_pos
    rw [hτ.deriv] at h
    change deriv φ ξ * -(ξ / 2) = deriv (deriv φ) ξ at h
    rw [← h]
    ring
  -- Step 5: `φ'(ξ) = φ'(0) e^{-ξ²/4}`.
  have hgd : ∀ ξ, HasDerivAt (fun ξ => deriv φ ξ * Real.exp (ξ ^ 2 / 4)) 0 ξ := by
    intro ξ
    have h2 : HasDerivAt (fun ξ : ℝ => Real.exp (ξ ^ 2 / 4))
        (Real.exp (ξ ^ 2 / 4) * (2 * ξ / 4)) ξ := by
      convert ((hasDerivAt_pow 2 ξ).div_const 4).exp using 1
      simp
    convert (hφ'd ξ).hasDerivAt.mul h2 using 1
    rw [hode ξ]
    ring
  have hφ' : ∀ ξ, deriv φ ξ = deriv φ 0 * Real.exp (-(ξ ^ 2 / 4)) := by
    intro ξ
    have h := is_const_of_deriv_eq_zero (fun ξ => (hgd ξ).differentiableAt)
      (fun ξ => (hgd ξ).deriv) ξ 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, mul_one] at h
    rw [Real.exp_neg, ← h, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  -- Step 6: integrate from `0`; the substitution `s = 2η` gives the error function.
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hform : ∀ ξ, φ ξ = deriv φ 0 * Real.sqrt Real.pi * erf (ξ / 2) + φ 0 := by
    intro ξ
    have hftc : ∫ s in (0 : ℝ)..ξ, deriv φ s = φ ξ - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hφd x).hasDerivAt)
        (hφ'c.intervalIntegrable _ _)
    have hcongr : ∫ s in (0 : ℝ)..ξ, deriv φ s =
        deriv φ 0 * ∫ s in (0 : ℝ)..ξ, Real.exp (-((1 / 2) * s) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [hφ' s]
      congr 2
      ring
    have hsub : (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..ξ, Real.exp (-((1 / 2) * s) ^ 2) =
        ∫ η in (0 : ℝ)..ξ / 2, Real.exp (-η ^ 2) := by
      rw [intervalIntegral.smul_integral_comp_mul_left (fun η => Real.exp (-η ^ 2)), mul_zero]
      congr 1
      ring
    have herf : erf (ξ / 2) =
        2 / Real.sqrt Real.pi * ∫ η in (0 : ℝ)..ξ / 2, Real.exp (-η ^ 2) := rfl
    rw [smul_eq_mul] at hsub
    rw [herf, ← hsub]
    generalize ∫ s in (0 : ℝ)..ξ, Real.exp (-((1 / 2) * s) ^ 2) = I at hcongr ⊢
    have hk : Real.sqrt Real.pi * (2 / Real.sqrt Real.pi * (1 / 2 * I)) = I := by
      field_simp
    linear_combination hftc.symm.trans hcongr - deriv φ 0 * hk
  refine ⟨hβ, hode, deriv φ 0 * Real.sqrt Real.pi, φ 0, fun hA => ?_, hform⟩
  -- Step 7: a zero slope would make the profile constant and the two limits equal.
  have hconst : (fun x => u x 1) = fun _ => φ 0 := by
    funext x
    change φ x = φ 0
    rw [hform x, hA, zero_mul, zero_add]
  have e₂ : L₂ = φ 0 := tendsto_nhds_unique (htop 1 one_pos) (hconst ▸ tendsto_const_nhds)
  have e₁ : L₁ = φ 0 := tendsto_nhds_unique (hbot 1 one_pos) (hconst ▸ tendsto_const_nhds)
  exact hL (e₁.trans e₂.symm)

end MathlibExt.Analysis.PDE.HeatSimilarityProfile
