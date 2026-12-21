/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.RecursiveLeastSquares
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Control.RecursiveLeastSquaresEnergy

/-!
# Convergence rate of recursive least squares

`rls_error_sq_le_log_div_lambdaMin` bounds the squared estimation error times any lower
bound for the smallest information eigenvalue by a logarithm of the regressor energy.
-/

open MeasureTheory Filter Matrix
open MathlibExt.Analysis.Control.RecursiveLeastSquares

@[expose] public section

namespace MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted

/-- **Convergence rate of recursive least squares under martingale-difference noise**
(Xie, Zhang and Guo, IEEE Trans. Automat. Control, DOI 10.1109/TAC.2020.3047989, Theorem 3.3
with one sensor; their introduction and Remark 3.3 attribute the single-sensor theory to Lai and
Wei, Ann. Statist. 10 (1982), and to Chen and Guo, *Identification and Stochastic Adaptive
Control*, Birkhäuser 1991). Let `(ℱ_k)` be a filtration, `θ ∈ ℝ^d` and
`y_{k+1} = φ_kᵀ θ + w_{k+1}`, where the regressor `φ_k` and the noise `w_k` are
`ℱ_k`-measurable (so `φ_k` may be computed by feedback from past outputs), the noise is a
martingale difference, `E[w_{k+1} | ℱ_k] = 0`, and for some `β > 2`,
`sup_k E[|w_{k+1}|^β | ℱ_k] < ∞` almost surely. Let `θ_t` be the RLS estimate from `θ_0` and a
positive definite `P_0`. Then almost surely, on the event `∑_{k ≤ t} |φ_k|² → ∞`, there is `C`
with `λ_min(t) |θ_{t+1} - θ|² ≤ C log(1 + ∑_{k ≤ t} |φ_k|²)` for all large `t`, where
`λ_min(t)` is the smallest eigenvalue of `P_0⁻¹ + ∑_{k ≤ t} φ_k φ_kᵀ`.

The smallest eigenvalue enters through its lower bounds `lam`
(`lam |x|² ≤ xᵀ (P_0⁻¹ + ∑_{k ≤ t} φ_k φ_kᵀ) x` for all `x`), which is equivalent. Compared
with the source, this statement also assumes `E|w_{k+1}|^β < ∞` (Mathlib's conditional
expectation of a non-integrable function is zero), and it is restricted to the event
`∑ |φ_k|² → ∞`, on which `log(1 + ∑ |φ_k|²)` and the source's
`log r_t = log(λ_max(P_0⁻¹) + ∑ |φ_k|²)` differ by a factor tending to one. -/
public theorem rls_error_sq_le_log_div_lambdaMin {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {d : ℕ}
    (θ : Fin d → ℝ) (φ : ℕ → Ω → Fin d → ℝ) (w y : ℕ → Ω → ℝ)
    (hφ : Adapted ℱ φ) (hw : Adapted ℱ w) {β : ℝ} (hβ : 2 < β)
    (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C)
    (hy : ∀ k ω, y (k + 1) ω = φ k ω ⬝ᵥ θ + w (k + 1) ω)
    (θ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t => ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) atTop atTop →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ lam : ℝ,
        (∀ x : Fin d → ℝ,
          lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (rlsInformation P₀ (fun k => φ k ω) (t + 1) *ᵥ x)) →
        lam * (((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ) ⬝ᵥ
            ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ)) ≤
          C * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω)
    := by
  filter_upwards [rls_energy_add_half_sum_le_log μ ℱ θ φ w y hφ hw hβ hint hmart hmom hy θ₀ hP₀]
    with ω hω hdiv
  obtain ⟨C₀, C₁, h₀, _, henergy⟩ := hω
  have hlog : Tendsto (fun t => Real.log (1 + ∑ k ∈ Finset.range (t + 1),
      φ k ω ⬝ᵥ φ k ω)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_left zero_le_one) hdiv)
  refine ⟨C₀ + C₁, ?_⟩
  filter_upwards [henergy, hlog.eventually (eventually_ge_atTop 1)] with t ht hlarge lam hlam
  refine (hlam _).trans ((le_add_of_nonneg_right ?_).trans (ht.trans ?_))
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) ?_)
    rw [rls_snd_eq_inv hP₀]
    exact add_nonneg zero_le_one
      ((posDef_rlsInformation hP₀ _ k).inv.posSemidef.dotProduct_mulVec_nonneg _)
  · rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right h₀ hlarge) _

end MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted
