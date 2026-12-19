/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Function
public import MathlibExt.Analysis.ODE.GronwallIntegral

/-! # Impulsive limit of short mosquito releases -/

@[expose] public section

namespace WantedExt.Biology.ImpulsiveMosquitoReleasesWanted

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The release rate
$u_\varepsilon(t) = \sum_i (c_i/\varepsilon)\,\mathbf 1_{[t_i, t_i+\varepsilon]}(t)$ of pulses
of width $\varepsilon$ starting at the release times $t_i$, each delivering its dose $c_i$ when
$\varepsilon > 0$; the intervals include both endpoints. -/
noncomputable def pulseRate {n : ℕ} (times doses : Fin n → ℝ) (ε t : ℝ) : ℝ :=
  ∑ i, (Icc (times i) (times i + ε)).indicator (fun _ => doses i / ε) t

/-- The combined dose at a release time, allowing coincident releases. -/
noncomputable def releaseAmount {n : ℕ} (times doses : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if times i = t then doses i else 0

/-- The coordinate `G(p) = ∫₀ᵖ dq / g(q)`, the antiderivative of `1 / g` vanishing at `0`, used on
`[0, 1)`. -/
noncomputable def releaseCoordinate (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..p, (g q)⁻¹

/-- `p` solves `p' = f(p) + u_ε(t) g(p)`, `p(0) = p₀`, on `t ≥ 0` in integral form, `u_ε` being the
pulse rate: for every `t ≥ 0`, `p(t) ∈ [0, 1]`, the right-hand side is integrable on `[0, t]`, and
`p(t) = p₀ + ∫₀ᵗ (f(p(s)) + u_ε(s) g(p(s))) ds`. So pulse endpoints need no derivative. -/
def IsPulseSolution {n : ℕ} (f g : ℝ → ℝ) (times doses : Fin n → ℝ)
    (p₀ ε : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => f (p s) + pulseRate times doses ε s * g (p s))
        volume 0 t ∧
      p t = p₀ + ∫ s in (0 : ℝ)..t, f (p s) + pulseRate times doses ε s * g (p s)

/-- `p` solves the impulsive system on `t ≥ 0`: `p(0) = p₀`; `p(t) ∈ [0, 1)`; `p' = f(p)` at every
`t ≥ 0` that is no release time (from the right at `0`); `p(tᵢ) = p(tᵢ⁻)` when `tᵢ > 0`; and
`p(tᵢ⁺) = Ginv(G(p(tᵢ)) + c(tᵢ))`, where `G` is the release coordinate and `c(tᵢ)` is the combined
dose at `tᵢ`. At time zero the pre-release value is the initial state. -/
def IsImpulsiveSolution {n : ℕ} (f g : ℝ → ℝ) (times doses : Fin n → ℝ)
    (p₀ : ℝ) (Ginv p : ℝ → ℝ) : Prop :=
  p 0 = p₀ ∧ (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
    (∀ t ∈ Ici (0 : ℝ), (∀ i, t ≠ times i) →
      HasDerivWithinAt p (f (p t)) (Ici (0 : ℝ)) t) ∧
    (∀ i, 0 < times i → Tendsto p (𝓝[<] (times i)) (𝓝 (p (times i)))) ∧
    ∀ i, Tendsto p (𝓝[>] (times i))
      (𝓝 (Ginv (releaseCoordinate g (p (times i)) + releaseAmount times doses (times i))))

/-- **Impulsive limit of short mosquito releases.** Let `f` and `g` be `C¹` on `[0, 1]`, with
`g > 0` on `[0, 1)`, `f(0) ≥ 0` and `f(1) = g(1) = 0`, and let `p₀ ∈ [0, 1)`. For nonnegative doses
at ordered release times `tᵢ ≥ 0`, solutions of `p' = f(p) + uε g(p)` converge pointwise as `ε → 0⁺`
to the impulsive solution.
The reciprocal-integral coordinate maps `[0, 1)` bijectively onto `[0, ∞)`; its inverse gives
`p(tᵢ⁺) = G⁻¹(G(p(tᵢ⁻)) + cᵢ)`. Between releases the equation is `p' = f(p)`.

Pointwise convergence at a pulse's starting time uses the pre-release value, since every
finite-width solution is continuous there. Equal release times are combined by summing their
doses. The integral solution formulation includes the initial condition and the state constraint
`[0, 1]`; the conclusion strengthens the latter to `[0, 1)`. Uniqueness concerns `t ≥ 0`.
The integral Gronwall estimate is supplied by
`MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo,
*Vector-borne disease outbreak control via instant releases*, Journal of Mathematical Biology
89:63 (2024), Section 3, Proposition 1 and equations (8)–(12),
https://doi.org/10.1007/s00285-024-02159-9. The additive-control and sterile-male examples,
and the Wolbachia coefficients and bistability threshold, provide model context. The source does not
prove that `G` maps `[0, 1)` onto `[0, ∞)`, that the solutions stay below `1`, or the uniqueness
clause. -/
theorem_wanted tendsto_pulse_solution (f g : ℝ → ℝ) {n : ℕ}
    (times doses : Fin n → ℝ) (p₀ : ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    (hf_zero : 0 ≤ f 0) (hf_one : f 1 = 0) (hg_one : g 1 = 0)
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    (htimes_nonneg : ∀ i, 0 ≤ times i) (htimes_ordered : Monotone times)
    (hdoses : ∀ i, 0 ≤ doses i)
    (pε : ℝ → ℝ → ℝ)
    (hsolutions : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (pε ε)) :
    BijOn (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
      ∃ Ginv p : ℝ → ℝ,
        MapsTo Ginv (Ici (0 : ℝ)) (Ico (0 : ℝ) 1) ∧
        InvOn Ginv (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
        IsImpulsiveSolution f g times doses p₀ Ginv p ∧
        (∀ ε, 0 < ε → ∀ t ∈ Ici (0 : ℝ), pε ε t ∈ Ico (0 : ℝ) 1) ∧
        (∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε => pε ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t))) ∧
        ∀ q : ℝ → ℝ, IsImpulsiveSolution f g times doses p₀ Ginv q →
          EqOn q p (Ici (0 : ℝ))

end WantedExt.Biology.ImpulsiveMosquitoReleasesWanted
