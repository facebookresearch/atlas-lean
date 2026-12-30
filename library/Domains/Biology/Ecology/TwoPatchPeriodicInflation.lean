/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Analysis.Asymptotics.BoundedDeviationRatio

/-!
# Explicit growth rate and inflation thresholds of the periodic two-patch model

Two patches hold densities `x₁` and `x₂` of one population, which disperses between them at
the symmetric rate `m`:
`x₁' = (u(t) - ε) x₁ + m (x₂ - x₁)` and `x₂' = (-u(t) - ε) x₂ + m (x₁ - x₂)`, where
`0 < ε < 1` and `u` is the square wave of period `2T > 0` equal to `1` on `[0, T)` and to `-1`
on `[T, 2T)`. Each patch alternates between the growth rates `1 - ε > 0` and `-(1 + ε) < 0`,
out of phase with the other. Since `u` jumps, a solution is a continuous path whose right
derivative satisfies the equations (`IsTwoPatchSolution`).

For `m ≥ 0` and `T > 0`, both densities of every solution with positive initial densities
have the exponential growth rate `Δ(ε, m, T)` of Benaïm, Lobry, Sari and Strickler, which has a
closed form (`growthRate`); inflation means `Δ(ε, m, T) > 0`. For `0 < ε < 1` the module also
proves the limits of `Δ` as `T → ∞` (for `m > 0`), as `T → 0` (for `m ≥ 0`), and as `m → 0` and
`m → ∞` (for `T > 0`); the threshold `T*(ε, m)` in the period for
`0 < m < (1 - ε²) / (2ε)`, with a positive lower bound independent of `m`; and the asymptotic
`m*(ε, T) ∼ exp (-(1 - ε) T)` of the inflation threshold in the dispersal rate as `T → ∞`.

## Main definitions

* `switchingSignal T t`: the square wave `u` of half-period `T` (for `T > 0`).
* `IsTwoPatchSolution r₁ r₂ m x`: solutions of the two-patch model with growth rates `r₁`, `r₂`.
* `phaseFlow ε m u s x`: the explicit formula for one phase with constant signal value `u`, which
  solves that phase when `u² = 1` (`hasDerivAt_phaseFlow`).
* `growthRate ε m T`: the closed form `Δ(ε, m, T)`.
* `dispersalInflationThreshold ε T`: the inflation threshold `m*(ε, T)` in the dispersal rate,
  the infimum of the `m > 0` with `Δ(ε, m, T) > 0`.

## Main results

* `growthRate_and_inflation_thresholds`: for `0 < ε < 1`, the existence of solutions for
  `m ≥ 0` and `T > 0`, and the common growth rate `Δ(ε, m, T)` of both densities of every
  solution with positive initial densities; the limits of `Δ` (as `T → ∞` for
  `m > 0`, as `T → 0` for `m ≥ 0`, as `m → 0` and `m → ∞` for `T > 0`); a `T₀ > 0` below which
  `Δ < 0` for all `m > 0`, and the threshold `T* ≥ T₀` for `0 < m < (1 - ε²) / (2ε)`; and
  `m*(ε, T) ∼ exp (-(1 - ε) T)` as `T → ∞`.
* `hasDerivAt_phaseFlow`: for `u² = 1`, the explicit phase flow solves the system with
  constant growth rates `u - ε` and `-u - ε`.
* `smul_le_phaseFlow`: for `m ≥ 0`, `u² = 1` and `s ≥ 0`, the phase flow of a nonnegative
  initial value is at least `e^{-(m + ε + √(1 + m²)) s}` times it, componentwise.

## Implementation notes

The closed form equals `arsinh μ / T - (m + ε)` with `μ = m sinh (T √(1 + m²)) / √(1 + m²)`,
for all real `ε`, `m` and `T` (both sides are `-(m + ε)` at `T = 0`). For `T > 0`, a solution
follows `phaseFlow` on each phase, by `ODE_solution_unique_of_mem_Icc_right`, and the monodromy
`phaseFlow (-1) T ∘ phaseFlow 1 T` has an explicit eigenvector with positive entries and the
eigenvalue `exp (2 T Δ(ε, m, T))`; for `m ≥ 0` the phase flows preserve the componentwise order,
so the densities of a solution with positive initial densities are squeezed between positive
multiples of the solution through that eigenvector. For
`m > 0`, `T ↦ T Δ(ε, m, T)` is strictly convex on `T ≥ 0`, which gives the threshold in the
period; for `0 < ε < 1`, the asymptotic of `m*(ε, T)` comes from the limit
`arsinh μ(m, T) - ε T → log c` as `T → ∞` along `m = c e^{-(1 - ε) T}`, for `c > 0`.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2,
  Propositions 2.4 and 2.6–2.10, and Appendices D–G.
-/

@[expose] public section

namespace Domains.Biology.Ecology.TwoPatchPeriodicInflation

open Filter Topology Set Real

/-- **Switching signal of the periodic two-patch model.** For a half-period `T`, the signal is
`u(t) = 1` if the fractional part of `t / (2T)` is less than `1/2`, and `u(t) = -1` otherwise,
with `t / 0` read as `0`.

Benaïm, Lobry, Sari and Strickler take `T ≥ 0` and `u` of period `2T`, equal to `1` on `[0, T)`
and to `-1` on `[T, 2T)`.

Source: M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and
spatial variations in persistence of populations*, Theoretical Population Biology 154 (2023),
1–26 (arXiv:2111.12633), Section 2.3.1. -/
noncomputable def switchingSignal (T t : ℝ) : ℝ :=
  if Int.fract (t / (2 * T)) < 1 / 2 then 1 else -1

/-- **Solutions of the two-patch model with symmetric dispersal.** For growth-rate functions
`r₁ r₂ : ℝ → ℝ` and a real `m`, a path `x = (x₁, x₂) : ℝ → ℝ × ℝ` is a solution when it is
continuous on `t ≥ 0` and, at every `t ≥ 0`, has right derivative
`(r₁(t) x₁(t) + m (x₂(t) - x₁(t)), r₂(t) x₂(t) + m (x₁(t) - x₂(t)))`.

Benaïm, Lobry, Sari and Strickler write this system as `Σ(r₁, r₂, m, T)` (their equation (8)),
with `m ≥ 0` the dispersal rate and `r₁`, `r₂` piecewise constant.

Source: Benaïm, Lobry, Sari and Strickler (2023), Section 2.2. -/
def IsTwoPatchSolution (r₁ r₂ : ℝ → ℝ) (m : ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt x
      (r₁ t * (x t).1 + m * ((x t).2 - (x t).1), r₂ t * (x t).2 + m * ((x t).1 - (x t).2))
      (Ici t) t

/-- **Explicit formula for one phase of the two-patch model.** For reals `ε`, `m`, `u`, `s` and
`x = (x₁, x₂)`, with `ω = √(1 + m²)`, `phaseFlow ε m u s x` is
`e^{-(m + ε) s} (cosh (ω s) x₁ + (sinh (ω s) / ω) (u x₁ + m x₂),
cosh (ω s) x₂ + (sinh (ω s) / ω) (m x₁ - u x₂))`.

Benaïm, Lobry, Sari and Strickler write the phases `u = ±1`, for `0 ≤ ε ≤ 1` and `m ≥ 0`, as
`e^{s M^u_{ε,m}}` with `M^u_{ε,m} = ((u - m - ε, m), (m, -u - m - ε))` (their equations (33)
and (34)).

Source: derived here, for the matrices `M^u_{ε,m}` of Benaïm, Lobry, Sari and Strickler (2023),
Section 2.3.4. -/
noncomputable def phaseFlow (ε m u s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-(m + ε) * s) * (Real.cosh (√(1 + m ^ 2) * s) * x.1 +
      Real.sinh (√(1 + m ^ 2) * s) / √(1 + m ^ 2) * (u * x.1 + m * x.2)),
    Real.exp (-(m + ε) * s) * (Real.cosh (√(1 + m ^ 2) * s) * x.2 +
      Real.sinh (√(1 + m ^ 2) * s) / √(1 + m ^ 2) * (m * x.1 - u * x.2)))

/-- **Explicit growth rate of the periodic two-patch model.** With `b = exp (T √(1 + m²))` and
`C = m² b⁴ + 2 m² b² + 4 b² + m²`,
`Δ(ε, m, T) = (1 / (2T)) log ((m² b⁴ + 2 b² + m² + m (b² - 1) √C) / (2 (1 + m²) b²)) - (m + ε)`,
with `1 / 0` read as `0`, `log x` read as `log |x|` for `x < 0`, and `log 0` read as `0`.

Benaïm, Lobry, Sari and Strickler state this formula (Proposition 2.7) for `0 ≤ ε ≤ 1`, `m ≥ 0`
and `T > 0`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Proposition 2.7 and Appendix E. -/
noncomputable def growthRate (ε m T : ℝ) : ℝ :=
  1 / (2 * T) * Real.log
      ((m ^ 2 * Real.exp (T * √(1 + m ^ 2)) ^ 4 + 2 * Real.exp (T * √(1 + m ^ 2)) ^ 2 + m ^ 2 +
          m * (Real.exp (T * √(1 + m ^ 2)) ^ 2 - 1) *
            √(m ^ 2 * Real.exp (T * √(1 + m ^ 2)) ^ 4 +
              2 * m ^ 2 * Real.exp (T * √(1 + m ^ 2)) ^ 2 +
              4 * Real.exp (T * √(1 + m ^ 2)) ^ 2 + m ^ 2)) /
        (2 * (1 + m ^ 2) * Real.exp (T * √(1 + m ^ 2)) ^ 2)) - (m + ε)

/-- **Inflation threshold in the dispersal rate of the periodic two-patch model.** For reals `ε`
and `T`, `m*(ε, T)` is the infimum of the set of `m > 0` with `growthRate ε m T > 0`, with the
infimum of the empty set read as `0`.

Benaïm, Lobry, Sari and Strickler describe it, for `0 ≤ ε ≤ 1` and `T > 0`, as the threshold
value at which `m ↦ Δ(ε, m, T)` becomes positive (Proposition 2.9).

Source: Benaïm, Lobry, Sari and Strickler (2023), Proposition 2.9. -/
noncomputable def dispersalInflationThreshold (ε T : ℝ) : ℝ :=
  sInf {m : ℝ | 0 < m ∧ 0 < growthRate ε m T}

/-! ### The closed form through `arsinh` -/

private lemma omega_pos (m : ℝ) : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)

private lemma omega_sq (m : ℝ) : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)

private lemma one_le_omega (m : ℝ) : 1 ≤ √(1 + m ^ 2) :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg m])

-- `μ(m, T) = m sinh (ω T) / ω` with `ω = √(1 + m²)`.
private noncomputable def mu (m T : ℝ) : ℝ := m * Real.sinh (√(1 + m ^ 2) * T) / √(1 + m ^ 2)

private lemma growthRate_eq_arsinh (ε m T : ℝ) :
    growthRate ε m T = Real.arsinh (mu m T) / T - (m + ε) := by
  have hω : 0 < √(1 + m ^ 2) := omega_pos m
  have hω2 : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := omega_sq m
  set ω := √(1 + m ^ 2) with hω_def
  set b := Real.exp (T * ω) with hb_def
  have hb : 0 < b := Real.exp_pos _
  have hsinh : Real.sinh (ω * T) = (b - b⁻¹) / 2 := by
    rw [Real.sinh_eq, hb_def, ← Real.exp_neg, mul_comm]
  have hμ : mu m T = m * (b ^ 2 - 1) / (2 * ω * b) := by
    rw [mu, ← hω_def, hsinh]
    field_simp
  set μ := mu m T with hμ_def
  have hr2 : √(1 + μ ^ 2) ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
  set r := √(1 + μ ^ 2) with hr_def
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hC : m ^ 2 * b ^ 4 + 2 * m ^ 2 * b ^ 2 + 4 * b ^ 2 + m ^ 2 =
      (2 * ω * b) ^ 2 * (1 + μ ^ 2) := by
    rw [hμ]
    field_simp
    linear_combination (-4 * b ^ 2) * hω2
  have hsqrtC : √(m ^ 2 * b ^ 4 + 2 * m ^ 2 * b ^ 2 + 4 * b ^ 2 + m ^ 2) = 2 * ω * b * r := by
    rw [hC, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hμ' : μ * (2 * ω * b) = m * (b ^ 2 - 1) := by
    rw [hμ]; field_simp
  have hnum' : m ^ 2 * b ^ 4 + 2 * b ^ 2 + m ^ 2 + m * (b ^ 2 - 1) * (2 * ω * b * r) =
      (μ + r) ^ 2 * (2 * (1 + m ^ 2) * b ^ 2) := by
    linear_combination (-(2 * μ * ω * b + m * (b ^ 2 - 1) + 2 * ω * b * r)) * hμ' +
      (2 * b ^ 2 * (2 * μ ^ 2 + 2 * μ * r)) * hω2 + (-2 * (1 + m ^ 2) * b ^ 2) * hr2
  have hnum : (m ^ 2 * b ^ 4 + 2 * b ^ 2 + m ^ 2 + m * (b ^ 2 - 1) * (2 * ω * b * r)) /
      (2 * (1 + m ^ 2) * b ^ 2) = (μ + r) ^ 2 := by
    rw [hnum', mul_div_assoc, div_self (by positivity), mul_one]
  have hpos : 0 < μ + r := Real.exp_arsinh μ ▸ Real.exp_pos _
  unfold growthRate
  rw [← hω_def, ← hb_def, hsqrtC, hnum, Real.log_pow, Real.arsinh, ← hr_def]
  field_simp
  ring

/-! ### Explicit flows of the two phases -/

-- The vector field of one phase, with signal value `u`.
private def field (ε m u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((u - ε) * x.1 + m * (x.2 - x.1), (-u - ε) * x.2 + m * (x.1 - x.2))

private lemma phaseFlow_zero (ε m u : ℝ) (x : ℝ × ℝ) : phaseFlow ε m u 0 x = x := by
  simp [phaseFlow]

private lemma hasDerivAt_phaseFlow_field (ε m : ℝ) {u : ℝ} (hu : u ^ 2 = 1) (x : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => phaseFlow ε m u s x) (field ε m u (phaseFlow ε m u s x)) s := by
  have hω : 0 < √(1 + m ^ 2) := omega_pos m
  have hω2 := omega_sq m
  set ω := √(1 + m ^ 2)
  have he : HasDerivAt (fun s => Real.exp (-(m + ε) * s))
      (Real.exp (-(m + ε) * s) * (-(m + ε))) s := by
    simpa using ((hasDerivAt_id s).const_mul (-(m + ε))).exp
  have hc : HasDerivAt (fun s => Real.cosh (ω * s)) (Real.sinh (ω * s) * ω) s := by
    simpa using ((hasDerivAt_id s).const_mul ω).cosh
  have hs : HasDerivAt (fun s => Real.sinh (ω * s)) (Real.cosh (ω * s) * ω) s := by
    simpa using ((hasDerivAt_id s).const_mul ω).sinh
  have h1 : HasDerivAt (fun s => Real.exp (-(m + ε) * s) *
      (Real.cosh (ω * s) * x.1 + Real.sinh (ω * s) / ω * (u * x.1 + m * x.2)))
      (Real.exp (-(m + ε) * s) * (-(m + ε)) *
          (Real.cosh (ω * s) * x.1 + Real.sinh (ω * s) / ω * (u * x.1 + m * x.2)) +
        Real.exp (-(m + ε) * s) *
          (Real.sinh (ω * s) * ω * x.1 + Real.cosh (ω * s) * ω / ω * (u * x.1 + m * x.2))) s :=
    he.mul ((hc.mul_const x.1).add ((hs.div_const ω).mul_const (u * x.1 + m * x.2)))
  have h2 : HasDerivAt (fun s => Real.exp (-(m + ε) * s) *
      (Real.cosh (ω * s) * x.2 + Real.sinh (ω * s) / ω * (m * x.1 - u * x.2)))
      (Real.exp (-(m + ε) * s) * (-(m + ε)) *
          (Real.cosh (ω * s) * x.2 + Real.sinh (ω * s) / ω * (m * x.1 - u * x.2)) +
        Real.exp (-(m + ε) * s) *
          (Real.sinh (ω * s) * ω * x.2 + Real.cosh (ω * s) * ω / ω * (m * x.1 - u * x.2))) s :=
    he.mul ((hc.mul_const x.2).add ((hs.div_const ω).mul_const (m * x.1 - u * x.2)))
  refine (h1.prodMk h2).congr_deriv ?_
  simp only [field, phaseFlow, Prod.mk.injEq]
  constructor
  · field_simp
    linear_combination (ω * x.1 * Real.sinh (s * ω)) * (hω2 - hu)
  · field_simp
    linear_combination (ω * x.2 * Real.sinh (s * ω)) * (hω2 - hu)

/-- **The explicit phase flow solves the two-patch model with constant growth rates.** For
`u² = 1`, the derivative of `s ↦ y(s) = phaseFlow ε m u s x` at every `s` is
`((u - ε) y₁(s) + m (y₂(s) - y₁(s)), (-u - ε) y₂(s) + m (y₁(s) - y₂(s)))`.

Benaïm, Lobry, Sari and Strickler switch between these two constant systems, `Σ⁺(ε, m)` for
`u = 1` and `Σ⁻(ε, m)` for `u = -1`, for `0 ≤ ε ≤ 1` and `m ≥ 0` (their equations (13) and (14)).

Source: derived here; Benaïm, Lobry, Sari and Strickler (2023), Section 2.3.1. -/
theorem hasDerivAt_phaseFlow (ε m : ℝ) {u : ℝ} (hu : u ^ 2 = 1) (x : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => phaseFlow ε m u s x)
      ((u - ε) * (phaseFlow ε m u s x).1 + m * ((phaseFlow ε m u s x).2 - (phaseFlow ε m u s x).1),
        (-u - ε) * (phaseFlow ε m u s x).2 +
          m * ((phaseFlow ε m u s x).1 - (phaseFlow ε m u s x).2)) s :=
  hasDerivAt_phaseFlow_field ε m hu x s

/-! ### Uniqueness on one phase -/

private lemma lipschitzWith_field (ε m u : ℝ) : ∃ K, LipschitzWith K (field ε m u) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((u - ε - m) • ContinuousLinearMap.fst ℝ ℝ ℝ + m • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (m • ContinuousLinearMap.fst ℝ ℝ ℝ + (-u - ε - m) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : field ε m u = L := by
    funext x
    ext <;> simp [field, L] <;> ring
  exact ⟨‖L‖₊, hL ▸ L.lipschitzWith⟩

-- For `u² = 1`, a solution of one phase's equation on `[a, b]` is the explicit flow from its
-- value at `a`.
private lemma eqOn_phaseFlow {ε m u a b : ℝ} (hu : u ^ 2 = 1) {x : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt x (field ε m u (x t)) (Ici t) t) :
    ∀ t ∈ Icc a b, x t = phaseFlow ε m u (t - a) (x a) := by
  obtain ⟨K, hK⟩ := lipschitzWith_field ε m u
  have hg : ∀ t, HasDerivAt (fun t => phaseFlow ε m u (t - a) (x a))
      (field ε m u (phaseFlow ε m u (t - a) (x a))) t := fun t =>
    (hasDerivAt_phaseFlow_field ε m hu (x a) (t - a)).comp_sub_const t a
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field ε m u) (s := fun _ => univ)
    (K := K) (fun _ _ => hK.lipschitzOnWith) hcont hderiv (fun _ _ => mem_univ _)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by simp [phaseFlow_zero]) ht

/-! ### The switching signal on each phase -/

-- For `T > 0` and `2 j T ≤ t < (2 j + 2) T`, the fractional part of `t / (2 T)` is `t / (2 T) - j`.
private lemma fract_div_two_mul {T : ℝ} (hT : 0 < T) (j : ℕ) {t : ℝ} (h₁ : 2 * j * T ≤ t)
    (h₂ : t < (2 * j + 2) * T) : Int.fract (t / (2 * T)) = t / (2 * T) - j := by
  refine Int.fract_eq_iff.2 ⟨?_, ?_, j, by simp⟩
  · rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith

private lemma switchingSignal_eq_pow {T : ℝ} (hT : 0 < T) (k : ℕ) {t : ℝ}
    (ht₁ : k * T ≤ t) (ht₂ : t < (k + 1) * T) : switchingSignal T t = (-1) ^ k := by
  unfold switchingSignal
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k <;> push_cast at ht₁ ht₂ <;>
    rw [fract_div_two_mul hT j (by linarith) (by linarith)]
  · rw [ite_eq_left, pow_mul, neg_one_sq, one_pow]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith
  · rw [ite_eq_right, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [not_lt, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith

private lemma sq_neg_one_pow (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

-- For `T > 0`, on the `k`-th phase `[k T, (k + 1) T]` a solution follows the explicit flow of
-- that phase.
private lemma solution_eq_phaseFlow {ε m T : ℝ} (hT : 0 < T) {x : ℝ → ℝ × ℝ}
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x)
    (k : ℕ) {a t : ℝ} (ha : k * T ≤ a) (hat : a ≤ t) (ht : t ≤ (k + 1) * T) :
    x t = phaseFlow ε m ((-1) ^ k) (t - a) (x a) := by
  have hk0 : (0 : ℝ) ≤ k * T := by positivity
  refine eqOn_phaseFlow (sq_neg_one_pow k) (hx.1.mono fun s hs => ?_) (fun s hs => ?_) t ⟨hat, ht⟩
  · exact Set.mem_Ici.2 (hk0.trans (ha.trans hs.1))
  · have hsig : switchingSignal T s = (-1) ^ k :=
      switchingSignal_eq_pow hT k (ha.trans hs.1) hs.2
    have h := hx.2 s (hk0.trans (ha.trans hs.1))
    simp only [hsig] at h
    exact h

/-! ### Positivity and linearity of the phase flows -/

/-- **Lower bound for the phase flow of the two-patch model.** For reals `ε`, `m`, `u`, `s` with
`m ≥ 0`, `u² = 1` and `s ≥ 0`, and `x = (x₁, x₂)` with `x₁, x₂ ≥ 0`, each component of
`phaseFlow ε m u s x` is at least the matching component of `e^{-(m + ε + √(1 + m²)) s} x`; in
particular the phase flow keeps positive densities positive.

Benaïm, Lobry, Sari and Strickler note that the solutions of their system (8) stay positive from
positive initial densities (Section 2.2); their phases have `u = ±1`, `0 ≤ ε ≤ 1` and `m ≥ 0`
(Section 2.3.1).

Source: the lower bound is derived here; the positivity is noted in Benaïm, Lobry, Sari and
Strickler (2023), Section 2.2. -/
theorem smul_le_phaseFlow {ε m u s : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (hs : 0 ≤ s)
    {x : ℝ × ℝ} (hx : 0 ≤ x) :
    Real.exp (-(m + ε + √(1 + m ^ 2)) * s) • x ≤ phaseFlow ε m u s x := by
  have hω : 0 < √(1 + m ^ 2) := omega_pos m
  set ω := √(1 + m ^ 2) with hω_def
  have hS : 0 ≤ Real.sinh (ω * s) := Real.sinh_nonneg_iff.2 (by positivity)
  have hSω : Real.sinh (ω * s) / ω ≤ Real.sinh (ω * s) := div_le_self hS (one_le_omega m)
  have hSω0 : 0 ≤ Real.sinh (ω * s) / ω := by positivity
  obtain ⟨hu1, hu2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu.le)
  obtain ⟨hx1, hx2⟩ := Prod.le_def.1 hx
  simp only [Prod.fst_zero, Prod.snd_zero] at hx1 hx2
  have hexp : Real.exp (-(m + ε + ω) * s) =
      Real.exp (-(m + ε) * s) * (Real.cosh (ω * s) - Real.sinh (ω * s)) := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; ring_nf
  have he : 0 < Real.exp (-(m + ε) * s) := Real.exp_pos _
  refine Prod.le_def.2 ⟨?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul, phaseFlow, hexp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    have h1 : -x.1 ≤ u * x.1 + m * x.2 := by nlinarith
    have h2 : Real.sinh (ω * s) / ω * (-x.1) ≤ Real.sinh (ω * s) / ω * (u * x.1 + m * x.2) :=
      mul_le_mul_of_nonneg_left h1 hSω0
    nlinarith
  · simp only [Prod.smul_snd, smul_eq_mul, phaseFlow, hexp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    have h1 : -x.2 ≤ m * x.1 - u * x.2 := by nlinarith
    have h2 : Real.sinh (ω * s) / ω * (-x.2) ≤ Real.sinh (ω * s) / ω * (m * x.1 - u * x.2) :=
      mul_le_mul_of_nonneg_left h1 hSω0
    nlinarith

private lemma phaseFlow_sub (ε m u s : ℝ) (x y : ℝ × ℝ) :
    phaseFlow ε m u s y - phaseFlow ε m u s x = phaseFlow ε m u s (y - x) := by
  ext <;> simp [phaseFlow] <;> ring

private lemma phaseFlow_smul (ε m u s c : ℝ) (x : ℝ × ℝ) :
    phaseFlow ε m u s (c • x) = c • phaseFlow ε m u s x := by
  ext <;> simp [phaseFlow] <;> ring

private lemma phaseFlow_mono {ε m u s : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (hs : 0 ≤ s)
    {x y : ℝ × ℝ} (hxy : x ≤ y) : phaseFlow ε m u s x ≤ phaseFlow ε m u s y := by
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hxy
  have h0 : (0 : ℝ × ℝ) ≤ y - x := Prod.le_def.2 ⟨by simp; linarith, by simp; linarith⟩
  have h := Prod.le_def.1 (smul_le_phaseFlow (ε := ε) hm hu hs h0)
  have he := Real.exp_pos (-(m + ε + √(1 + m ^ 2)) * s)
  rw [← phaseFlow_sub] at h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at h
  refine Prod.le_def.2 ⟨?_, ?_⟩
  · nlinarith [h.1]
  · nlinarith [h.2]

/-! ### The monodromy and its positive eigenvector -/

-- An eigenvector of the monodromy `phaseFlow (-1) T ∘ phaseFlow 1 T`, with positive entries for
-- `T ≥ 0`.
private noncomputable def eigVec (m T : ℝ) : ℝ × ℝ :=
  (Real.cosh (√(1 + m ^ 2) * T) - Real.sinh (√(1 + m ^ 2) * T) / √(1 + m ^ 2),
    √(1 + mu m T ^ 2))

-- Its eigenvalue, the Floquet multiplier `exp (-2 (m + ε) T) (μ + √(1 + μ²))²`.
private noncomputable def floquet (ε m T : ℝ) : ℝ :=
  Real.exp (-(2 * (m + ε) * T)) * (mu m T + √(1 + mu m T ^ 2)) ^ 2

private lemma eigVec_pos (m : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 < (eigVec m T).1 ∧ 0 < (eigVec m T).2 := by
  have hω : 0 < √(1 + m ^ 2) := omega_pos m
  have hS : 0 ≤ Real.sinh (√(1 + m ^ 2) * T) := Real.sinh_nonneg_iff.2 (by positivity)
  refine ⟨?_, Real.sqrt_pos.2 (by positivity)⟩
  have h1 : Real.sinh (√(1 + m ^ 2) * T) / √(1 + m ^ 2) ≤ Real.sinh (√(1 + m ^ 2) * T) :=
    div_le_self hS (one_le_omega m)
  have h2 := Real.sinh_lt_cosh (√(1 + m ^ 2) * T)
  simp only [eigVec]
  linarith

private lemma floquet_eq_exp (ε m T : ℝ) :
    floquet ε m T = Real.exp (2 * (Real.arsinh (mu m T) - (m + ε) * T)) := by
  rw [floquet, ← Real.exp_arsinh, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  ring_nf

private lemma floquet_pos (ε m T : ℝ) : 0 < floquet ε m T :=
  floquet_eq_exp ε m T ▸ Real.exp_pos _

private lemma monodromy_eigVec (ε m T : ℝ) :
    phaseFlow ε m (-1) T (phaseFlow ε m 1 T (eigVec m T)) = floquet ε m T • eigVec m T := by
  have hω : 0 < √(1 + m ^ 2) := omega_pos m
  have hω2 := omega_sq m
  have hr2 : √(1 + mu m T ^ 2) ^ 2 = 1 + mu m T ^ 2 := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(2 * (m + ε) * T)) = Real.exp (-(m + ε) * T) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hch := Real.cosh_sq (√(1 + m ^ 2) * T)
  unfold mu at hr2
  unfold floquet eigVec mu
  rw [hexp]
  set ω := √(1 + m ^ 2)
  set c := Real.cosh (ω * T)
  set S := Real.sinh (ω * T)
  set e := Real.exp (-(m + ε) * T)
  set r := √(1 + (m * S / ω) ^ 2)
  have hkey : c ^ 2 - (S / ω) ^ 2 = r ^ 2 := by
    rw [hr2]
    field_simp
    linear_combination ω ^ 2 * hch + S ^ 2 * hω2
  have step1 : phaseFlow ε m 1 T (c - S / ω, r) = (e * (m * S / ω + r)) • (r, c - S / ω) := by
    simp only [phaseFlow, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · linear_combination e * hkey
    · ring
  have step2 : phaseFlow ε m (-1) T (r, c - S / ω) = (e * (m * S / ω + r)) • (c - S / ω, r) := by
    simp only [phaseFlow, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · ring
    · linear_combination e * hkey
  rw [step1, phaseFlow_smul, step2, smul_smul]
  congr 1
  ring

private lemma log_floquet_div {ε m T : ℝ} (hT : 0 < T) :
    Real.log (floquet ε m T) / (2 * T) = growthRate ε m T := by
  rw [growthRate_eq_arsinh, floquet_eq_exp, Real.log_exp]
  field_simp

/-! ### Growth rate of the solutions -/

section Solutions

variable {ε m T : ℝ} {x : ℝ → ℝ × ℝ}

-- For `m ≥ 0` and `T > 0`, over a time `s` within one phase, each density of a solution with
-- nonnegative densities loses at most the factor `exp (-|m + ε + √(1 + m²)| s)`.
private lemma solution_step (hm : 0 ≤ m) (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x)
    (k : ℕ) {a b : ℝ} (ha : k * T ≤ a) (hab : a ≤ b) (hb : b ≤ (k + 1) * T) (hxa : 0 ≤ x a) :
    Real.exp (-(|m + ε + √(1 + m ^ 2)| * (b - a))) • x a ≤ x b := by
  rw [solution_eq_phaseFlow hT hx k ha hab hb]
  refine le_trans (smul_le_smul_of_nonneg_right ?_ hxa)
    (smul_le_phaseFlow hm (sq_neg_one_pow k) (sub_nonneg.2 hab) hxa)
  apply Real.exp_le_exp.2
  have := le_abs_self (m + ε + √(1 + m ^ 2))
  nlinarith [sub_nonneg.2 hab]

private lemma floor_bounds (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    (⌊t / T⌋₊ : ℝ) * T ≤ t ∧ t < (⌊t / T⌋₊ + 1) * T := by
  have h1 := Nat.floor_le (div_nonneg ht hT.le)
  have h2 := Nat.lt_floor_add_one (t / T)
  constructor
  · rwa [le_div_iff₀ hT] at h1
  · rwa [div_lt_iff₀ hT] at h2

-- For `m ≥ 0` and `T > 0`, over any time interval of length `s` from a time `a ≥ 0` where both
-- densities of a solution are nonnegative, each density loses at most the factor
-- `exp (-|m + ε + √(1 + m²)| s)`.
private lemma solution_lower (hm : 0 ≤ m) (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x) :
    ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ k * T → 0 ≤ x a →
      Real.exp (-(|m + ε + √(1 + m ^ 2)| * (b - a))) • x a ≤ x b := by
  set K := |m + ε + √(1 + m ^ 2)|
  intro k
  induction k with
  | zero =>
    intro a b ha hab hb _
    have hab' : a = b := le_antisymm hab (by simp at hb; linarith)
    subst hab'
    simp
  | succ k ih =>
    intro a b ha hab hb hxa
    by_cases hbk : b ≤ k * T
    · exact ih a b ha hab hbk hxa
    rw [not_le] at hbk
    by_cases hak : k * T ≤ a
    · exact solution_step hm hT hx k hak hab (by push_cast at hb; linarith) hxa
    rw [not_le] at hak
    have h1 := ih a (k * T) ha hak.le le_rfl hxa
    have h2 := solution_step hm hT hx k le_rfl hbk.le (by push_cast at hb; linarith)
      ((smul_nonneg (Real.exp_pos _).le hxa).trans h1)
    calc Real.exp (-(K * (b - a))) • x a
        = Real.exp (-(K * (b - k * T))) • (Real.exp (-(K * (k * T - a))) • x a) := by
          rw [smul_smul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(K * (b - k * T))) • x (k * T) :=
          smul_le_smul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ x b := h2

private lemma solution_pos (hm : 0 ≤ m) (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x)
    (h1 : 0 < (x 0).1) (h2 : 0 < (x 0).2) {t : ℝ} (ht : 0 ≤ t) :
    0 < (x t).1 ∧ 0 < (x t).2 := by
  have h := Prod.le_def.1 (solution_lower hm hT hx (⌊t / T⌋₊ + 1) 0 t le_rfl ht
    (by exact_mod_cast (floor_bounds hT ht).2.le) (Prod.le_def.2 ⟨h1.le, h2.le⟩))
  exact ⟨(mul_pos (Real.exp_pos _) h1).trans_le h.1, (mul_pos (Real.exp_pos _) h2).trans_le h.2⟩

private lemma solution_monodromy (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x) (n : ℕ) :
    x (((2 * (n + 1) : ℕ) : ℝ) * T) =
      phaseFlow ε m (-1) T (phaseFlow ε m 1 T (x (((2 * n : ℕ) : ℝ) * T))) := by
  have e1 := solution_eq_phaseFlow hT hx (2 * n) (a := ((2 * n : ℕ) : ℝ) * T)
    (t := ((2 * n + 1 : ℕ) : ℝ) * T) le_rfl (by push_cast; nlinarith) (by push_cast; nlinarith)
  have e2 := solution_eq_phaseFlow hT hx (2 * n + 1) (a := ((2 * n + 1 : ℕ) : ℝ) * T)
    (t := ((2 * (n + 1) : ℕ) : ℝ) * T) le_rfl (by push_cast; nlinarith) (by push_cast; nlinarith)
  have p1 : ((-1 : ℝ) ^ (2 * n)) = 1 := by rw [pow_mul]; norm_num
  have p2 : ((-1 : ℝ) ^ (2 * n + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [p1] at e1
  rw [p2] at e2
  have d1 : ((2 * n + 1 : ℕ) : ℝ) * T - ((2 * n : ℕ) : ℝ) * T = T := by push_cast; ring
  have d2 : ((2 * (n + 1) : ℕ) : ℝ) * T - ((2 * n + 1 : ℕ) : ℝ) * T = T := by push_cast; ring
  rw [d1] at e1
  rw [d2] at e2
  rw [e2, e1]

private lemma solution_sandwich (hm : 0 ≤ m) (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x)
    {α β : ℝ} (hlow : α • eigVec m T ≤ x 0) (hup : x 0 ≤ β • eigVec m T) (n : ℕ) :
    (α * floquet ε m T ^ n) • eigVec m T ≤ x (((2 * n : ℕ) : ℝ) * T) ∧
      x (((2 * n : ℕ) : ℝ) * T) ≤ (β * floquet ε m T ^ n) • eigVec m T := by
  have hmono : ∀ {y z : ℝ × ℝ}, y ≤ z →
      phaseFlow ε m (-1) T (phaseFlow ε m 1 T y) ≤ phaseFlow ε m (-1) T (phaseFlow ε m 1 T z) :=
    fun h => phaseFlow_mono hm (by norm_num) hT.le (phaseFlow_mono hm (by norm_num) hT.le h)
  have hmon : ∀ c : ℝ, phaseFlow ε m (-1) T (phaseFlow ε m 1 T (c • eigVec m T)) =
      (c * floquet ε m T) • eigVec m T := by
    intro c
    rw [phaseFlow_smul, phaseFlow_smul, monodromy_eigVec, smul_smul]
  induction n with
  | zero => simpa using ⟨hlow, hup⟩
  | succ n ih =>
    rw [solution_monodromy hT hx n]
    constructor
    · calc (α * floquet ε m T ^ (n + 1)) • eigVec m T
          = phaseFlow ε m (-1) T (phaseFlow ε m 1 T ((α * floquet ε m T ^ n) • eigVec m T)) := by
            rw [hmon, pow_succ, mul_assoc]
        _ ≤ _ := hmono ih.1
    · calc _ ≤ phaseFlow ε m (-1) T (phaseFlow ε m 1 T ((β * floquet ε m T ^ n) • eigVec m T)) :=
            hmono ih.2
        _ = _ := by rw [hmon, pow_succ, mul_assoc]

-- For `T, lam, α, β, w > 0`, two-sided bounds on one density keep its logarithm within a
-- constant of `L t`, with `L = log lam / (2T)`.
private lemma abs_log_sub_le_of_bounds {T lam K α β w : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) {g : ℝ → ℝ}
    (hlow : ∀ t, 0 ≤ t → Real.exp (-(K * (2 * T))) * (α * lam ^ ⌊t / (2 * T)⌋₊) * w ≤ g t)
    (hup : ∀ t, 0 ≤ t → Real.exp (-(K * (2 * T))) * g t ≤ β * lam ^ (⌊t / (2 * T)⌋₊ + 1) * w) :
    ∀ t, 0 ≤ t → |Real.log (g t) - Real.log lam / (2 * T) * t| ≤
      K * (2 * T) + |Real.log α| + |Real.log β| + |Real.log w| + 2 * |Real.log lam| := by
  intro t ht
  set n := ⌊t / (2 * T)⌋₊
  have hpos : 0 < g t := lt_of_lt_of_le (by positivity) (hlow t ht)
  have hl := Real.log_le_log (by positivity) (hlow t ht)
  have hu := Real.log_le_log (by positivity) (hup t ht)
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_mul hα.ne' (by positivity), Real.log_pow] at hl
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul (Real.exp_pos _).ne' hpos.ne',
    Real.log_exp, Real.log_mul hβ.ne' (by positivity), Real.log_pow] at hu
  have hn1 : (n : ℝ) ≤ t / (2 * T) := Nat.floor_le (by positivity)
  have hn2 : t / (2 * T) < n + 1 := Nat.lt_floor_add_one _
  have key : |(n : ℝ) * Real.log lam - Real.log lam / (2 * T) * t| ≤ |Real.log lam| := by
    rw [show Real.log lam / (2 * T) * t = t / (2 * T) * Real.log lam by ring, ← sub_mul,
      abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key ⊢
  push_cast at hu
  constructor
  · linarith [neg_abs_le (Real.log α), neg_abs_le (Real.log w), neg_abs_le (Real.log lam),
      abs_nonneg (Real.log β)]
  · linarith [le_abs_self (Real.log β), le_abs_self (Real.log w), le_abs_self (Real.log lam),
      abs_nonneg (Real.log α), abs_nonneg (Real.log lam)]

private lemma tendsto_log_solution (hm : 0 ≤ m) (hT : 0 < T)
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - ε)
      (fun t => -switchingSignal T t - ε) m x)
    (h1 : 0 < (x 0).1) (h2 : 0 < (x 0).2) :
    Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (growthRate ε m T)) ∧
      Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (growthRate ε m T)) := by
  have hpos := fun t (ht : 0 ≤ t) => solution_pos hm hT hx h1 h2 ht
  have hnn : ∀ t, 0 ≤ t → 0 ≤ x t := fun t ht =>
    Prod.le_def.2 ⟨(hpos t ht).1.le, (hpos t ht).2.le⟩
  obtain ⟨hw1, hw2⟩ := eigVec_pos m hT.le
  have hlam : 0 < floquet ε m T := floquet_pos ε m T
  set w := eigVec m T with hw_def
  set lam := floquet ε m T with hlam_def
  set K := |m + ε + √(1 + m ^ 2)| with hK_def
  have hK : 0 ≤ K := abs_nonneg _
  set α := min ((x 0).1 / w.1) ((x 0).2 / w.2) with hα_def
  set β := max ((x 0).1 / w.1) ((x 0).2 / w.2) with hβ_def
  have hα : 0 < α := lt_min (div_pos h1 hw1) (div_pos h2 hw2)
  have hβ : 0 < β := lt_max_of_lt_left (div_pos h1 hw1)
  have hlow : α • w ≤ x 0 := Prod.le_def.2
    ⟨(le_div_iff₀ hw1).1 (min_le_left _ _), (le_div_iff₀ hw2).1 (min_le_right _ _)⟩
  have hup : x 0 ≤ β • w := Prod.le_def.2
    ⟨(div_le_iff₀ hw1).1 (le_max_left _ _), (div_le_iff₀ hw2).1 (le_max_right _ _)⟩
  have hsand := solution_sandwich hm hT hx hlow hup
  have hlower := solution_lower hm hT hx
  have hbounds : ∀ t, 0 ≤ t →
      (Real.exp (-(K * (2 * T))) * (α * lam ^ ⌊t / (2 * T)⌋₊)) • w ≤ x t ∧
        Real.exp (-(K * (2 * T))) • x t ≤ (β * lam ^ (⌊t / (2 * T)⌋₊ + 1)) • w := by
    intro t ht
    set n := ⌊t / (2 * T)⌋₊ with hn_def
    have hn1 : (n : ℝ) ≤ t / (2 * T) := Nat.floor_le (by positivity)
    have hn2 : t / (2 * T) < n + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at hn1
    rw [div_lt_iff₀ (by positivity)] at hn2
    have ha0 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) * T := by positivity
    have hA := hlower (2 * (n + 1)) (((2 * n : ℕ) : ℝ) * T) t ha0 (by push_cast; linarith)
      (by push_cast; linarith) (hnn _ ha0)
    have hB := hlower (2 * (n + 1)) t (((2 * (n + 1) : ℕ) : ℝ) * T) ht (by push_cast; linarith)
      le_rfl (hnn t ht)
    obtain ⟨hs1, -⟩ := hsand n
    obtain ⟨-, hs2⟩ := hsand (n + 1)
    constructor
    · calc (Real.exp (-(K * (2 * T))) * (α * lam ^ n)) • w
          = Real.exp (-(K * (2 * T))) • ((α * lam ^ n) • w) := by rw [smul_smul]
        _ ≤ Real.exp (-(K * (2 * T))) • x (((2 * n : ℕ) : ℝ) * T) :=
            smul_le_smul_of_nonneg_left hs1 (Real.exp_pos _).le
        _ ≤ Real.exp (-(K * (t - ((2 * n : ℕ) : ℝ) * T))) • x (((2 * n : ℕ) : ℝ) * T) := by
            refine smul_le_smul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hnn _ ha0)
            push_cast
            have := mul_le_mul_of_nonneg_left (show t - 2 * n * T ≤ 2 * T by linarith) hK
            linarith
        _ ≤ x t := hA
    · calc Real.exp (-(K * (2 * T))) • x t
          ≤ Real.exp (-(K * (((2 * (n + 1) : ℕ) : ℝ) * T - t))) • x t := by
            refine smul_le_smul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hnn t ht)
            push_cast
            have := mul_le_mul_of_nonneg_left (show 2 * (n + 1) * T - t ≤ 2 * T by linarith) hK
            linarith
        _ ≤ x (((2 * (n + 1) : ℕ) : ℝ) * T) := hB
        _ ≤ (β * lam ^ (n + 1)) • w := hs2
  rw [← log_floquet_div hT]
  constructor
  · refine MathlibExt.Asymptotics.tendsto_div_of_abs_sub_mul_le (g := fun t => t)
      (tendsto_abs_atTop_atTop.comp tendsto_id)
      ((eventually_ge_atTop 0).mono (abs_log_sub_le_of_bounds (K := K) hT hlam hα hβ hw1
        (g := fun t => (x t).1) (fun t ht => ?_) (fun t ht => ?_)))
    · simpa [smul_eq_mul, mul_assoc] using (Prod.le_def.1 (hbounds t ht).1).1
    · simpa [smul_eq_mul, mul_assoc] using (Prod.le_def.1 (hbounds t ht).2).1
  · refine MathlibExt.Asymptotics.tendsto_div_of_abs_sub_mul_le (g := fun t => t)
      (tendsto_abs_atTop_atTop.comp tendsto_id)
      ((eventually_ge_atTop 0).mono (abs_log_sub_le_of_bounds (K := K) hT hlam hα hβ hw2
        (g := fun t => (x t).2) (fun t ht => ?_) (fun t ht => ?_)))
    · simpa [smul_eq_mul, mul_assoc] using (Prod.le_def.1 (hbounds t ht).1).2
    · simpa [smul_eq_mul, mul_assoc] using (Prod.le_def.1 (hbounds t ht).2).2

end Solutions

/-! ### Existence of solutions -/

section Existence

variable {ε m T : ℝ}

-- The densities at the switching times `k T` of the solution from `x₀`.
private noncomputable def switchValues (ε m T : ℝ) (x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 => phaseFlow ε m ((-1) ^ k) T (switchValues ε m T x₀ k)

-- The path from `x₀` glued from the explicit flows of the phases (a solution for `T > 0`).
private noncomputable def explicitSolution (ε m T : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  phaseFlow ε m ((-1) ^ ⌊t / T⌋₊) (t - ⌊t / T⌋₊ * T) (switchValues ε m T x₀ ⌊t / T⌋₊)

private lemma explicitSolution_eq (hT : 0 < T) (x₀ : ℝ × ℝ) (k : ℕ) {t : ℝ}
    (h1 : k * T ≤ t) (h2 : t ≤ (k + 1) * T) :
    explicitSolution ε m T x₀ t =
      phaseFlow ε m ((-1) ^ k) (t - k * T) (switchValues ε m T x₀ k) := by
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  rcases h2.lt_or_eq with h2 | h2
  · have hk : ⌊t / T⌋₊ = k := by
      rw [Nat.floor_eq_iff (div_nonneg ht0 hT.le)]
      exact ⟨(le_div_iff₀ hT).2 h1, (div_lt_iff₀ hT).2 h2⟩
    simp only [explicitSolution, hk]
  · have hk : ⌊t / T⌋₊ = k + 1 := by
      rw [h2, mul_div_assoc, div_self hT.ne', mul_one]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
    simp only [explicitSolution, hk, switchValues]
    rw [h2]
    push_cast
    rw [sub_self, phaseFlow_zero]
    congr 1
    ring

private lemma hasDerivAt_phaseFlow_shift (ε m : ℝ) (k : ℕ) (a : ℝ) (y : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => phaseFlow ε m ((-1) ^ k) (t - a) y)
      (field ε m ((-1) ^ k) (phaseFlow ε m ((-1) ^ k) (t - a) y)) t :=
  (hasDerivAt_phaseFlow_field ε m (sq_neg_one_pow k) y (t - a)).comp_sub_const t a

private lemma continuousOn_explicitSolution (hT : 0 < T) (x₀ : ℝ × ℝ) :
    ContinuousOn (explicitSolution ε m T x₀) (Ici 0) := by
  have hpiece : ∀ k : ℕ, ContinuousOn (explicitSolution ε m T x₀) (Icc (k * T) ((k + 1) * T)) := by
    intro k
    refine (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_phaseFlow_shift ε m k (k * T) (switchValues ε m T x₀ k) t).continuousAt)
      |>.continuousOn.congr fun t ht => ?_
    exact explicitSolution_eq hT x₀ k ht.1 ht.2
  have hinit : ∀ n : ℕ, ContinuousOn (explicitSolution ε m T x₀) (Icc 0 (n * T)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hunion : Icc 0 (((n + 1 : ℕ) : ℝ) * T) = Icc 0 (n * T) ∪ Icc (n * T) ((n + 1) * T) := by
        push_cast
        exact (Icc_union_Icc_eq_Icc (by positivity) (by nlinarith)).symm
      rw [hunion]
      exact ih.union_of_isClosed (hpiece n) isClosed_Icc isClosed_Icc
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  have htn : t < n * T := (div_lt_iff₀ hT).1 hn
  have hmem : Icc 0 (n * T) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htn))
  exact ((hinit n) t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem

private lemma isTwoPatchSolution_explicitSolution (hT : 0 < T) (x₀ : ℝ × ℝ) :
    IsTwoPatchSolution (fun t => switchingSignal T t - ε) (fun t => -switchingSignal T t - ε) m
      (explicitSolution ε m T x₀) := by
  refine ⟨continuousOn_explicitSolution hT x₀, fun t ht => ?_⟩
  obtain ⟨hk1, hk2⟩ := floor_bounds hT ht
  set k := ⌊t / T⌋₊
  have hsig : switchingSignal T t = (-1) ^ k := switchingSignal_eq_pow hT k hk1 hk2
  have hd := (hasDerivAt_phaseFlow_shift ε m k (k * T) (switchValues ε m T x₀ k) t).hasDerivWithinAt
    (s := Ici t)
  have heq : explicitSolution ε m T x₀ =ᶠ[𝓝[Ici t] t]
      fun s => phaseFlow ε m ((-1) ^ k) (s - k * T) (switchValues ε m T x₀ k) := by
    filter_upwards [Ico_mem_nhdsGE hk2] with s hs
    exact explicitSolution_eq hT x₀ k (hk1.trans hs.1) hs.2.le
  have hval : explicitSolution ε m T x₀ t =
      phaseFlow ε m ((-1) ^ k) (t - k * T) (switchValues ε m T x₀ k) :=
    explicitSolution_eq hT x₀ k hk1 hk2.le
  have h := hd.congr_of_eventuallyEq heq hval
  rw [← hval] at h
  simp only [hsig]
  exact h

private lemma explicitSolution_zero (hT : 0 < T) (x₀ : ℝ × ℝ) :
    explicitSolution ε m T x₀ 0 = x₀ := by
  rw [explicitSolution_eq hT x₀ 0 (by simp) (by simpa using hT.le)]
  simp [switchValues, phaseFlow_zero]

end Existence

/-! ### Limits of the growth rate -/

-- Along a filter, if `h → ∞` and `f e^{-h} → c / 2` with `c > 0`, then `arsinh f - h → log c`.
private lemma tendsto_arsinh_sub {l : Filter ℝ} {f h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hh : Tendsto h l atTop) (hf : Tendsto (fun x => f x * Real.exp (-h x)) l (𝓝 (c / 2))) :
    Tendsto (fun x => Real.arsinh (f x) - h x) l (𝓝 (Real.log c)) := by
  have hE := Real.tendsto_exp_neg_atTop_nhds_zero.comp hh
  have hsum := hf.add ((hE.pow 2).add (hf.pow 2)).sqrt
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity), add_halves] at hsum
  refine (hsum.log hc.ne').congr fun x => ?_
  have he := Real.exp_pos (-h x)
  rw [Function.comp_apply, show Real.exp (-h x) ^ 2 + (f x * Real.exp (-h x)) ^ 2 =
    (1 + f x ^ 2) * Real.exp (-h x) ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq he.le, ← add_mul, ← Real.exp_arsinh, ← Real.exp_add, Real.log_exp, sub_eq_add_neg]

-- Along a filter on which `T ≥ 0` and `h → ∞`, if `(m / ω) e^{ω T - h} → c` with `c > 0` and
-- `ω = √(1 + m²)`, then `arsinh μ(m, T) - h → log c`.
private lemma tendsto_arsinh_mu_sub {l : Filter ℝ} {m T h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : ∀ᶠ x in l, 0 ≤ T x) (hh : Tendsto h l atTop)
    (hf : Tendsto (fun x => m x / √(1 + m x ^ 2) * Real.exp (√(1 + m x ^ 2) * T x - h x)) l
      (𝓝 c)) :
    Tendsto (fun x => Real.arsinh (mu (m x) (T x)) - h x) l (𝓝 (Real.log c)) := by
  have h0 : Tendsto (fun x => m x / √(1 + m x ^ 2) * Real.exp (-(√(1 + m x ^ 2) * T x) - h x)) l
      (𝓝 0) := by
    refine squeeze_zero_norm' (hT.mono fun x hx => ?_)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, abs_div,
      abs_of_pos (omega_pos _), Function.comp_apply]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans (Real.exp_le_exp.2 ?_)
    · exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith)) (omega_pos _).le
    · linarith [mul_nonneg (omega_pos (m x)).le hx]
  refine tendsto_arsinh_sub hc hh ?_
  have h1 := (hf.sub h0).div_const 2
  rw [sub_zero] at h1
  refine h1.congr fun x => ?_
  rw [mu, Real.sinh_eq, sub_eq_add_neg _ (h x), sub_eq_add_neg _ (h x), Real.exp_add, Real.exp_add]
  ring

private lemma tendsto_growthRate_atTop (ε : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (growthRate ε m) atTop (𝓝 (√(1 + m ^ 2) - (m + ε))) := by
  have hω := omega_pos m
  have h := tendsto_arsinh_mu_sub (m := fun _ => m) (T := id) (div_pos hm hω)
    (eventually_ge_atTop 0) (tendsto_id.const_mul_atTop hω) (by simp)
  have h1 := (h.div_atTop tendsto_id).add_const (√(1 + m ^ 2) - (m + ε))
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [growthRate_eq_arsinh, id, sub_div, mul_div_cancel_right₀ _ hT.ne']
  ring

private lemma hasDerivAt_mu (m T : ℝ) :
    HasDerivAt (fun T => mu m T) (m * Real.cosh (√(1 + m ^ 2) * T)) T := by
  have hω := omega_pos m
  have h := (((hasDerivAt_id' T).const_mul (√(1 + m ^ 2))).sinh.const_mul m).div_const
    (√(1 + m ^ 2))
  change HasDerivAt (fun T => m * Real.sinh (√(1 + m ^ 2) * T) / √(1 + m ^ 2)) _ T
  convert h using 1
  field_simp

private lemma tendsto_growthRate_zero (ε m : ℝ) :
    Tendsto (growthRate ε m) (𝓝[>] 0) (𝓝 (-ε)) := by
  have hF : HasDerivAt (fun T => Real.arsinh (mu m T)) m 0 := by
    convert (hasDerivAt_mu m 0).arsinh using 1
    simp [mu]
  have hslope := hF.tendsto_slope_zero_right
  have h := hslope.sub_const (m + ε)
  rw [show m - (m + ε) = -ε by ring] at h
  refine h.congr fun T => ?_
  rw [growthRate_eq_arsinh]
  simp [mu, div_eq_inv_mul]

private lemma continuous_mu (T : ℝ) : Continuous fun m => mu m T := by
  unfold mu
  refine Continuous.div (by fun_prop) (by fun_prop) fun m => (omega_pos m).ne'

private lemma tendsto_growthRate_dispersal_zero (ε T : ℝ) :
    Tendsto (fun m => growthRate ε m T) (𝓝[>] 0) (𝓝 (-ε)) := by
  have hcont : Continuous fun m => Real.arsinh (mu m T) / T - (m + ε) :=
    ((Real.continuous_arsinh.comp (continuous_mu T)).div_const T).sub
      (continuous_id.add continuous_const)
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mu, zero_mul, zero_div, Real.arsinh_zero, zero_add, zero_sub] at h
  refine h.congr fun m => ?_
  rw [growthRate_eq_arsinh]
  rfl

private lemma tendsto_div_omega_atTop : Tendsto (fun m : ℝ => m / √(1 + m ^ 2)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun m : ℝ => 1 + m ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto (fun m : ℝ => 1 - 1 / (1 + m ^ 2)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop hsq)
    rwa [sub_zero] at this
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m hm
  have hω := omega_pos m
  have hω2 := omega_sq m
  have heq : 1 - 1 / (1 + m ^ 2) = (m / √(1 + m ^ 2)) ^ 2 := by
    rw [div_pow, hω2]
    field_simp
    ring
  simp only [Function.comp_apply, heq]
  exact Real.sqrt_sq (by positivity)

private lemma tendsto_omega_add_atTop : Tendsto (fun m : ℝ => √(1 + m ^ 2) + m) atTop atTop :=
  tendsto_atTop_mono (fun m => by simp only [id]; linarith [Real.sqrt_nonneg (1 + m ^ 2)])
    tendsto_id

private lemma tendsto_omega_sub_atTop : Tendsto (fun m : ℝ => √(1 + m ^ 2) - m) atTop (𝓝 0) := by
  have := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop
    tendsto_omega_add_atTop
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m hm
  have hω := omega_pos m
  have hω2 := omega_sq m
  rw [div_eq_iff (by positivity)]
  linear_combination -hω2

private lemma tendsto_growthRate_dispersal_atTop (ε : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun m => growthRate ε m T) atTop (𝓝 (-ε)) := by
  have he1 : Tendsto (fun m : ℝ => Real.exp ((√(1 + m ^ 2) - m) * T)) atTop (𝓝 1) := by
    have h0 := (tendsto_omega_sub_atTop.mul_const T).rexp
    rwa [zero_mul, Real.exp_zero] at h0
  have hlim := tendsto_arsinh_mu_sub (m := id) (T := fun _ => T) one_pos
    (Eventually.of_forall fun _ => hT.le) (tendsto_id.atTop_mul_const hT)
    (by simpa [sub_mul] using tendsto_div_omega_atTop.mul he1)
  rw [Real.log_one] at hlim
  have h := (hlim.div_const T).sub_const ε
  rw [zero_div, zero_sub] at h
  refine h.congr fun m => ?_
  rw [growthRate_eq_arsinh, id, sub_div, mul_div_cancel_right₀ _ hT.ne']
  ring

/-! ### The threshold in the period -/

-- `F(T) = arsinh μ(m, T) - (m + ε) T`, which is `T Δ(ε, m, T)`.
private noncomputable def scaledRate (ε m T : ℝ) : ℝ := Real.arsinh (mu m T) - (m + ε) * T

private lemma growthRate_eq_scaledRate_div (ε m : ℝ) {T : ℝ} (hT : T ≠ 0) :
    growthRate ε m T = scaledRate ε m T / T := by
  rw [growthRate_eq_arsinh, scaledRate]
  field_simp

private lemma scaledRate_zero (ε m : ℝ) : scaledRate ε m 0 = 0 := by
  simp [scaledRate, mu]

-- The derivative of `F` is `slope m T - (m + ε)`.
private noncomputable def slope (m T : ℝ) : ℝ :=
  m * Real.cosh (√(1 + m ^ 2) * T) / √(1 + mu m T ^ 2)

private lemma hasDerivAt_scaledRate (ε m T : ℝ) :
    HasDerivAt (scaledRate ε m) (slope m T - (m + ε)) T := by
  have h := ((hasDerivAt_mu m T).arsinh).sub ((hasDerivAt_id' T).const_mul (m + ε))
  have hf : scaledRate ε m = fun T => Real.arsinh (mu m T) - (m + ε) * T := rfl
  rw [hf]
  convert h using 1
  rw [slope, smul_eq_mul, mul_one]
  ring

private lemma continuous_scaledRate (ε m : ℝ) : Continuous (scaledRate ε m) :=
  continuous_iff_continuousAt.2 fun T => (hasDerivAt_scaledRate ε m T).continuousAt

private lemma slope_eq (m T : ℝ) :
    slope m T = √(1 + m ^ 2) * ((m * Real.cosh (√(1 + m ^ 2) * T)) /
      √(1 + (m * Real.cosh (√(1 + m ^ 2) * T)) ^ 2)) := by
  have hω := omega_pos m
  have hω2 := omega_sq m
  have hch := Real.cosh_sq (√(1 + m ^ 2) * T)
  have h1 : 1 + mu m T ^ 2 =
      (1 + (m * Real.cosh (√(1 + m ^ 2) * T)) ^ 2) / √(1 + m ^ 2) ^ 2 := by
    rw [mu, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-m ^ 2) * hch + hω2
  rw [slope, h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hω.le]
  field_simp

private lemma div_sqrt_strictMonoOn : StrictMonoOn (fun y : ℝ => y / √(1 + y ^ 2)) (Ici 0) := by
  intro y hy z hz hyz
  simp only [mem_Ici] at hy hz
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (y * √(1 + z ^ 2)) ^ 2 < (z * √(1 + y ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1

private lemma slope_strictMonoOn {m : ℝ} (hm : 0 < m) : StrictMonoOn (slope m) (Ici 0) := by
  have hω := omega_pos m
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [slope_eq, slope_eq]
  refine mul_lt_mul_of_pos_left ?_ hω
  have hc : Real.cosh (√(1 + m ^ 2) * a) < Real.cosh (√(1 + m ^ 2) * b) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_lt_mul_of_pos_left hab hω
  exact div_sqrt_strictMonoOn (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    (mul_lt_mul_of_pos_left hc hm)

private lemma strictConvexOn_scaledRate (ε : ℝ) {m : ℝ} (hm : 0 < m) :
    StrictConvexOn ℝ (Ici 0) (scaledRate ε m) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (continuous_scaledRate ε m).continuousOn
  rw [interior_Ici]
  intro a ha b hb hab
  rw [(hasDerivAt_scaledRate ε m a).deriv, (hasDerivAt_scaledRate ε m b).deriv]
  have := slope_strictMonoOn hm (mem_Ici.2 (le_of_lt ha)) (mem_Ici.2 (le_of_lt hb)) hab
  linarith

-- For `m > 0`, the growth rate `Δ(ε, m, T) = F(T) / T` strictly increases on `T > 0`.
private lemma growthRate_strictMonoOn (ε : ℝ) {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (growthRate ε m) (Ioi 0) := by
  intro S hS T hT hST
  have h := (strictConvexOn_scaledRate ε hm).secant_strict_mono (mem_Ici.2 le_rfl)
    (mem_Ici.2 (le_of_lt hS)) (mem_Ici.2 (le_of_lt hT)) (ne_of_gt hS) (ne_of_gt hT) hST
  simpa only [scaledRate_zero, sub_zero, ← growthRate_eq_scaledRate_div ε m (ne_of_gt hS),
    ← growthRate_eq_scaledRate_div ε m (ne_of_gt hT)] using h

-- For `0 < ε < 1`, a period below which there is no inflation, for every `m > 0`.
private noncomputable def periodBound (ε : ℝ) : ℝ :=
  Real.log (1 + ε / ((1 - ε ^ 2) / (2 * ε))) / √(1 + ((1 - ε ^ 2) / (2 * ε)) ^ 2)

private lemma periodBound_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 < periodBound ε := by
  have hmo : 0 < (1 - ε ^ 2) / (2 * ε) := div_pos (by nlinarith) (by positivity)
  unfold periodBound
  exact div_pos (Real.log_pos (by linarith [div_pos hε hmo])) (omega_pos _)

private lemma slope_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {m : ℝ} (hm : 0 < m) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ < periodBound ε) : slope m ξ < m + ε := by
  set mo := (1 - ε ^ 2) / (2 * ε) with hmo_def
  have hmo : 0 < mo := div_pos (by nlinarith) (by positivity)
  have hω := omega_pos m
  have hω2 := omega_sq m
  set ω := √(1 + m ^ 2) with hω_def
  set c := Real.cosh (ω * ξ) with hc_def
  have hc1 : 1 ≤ c := Real.one_le_cosh _
  rw [slope_eq, ← hω_def, ← hc_def, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hrhs : 0 < (m + ε) * √(1 + (m * c) ^ 2) := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 hrhs.le ?_
  rw [show (ω * (m * c)) ^ 2 = ω ^ 2 * (m * c) ^ 2 by ring,
    show ((m + ε) * √(1 + (m * c) ^ 2)) ^ 2 = (m + ε) ^ 2 * (1 + (m * c) ^ 2) by
      rw [mul_pow, Real.sq_sqrt (by positivity)], hω2]
  have hmc : m * c < m + ε ∨ mo ≤ m := by
    by_cases hm' : mo ≤ m
    · exact Or.inr hm'
    · left
      rw [not_le] at hm'
      have hωo : ω ≤ √(1 + mo ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hcexp : c ≤ Real.exp (√(1 + mo ^ 2) * ξ) := by
        calc c ≤ Real.cosh (√(1 + mo ^ 2) * ξ) := by
              rw [hc_def, Real.cosh_le_cosh, abs_of_nonneg (by positivity),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ √(1 + mo ^ 2) * ξ)]
              exact mul_le_mul_of_nonneg_right hωo hξ
          _ ≤ Real.exp (√(1 + mo ^ 2) * ξ) := by
              rw [Real.cosh_eq]
              have : Real.exp (-(√(1 + mo ^ 2) * ξ)) ≤ Real.exp (√(1 + mo ^ 2) * ξ) :=
                Real.exp_le_exp.2 (by nlinarith [Real.sqrt_nonneg (1 + mo ^ 2)])
              linarith
      have hexp : Real.exp (√(1 + mo ^ 2) * ξ) < 1 + ε / mo := by
        have h := (lt_div_iff₀ (omega_pos mo)).1 hξ'
        rw [mul_comm] at h
        calc Real.exp (√(1 + mo ^ 2) * ξ) < Real.exp (Real.log (1 + ε / mo)) :=
              Real.exp_lt_exp.2 h
          _ = 1 + ε / mo := Real.exp_log (by positivity)
      have hεm : ε / mo < ε / m := div_lt_div_of_pos_left hε hm hm'
      have : c < 1 + ε / m := by linarith
      calc m * c < m * (1 + ε / m) := mul_lt_mul_of_pos_left this hm
        _ = m + ε := by field_simp
  rcases hmc with hmc | hmo'
  · have h1 : (m * c) ^ 2 < (m + ε) ^ 2 := by
      have : 0 ≤ m * c := by positivity
      nlinarith
    have h2 : m ^ 2 * (m * c) ^ 2 ≤ (m + ε) ^ 2 * (m * c) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    nlinarith
  · have h1 : 1 + m ^ 2 ≤ (m + ε) ^ 2 := by
      have : 1 - ε ^ 2 ≤ 2 * ε * m := by
        rw [hmo_def, div_le_iff₀ (by positivity)] at hmo'
        linarith
      nlinarith
    have h2 : 0 < (m * c) ^ 2 := by positivity
    nlinarith

private lemma growthRate_neg_of_lt_periodBound {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hT0 : T < periodBound ε) : growthRate ε m T < 0 := by
  have hanti : StrictAntiOn (scaledRate ε m) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 T) (continuous_scaledRate ε m).continuousOn
    rw [interior_Icc]
    intro ξ hξ
    rw [(hasDerivAt_scaledRate ε m ξ).deriv]
    linarith [slope_lt hε hε1 hm hξ.1.le (hξ.2.trans hT0)]
  have h := hanti (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT
  rw [scaledRate_zero] at h
  rw [growthRate_eq_scaledRate_div ε m hT.ne']
  exact div_neg_of_neg_of_pos h hT

private lemma exists_threshold {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {m : ℝ} (hm : 0 < m)
    (hmo : m < (1 - ε ^ 2) / (2 * ε)) :
    ∃ Tstar, periodBound ε ≤ Tstar ∧ (∀ T, 0 < T → T < Tstar → growthRate ε m T < 0) ∧
      ∀ T, Tstar < T → 0 < growthRate ε m T := by
  have hT0 := periodBound_pos hε hε1
  set T₀ := periodBound ε with hT₀_def
  have hlimpos : 0 < √(1 + m ^ 2) - (m + ε) := by
    have h1 : (m + ε) ^ 2 < 1 + m ^ 2 := by
      rw [lt_div_iff₀ (by positivity)] at hmo
      nlinarith
    have h2 : m + ε < √(1 + m ^ 2) := by
      rw [show m + ε = √((m + ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  obtain ⟨T₂, hT₂, hT₂pos⟩ := ((tendsto_growthRate_atTop ε hm).eventually
    (lt_mem_nhds hlimpos)).and (eventually_gt_atTop 0) |>.exists
  have hmono := growthRate_strictMonoOn ε hm
  have hT₁ : 0 < T₀ / 2 := by positivity
  have hneg := growthRate_neg_of_lt_periodBound hε hε1 hm hT₁ (half_lt_self hT0)
  have hcont : ContinuousOn (growthRate ε m) (Icc (T₀ / 2) T₂) :=
    ((continuous_scaledRate ε m).continuousOn.div continuousOn_id
      fun T (hT : T ∈ Icc (T₀ / 2) T₂) => (hT₁.trans_le hT.1).ne').congr
      fun T hT => growthRate_eq_scaledRate_div ε m (hT₁.trans_le hT.1).ne'
  obtain ⟨Tstar, hTstar, hzero⟩ := intermediate_value_Icc
    ((hmono.lt_iff_lt hT₁ hT₂pos).1 (hneg.trans hT₂)).le hcont ⟨hneg.le, hT₂.le⟩
  have hTstar_pos : 0 < Tstar := hT₁.trans_le hTstar.1
  exact ⟨Tstar, not_lt.1 fun hlt =>
      (growthRate_neg_of_lt_periodBound hε hε1 hm hTstar_pos hlt).ne hzero,
    fun T hT hTT => hzero ▸ hmono hT hTstar_pos hTT,
    fun T hTT => hzero ▸ hmono hTstar_pos (hTstar_pos.trans hTT) hTT⟩

/-! ### The exponentially small dispersal threshold -/

private lemma sqrt_one_add_sq_le {m : ℝ} (hm : 0 ≤ m) : √(1 + m ^ 2) ≤ 1 + m :=
  (Real.sqrt_le_left (by positivity)).2 (by nlinarith)

private lemma mu_le_mu {m M T : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) (hT : 0 ≤ T) : mu m T ≤ mu M T := by
  have hω : √(1 + m ^ 2) ≤ √(1 + M ^ 2) := Real.sqrt_le_sqrt (by gcongr)
  have hdiv := div_sqrt_strictMonoOn.monotoneOn hm (hm.trans hmM) hmM
  rw [mu, mu, mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul hdiv (Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_right hω hT))
    (Real.sinh_nonneg_iff.2 (by positivity)) (div_nonneg (hm.trans hmM) (omega_pos M).le)

private lemma tendsto_mul_exp_mul (c : ℝ) {ε : ℝ} (hε1 : ε < 1) :
    Tendsto (fun T => c * Real.exp (-((1 - ε) * T)) * T) atTop (𝓝 0) := by
  have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 - ε) (sub_pos.2 hε1)).const_mul c
  rw [mul_zero] at this
  refine this.congr fun T => ?_
  rw [Real.rpow_one, neg_mul]
  ring

-- For `0 < ε < 1` and `c > 0`, along `m = c e^{-(1 - ε) T}`, `arsinh μ(m, T) - ε T → log c` as
-- `T → ∞`.
private lemma tendsto_arsinh_mu_exp_sub {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T => Real.arsinh (mu (c * Real.exp (-((1 - ε) * T))) T) - ε * T) atTop
      (𝓝 (Real.log c)) := by
  refine tendsto_arsinh_mu_sub hc (eventually_ge_atTop 0) (tendsto_id.const_mul_atTop hε) ?_
  set M : ℝ → ℝ := fun T => c * Real.exp (-((1 - ε) * T)) with hM_def
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hε1))).const_mul c
  have hω : Tendsto (fun T => √(1 + M T ^ 2)) atTop (𝓝 1) := by
    simpa using ((hM.pow 2).const_add 1).sqrt
  -- `(√(1 + M²) - 1) T → 0`
  have hω1 : Tendsto (fun T => (√(1 + M T ^ 2) - 1) * T) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_mul_exp_mul c hε1) <;>
      filter_upwards [eventually_ge_atTop 0] with T hT
    · exact mul_nonneg (sub_nonneg.2 (one_le_omega _)) hT
    · have hMT : 0 ≤ M T := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith [sqrt_one_add_sq_le hMT]) hT
  have h := (hω1.rexp.const_mul c).div hω one_ne_zero
  rw [Real.exp_zero, mul_one, div_one] at h
  refine h.congr fun T => ?_
  rw [Pi.div_apply, hM_def, div_mul_eq_mul_div, mul_assoc c, ← Real.exp_add]
  ring_nf

private lemma eventually_growthRate_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, 0 < growthRate ε ((1 + δ) * Real.exp (-((1 - ε) * T))) T := by
  have h := (tendsto_arsinh_mu_exp_sub hε hε1 (by positivity : 0 < 1 + δ)).sub
    (tendsto_mul_exp_mul (1 + δ) hε1)
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (Real.log_pos (by linarith))),
    eventually_gt_atTop 0] with T hT hT0
  rw [growthRate_eq_arsinh, sub_pos, lt_div_iff₀ hT0]
  linarith

private lemma eventually_growthRate_neg {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∀ᶠ T in atTop, ∀ m, 0 < m → m ≤ (1 - δ) * Real.exp (-((1 - ε) * T)) →
      growthRate ε m T < 0 := by
  filter_upwards [(tendsto_arsinh_mu_exp_sub hε hε1 (sub_pos.2 hδ1)).eventually
    (gt_mem_nhds (Real.log_neg (sub_pos.2 hδ1) (by linarith))),
    eventually_gt_atTop 0] with T hT hT0 m hm hmM
  have h := Real.arsinh_le_arsinh.2 (mu_le_mu hm.le hmM hT0.le)
  rw [growthRate_eq_arsinh, sub_neg, div_lt_iff₀ hT0]
  linarith [mul_pos hm hT0]

private lemma isEquivalent_dispersalInflationThreshold {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Asymptotics.IsEquivalent atTop (dispersalInflationThreshold ε)
      (fun T => Real.exp (-((1 - ε) * T))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hupper : ∀ δ, 0 < δ → ∀ᶠ T in atTop,
      dispersalInflationThreshold ε T ≤ (1 + δ) * Real.exp (-((1 - ε) * T)) := by
    intro δ hδ
    filter_upwards [eventually_growthRate_pos hε hε1 hδ] with T hT
    exact csInf_le ⟨0, fun m hm => hm.1.le⟩ ⟨by positivity, hT⟩
  have hlower : ∀ δ, 0 < δ → δ < 1 → ∀ᶠ T in atTop,
      (1 - δ) * Real.exp (-((1 - ε) * T)) ≤ dispersalInflationThreshold ε T := by
    intro δ hδ hδ1
    filter_upwards [eventually_growthRate_pos hε hε1 (zero_lt_one : (0 : ℝ) < 1),
      eventually_growthRate_neg hε hε1 hδ hδ1] with T hpos hneg
    refine le_csInf ⟨_, ⟨by positivity, hpos⟩⟩ fun m hm => ?_
    by_contra hlt
    rw [not_le] at hlt
    exact lt_asymm (hneg m hm.1 hlt.le) hm.2
  rw [tendsto_order]
  constructor
  · intro a ha
    set δ := min (1 / 2) ((1 - a) / 2) with hδ_def
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have haδ : a < 1 - δ := by
      have := min_le_right (1 / 2 : ℝ) ((1 - a) / 2)
      linarith
    filter_upwards [hlower δ hδ hδ1] with T hT
    rw [Pi.div_apply, lt_div_iff₀ (Real.exp_pos _)]
    calc a * Real.exp (-((1 - ε) * T)) < (1 - δ) * Real.exp (-((1 - ε) * T)) :=
          mul_lt_mul_of_pos_right haδ (Real.exp_pos _)
      _ ≤ _ := hT
  · intro b hb
    set δ := (b - 1) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    filter_upwards [hupper δ hδ] with T hT
    rw [Pi.div_apply, div_lt_iff₀ (Real.exp_pos _)]
    calc dispersalInflationThreshold ε T ≤ (1 + δ) * Real.exp (-((1 - ε) * T)) := hT
      _ < b * Real.exp (-((1 - ε) * T)) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)

/-- **Growth rate and inflation thresholds of the periodic two-patch model.** Let `0 < ε < 1`.
For `T > 0`, let `u` be the switching signal of half-period `T` (`switchingSignal`), and consider
the two-patch model with growth rates `u(t) - ε` and `-u(t) - ε` and dispersal rate `m`
(`IsTwoPatchSolution`). Let `Δ(ε, m, T)` be the closed form `growthRate`.

1. For `m ≥ 0` and `T > 0`, every initial value `x₀ ∈ ℝ²` has a solution, and every solution
   with `x₁(0) > 0` and `x₂(0) > 0` has `(1/t) log x₁(t) → Δ(ε, m, T)` and
   `(1/t) log x₂(t) → Δ(ε, m, T)` as `t → ∞`. Moreover `Δ(ε, 0, T) = -ε` for `T > 0`.
2. `Δ(ε, m, T) → √(1 + m²) - (m + ε)` as `T → ∞`, for `m > 0`; `Δ(ε, m, T) → -ε` as
   `T → 0⁺`, for `m ≥ 0`; and for `T > 0`, `Δ(ε, m, T) → -ε` as `m → 0⁺` and as `m → ∞`, so
   there are `m₁ > 0` and `m₂` with `Δ(ε, m, T) < 0` for `0 < m < m₁` and for `m > m₂`.
3. There is `T₀ > 0` with `Δ(ε, m, T) < 0` for all `m > 0` and `0 < T < T₀`; and for
   `0 < m < (1 - ε²) / (2ε)` there is `T* ≥ T₀` with `Δ(ε, m, T) < 0` for `0 < T < T*` and
   `Δ(ε, m, T) > 0` for `T > T*`.
4. The inflation threshold `m*(ε, T)` in the dispersal rate (`dispersalInflationThreshold`),
   the infimum of the `m > 0` with `Δ(ε, m, T) > 0`, satisfies `m*(ε, T) ∼ exp (-(1 - ε) T)` as
   `T → ∞`.

Benaïm, Lobry, Sari and Strickler define `Δ(ε, m, T)` as a time average along the periodic
solution of their equation (17), show that it is the limit of `(1/(2t)) log (x₁(t) x₂(t))`
(their Proposition 2.4), and prove the closed form as their Proposition 2.7.

Source: Benaïm, Lobry, Sari and Strickler (2023), Propositions 2.4, 2.6, 2.7, 2.8, 2.9 and
2.10, and Appendices D–G. -/
theorem growthRate_and_inflation_thresholds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∀ m T, 0 ≤ m → 0 < T →
      (∀ x₀ : ℝ × ℝ, ∃ x, IsTwoPatchSolution (fun t => switchingSignal T t - ε)
        (fun t => -switchingSignal T t - ε) m x ∧ x 0 = x₀) ∧
      ∀ x, IsTwoPatchSolution (fun t => switchingSignal T t - ε)
          (fun t => -switchingSignal T t - ε) m x → 0 < (x 0).1 → 0 < (x 0).2 →
        Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (growthRate ε m T)) ∧
          Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (growthRate ε m T))) ∧
    (∀ T, 0 < T → growthRate ε 0 T = -ε) ∧
    (∀ m, 0 < m → Tendsto (growthRate ε m) atTop (𝓝 (√(1 + m ^ 2) - (m + ε)))) ∧
    (∀ m, 0 ≤ m → Tendsto (growthRate ε m) (𝓝[>] 0) (𝓝 (-ε))) ∧
    (∀ T, 0 < T → Tendsto (fun m => growthRate ε m T) (𝓝[>] 0) (𝓝 (-ε))) ∧
    (∀ T, 0 < T → Tendsto (fun m => growthRate ε m T) atTop (𝓝 (-ε))) ∧
    (∀ T, 0 < T → ∃ m₁ m₂, 0 < m₁ ∧
      ∀ m, 0 < m → (m < m₁ ∨ m₂ < m) → growthRate ε m T < 0) ∧
    (∃ T₀, 0 < T₀ ∧ (∀ m T, 0 < m → 0 < T → T < T₀ → growthRate ε m T < 0) ∧
      ∀ m, 0 < m → m < (1 - ε ^ 2) / (2 * ε) → ∃ Tstar, T₀ ≤ Tstar ∧
        (∀ T, 0 < T → T < Tstar → growthRate ε m T < 0) ∧
        ∀ T, Tstar < T → 0 < growthRate ε m T) ∧
    Asymptotics.IsEquivalent atTop (dispersalInflationThreshold ε)
      (fun T => Real.exp (-((1 - ε) * T))) := by
  refine ⟨fun m T hm hT => ⟨fun x₀ => ⟨explicitSolution ε m T x₀,
      isTwoPatchSolution_explicitSolution hT x₀, explicitSolution_zero hT x₀⟩,
      fun x hx h1 h2 => tendsto_log_solution hm hT hx h1 h2⟩,
    fun T _ => ?_, fun m hm => tendsto_growthRate_atTop ε hm,
    fun m _ => tendsto_growthRate_zero ε m, fun T _ => tendsto_growthRate_dispersal_zero ε T,
    fun T hT => tendsto_growthRate_dispersal_atTop ε hT, fun T hT => ?_,
    ⟨periodBound ε, periodBound_pos hε hε1,
      fun m T hm hT hT0 => growthRate_neg_of_lt_periodBound hε hε1 hm hT hT0,
      fun m hm hmo => exists_threshold hε hε1 hm hmo⟩,
    isEquivalent_dispersalInflationThreshold hε hε1⟩
  · rw [growthRate_eq_arsinh]
    simp [mu]
  · have hneg : -ε < 0 := by linarith
    obtain ⟨m₁, hm₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((tendsto_growthRate_dispersal_zero ε T).eventually (gt_mem_nhds hneg))
    obtain ⟨m₂, hm₂⟩ := eventually_atTop.1
      ((tendsto_growthRate_dispersal_atTop ε hT).eventually (gt_mem_nhds hneg))
    refine ⟨m₁, m₂, hm₁, fun m hm hm' => ?_⟩
    rcases hm' with h | h
    · exact hsub ⟨hm, h⟩
    · exact hm₂ m h.le

end Domains.Biology.Ecology.TwoPatchPeriodicInflation
