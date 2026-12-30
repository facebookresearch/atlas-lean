/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Founder mutations in the two-type tumour model: power-law site frequency spectrum

Type-0 tumour cells divide at rate `a₀ = 1` and die at rate `b₀`, with net growth rate
`λ₀ = a₀ - b₀ > 0`; each type-0 cell mutates to type 1 at rate `u₁`; type-1 cells divide at rate
`a₁ = 1` and die at rate `b₁ = 1 - λ₁`, with `λ₀ < λ₁ ≤ 1`. The type-0 population is idealised as
`Z₀*(t) = V₀ e^{λ₀ t}` for all real `t`, for a fixed value `V₀ > 0`, and `α = λ₀ / λ₁`. Lean
writes the rates `λ₀`, `λ₁` as `l₀`, `l₁`, since `λ` is a keyword.

## The model on one probability space

The type-1 mutations occur at the points of a Poisson process on `ℝ` with intensity
`u₁ V₀ e^{λ₀ s} ds`. With i.i.d. rate-one exponential interarrival times `e` (`arrivalLaw`) and
arrival times `Γ_{i+1} = e 0 + ⋯ + e i` (`ProbabilityTheory.PoissonProcess.arrivalTime`), they
are encoded as `s_i = λ₀⁻¹ log (λ₀ Γ_{i+1} / (u₁ V₀))` (`mutationTime`), the image of the
arrival times under a map that carries Lebesgue measure on `(0, ∞)` to that intensity. Family
`i` is the birth–death process of `Domains.Biology.CancerGenomics.BirthDeathTumourTree` with one
founder, birth rate `1` and death rate `1 - λ₁`, started at time `s_i` and driven by its own noise
(`typeOneSize`, `twoTypeLaw`).

The points of the limit in Theorem 1 of the source, a Poisson process on `(0, ∞)` with
`ρ̄(x, ∞) = C x^{-α}`, are encoded the same way as `ξ_j = (Γ_{j+1} / C)^{-1/α}`
(`founderPoint`), the image of the arrival times under `y ↦ (y / C)^{-1/α}`, which carries
Lebesgue measure on `(0, ∞)` to the measure with tail `C x^{-α}`.

## Main definitions

* `medianSuccessTime`: `s_{1/2} = λ₀⁻¹ log (λ₀² / (u₁ λ₁))` (Eq. (3)).
* `familyTail`, `founderTailConst`: `u₁ V₀ Γ(α) (λ₁ x)^{-α}` and `c_α = α λ₀ λ₁^{-α} Γ(α)`.
* `founderPoint`, `founderSum`, `founderCount`: the points `ξ_j`, their sum, and the number of
  points at least `f` times the sum.
* `founderSFS`: `SFS_{1A}(f) = sin (π α) / (π α) · (1 / f - 1)^α` (Eq. (4)).
* `arrivalLaw`, `mutationTime`, `typeOneSize`, `twoTypeLaw`: the random two-type model.
* `expPopulation`, `frequencyTime`, `neutralSFS`: a deterministic population `V e^{λ (s - s₀)}`,
  the time at which it reaches `1 / f`, and the count of neutral mutations of frequency at least
  `f` when a mutation arising at time `s` has frequency `1 / N(s)`.

## Main results

* `integral_familyTail`: integrating the rate `u₁ λ₁ V₀ e^{λ₀ s}` of surviving type-1 families
  against the tail `exp (-λ₁ x e^{λ₁ s})` of their scaled limits gives `familyTail`.
* `familyTail_shift`: shifting time by `s_{1/2}` turns `familyTail` into `c_α V₀ x^{-α}`, free of
  `u₁` (the display after Theorem 1).
* `founderCount_scale`: the founder count does not depend on the scale `C`.
* `integral_founderSFS`, `founderSFS_half`: `SFS_{1A}(f)` is the integral of
  `sin (π α) / π · x^{-α-1} (1 - x)^{α-1}` over `[f, 1]`, and equals `(2 / π) (1 / f - 1)^{1/2}`
  at `α = 1 / 2`.
* `neutralSFS_eq`, `neutralSFS_eq_of_lt`: the `1 / f` law `ν / (λ f)` of Eq. (8) and the proof of
  Theorem 2, once `t` is past the frequency time.
* `neutralSFS_birth`, `birthMutations_eq`: Theorem 3, `M(t_f) = μ / f` (Eq. (7)), and the count
  `μ (e^{λ t} - 1)` from one cell at time `0`.

Theorem 1 is stated in `WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted`.
For the expected founder count (Eq. (4)), see
`Domains.Biology.CancerGenomics.FounderMutationSFSLintegralFounderCount`.

## References

* H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective*, PLoS Comput. Biol. 17 (2021) e1008701,
  <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140: Limit theorems (Eqs. (2),
  (3), Theorem 1), Site frequency spectrum (Theorem 2, Eq. (4)), Methods (Theorem 3, Eqs. (7),
  (8), proof of Theorem 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter

namespace Domains.Biology.CancerGenomics.FounderMutationSFS

open Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-! ### Constants of Theorem 1 -/

/-- **Founding time `s_{1/2}` of Eq. (3).** For growth rates `l₀`, `l₁` and mutation rate `u₁`,
`medianSuccessTime l₀ l₁ u₁ = l₀⁻¹ log (l₀² / (u₁ l₁))`, Eq. (3) with `a₀ = a₁ = 1`; Mathlib's
`log` has `log 0 = 0` and `log (-x) = log x`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems, Eq. (3). -/
noncomputable def medianSuccessTime (l₀ l₁ u₁ : ℝ) : ℝ :=
  l₀⁻¹ * Real.log (l₀ ^ 2 / (u₁ * l₁))

/-- **Tail of the type-1 family intensity.** `familyTail l₀ l₁ u₁ V₀ x = u₁ V₀ Γ(α) (l₁ x)^{-α}`
with `α = l₀ / l₁`, Mathlib's Gamma function and Mathlib's real power.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems
(Theorem 1, the measure `ρ`). -/
noncomputable def familyTail (l₀ l₁ u₁ V₀ x : ℝ) : ℝ :=
  u₁ * V₀ * Gamma (l₀ / l₁) * (l₁ * x) ^ (-(l₀ / l₁))

/-- **Founder tail constant `c_α`.** `founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)` with
`α = l₀ / l₁`, Mathlib's Gamma function and Mathlib's real power.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems, display
after Theorem 1. -/
noncomputable def founderTailConst (l₀ l₁ : ℝ) : ℝ :=
  l₀ / l₁ * l₀ * l₁ ^ (-(l₀ / l₁)) * Gamma (l₀ / l₁)

/-- **Intensity of the type-1 family limits.** Let `0 < l₀`, `0 < l₁` and `0 < x`, and let `u₁`
and `V₀` be real numbers. Then
`∫_ℝ u₁ l₁ V₀ e^{l₀ s} exp (-l₁ x e^{l₁ s}) ds = u₁ V₀ Γ(α) (l₁ x)^{-α}` with `α = l₀ / l₁`
(`familyTail`). With `a₁ = 1`, a type-1 family founded at time `s` survives with probability
`l₁` and its size, scaled by `e^{-l₁ t}`, tends to `W e^{-l₁ s}` with `W` exponential of rate
`l₁`, whose tail at `x` is the second exponential factor.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems
(Theorem 1). -/
theorem integral_familyTail {l₀ l₁ x : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hx : 0 < x)
    (u₁ V₀ : ℝ) :
    ∫ s, u₁ * l₁ * V₀ * exp (l₀ * s) * exp (-(l₁ * x * exp (l₁ * s))) =
      familyTail l₀ l₁ u₁ V₀ x := by
  have hd : ∀ s ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun s => exp (l₁ * s)) (exp (l₁ * s) * l₁) univ s := by
    intro s _
    have h := ((hasDerivAt_id s).const_mul l₁).exp
    simp only [id_eq, mul_one] at h
    exact h.hasDerivWithinAt
  have hrange : (fun s : ℝ => exp (l₁ * s)) '' univ = Ioi 0 := by
    ext y
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨s, rfl⟩
      exact exp_pos _
    · intro hy
      refine ⟨Real.log y / l₁, ?_⟩
      have : l₁ * (Real.log y / l₁) = Real.log y := by field_simp
      rw [this, exp_log hy]
  have key := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    (Real.exp_injective.comp (mul_right_injective₀ hl₁.ne')).injOn
    (fun y => u₁ * V₀ * (y ^ (l₀ / l₁ - 1) * exp (-(l₁ * x * y))))
  rw [hrange, Measure.restrict_univ] at key
  have hpt : ∀ s : ℝ, u₁ * l₁ * V₀ * exp (l₀ * s) * exp (-(l₁ * x * exp (l₁ * s))) =
      |exp (l₁ * s) * l₁| • (u₁ * V₀ * ((exp (l₁ * s)) ^ (l₀ / l₁ - 1) *
        exp (-(l₁ * x * exp (l₁ * s))))) := by
    intro s
    rw [abs_of_pos (mul_pos (exp_pos _) hl₁), smul_eq_mul, ← Real.exp_mul]
    have h : exp (l₁ * s) * exp (l₁ * s * (l₀ / l₁ - 1)) = exp (l₀ * s) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [← h]
    ring
  calc ∫ s, u₁ * l₁ * V₀ * exp (l₀ * s) * exp (-(l₁ * x * exp (l₁ * s)))
      = ∫ s, |exp (l₁ * s) * l₁| • (u₁ * V₀ * ((exp (l₁ * s)) ^ (l₀ / l₁ - 1) *
          exp (-(l₁ * x * exp (l₁ * s))))) := integral_congr_ae (ae_of_all _ hpt)
    _ = ∫ y in Ioi 0, u₁ * V₀ * (y ^ (l₀ / l₁ - 1) * exp (-(l₁ * x * y))) := key.symm
    _ = u₁ * V₀ * ((1 / (l₁ * x)) ^ (l₀ / l₁) * Gamma (l₀ / l₁)) := by
        rw [integral_const_mul,
          integral_rpow_mul_exp_neg_mul_Ioi (div_pos hl₀ hl₁) (mul_pos hl₁ hx)]
    _ = familyTail l₀ l₁ u₁ V₀ x := by
        rw [familyTail, one_div, Real.inv_rpow (mul_pos hl₁ hx).le,
          ← Real.rpow_neg (mul_pos hl₁ hx).le]
        ring

/-- **Shifting by the founding time removes the mutation rate.** Let `0 < l₀`, `0 < l₁`,
`0 < u₁` and `0 < x`, let `V₀` be real, and let `s_{1/2} = medianSuccessTime l₀ l₁ u₁`. Then
`familyTail l₀ l₁ u₁ V₀ (e^{-l₁ s_{1/2}} x) = c_α V₀ x^{-α}` with `α = l₀ / l₁` and
`c_α = founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)`, which does not involve `u₁`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems,
Theorem 1 and the display after it. -/
theorem familyTail_shift {l₀ l₁ u₁ x : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hu₁ : 0 < u₁)
    (hx : 0 < x) (V₀ : ℝ) :
    familyTail l₀ l₁ u₁ V₀ (exp (-(l₁ * medianSuccessTime l₀ l₁ u₁)) * x) =
      founderTailConst l₀ l₁ * V₀ * x ^ (-(l₀ / l₁)) := by
  have he : (exp (-(l₁ * medianSuccessTime l₀ l₁ u₁))) ^ (-(l₀ / l₁)) =
      l₀ ^ 2 / (u₁ * l₁) := by
    rw [← Real.exp_mul]
    have h : -(l₁ * medianSuccessTime l₀ l₁ u₁) * -(l₀ / l₁) =
        Real.log (l₀ ^ 2 / (u₁ * l₁)) := by
      unfold medianSuccessTime
      field_simp
    rw [h, exp_log (by positivity)]
  unfold familyTail founderTailConst
  rw [Real.mul_rpow hl₁.le (by positivity), Real.mul_rpow (exp_pos _).le hx.le, he]
  field_simp

/-! ### Points of the limit and the founder spectrum -/

/-- **Points of the founder limit.** For interarrival times `e`, a scale `C` and an exponent
`α`, `founderPoint C α e j = (Γ_{j+1} / C)^{-1/α}`, where `Γ_{j+1} = e 0 + ⋯ + e j` is
`ProbabilityTheory.PoissonProcess.arrivalTime`, with Mathlib's real power (`0 ^ y = 0` for
`y ≠ 0`) and `x / 0 = 0`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum
(the points `x₁ > x₂ > ⋯` of the Poisson process of Theorem 1). -/
noncomputable def founderPoint (C α : ℝ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  (PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) (j + 1) e / C) ^ (-(1 / α))

/-- **Sum of the founder points.** `founderSum C α e = ∑' j, founderPoint C α e j`, with
Mathlib's `tsum` (`0` for a series that is not summable).

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems
(Theorem 1, `V̄₁` is the sum of the points). -/
noncomputable def founderSum (C α : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∑' j, founderPoint C α e j

/-- **Founder count at a frequency.** `founderCount C α f e` is the number, in `ℕ∞`, of the
indices `j` with `f · founderSum C α e ≤ founderPoint C α e j`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum
(type 1A mutations with frequency at least `f`, Eq. (4)). -/
noncomputable def founderCount (C α f : ℝ) (e : ℕ → ℝ) : ℕ∞ :=
  {j : ℕ | f * founderSum C α e ≤ founderPoint C α e j}.encard

/-- **The founder count does not depend on the scale.** Let `0 < C`, let `α` and `f` be real,
and let `e` be interarrival times with `0 ≤ e k` for every `k`. Then
`founderCount C α f e = founderCount 1 α f e`: every point, and hence their sum, is `C^{1/α}`
times its value at `C = 1`. So the founder spectrum does not involve the constant `c_α V₀` of
Theorem 1.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
theorem founderCount_scale {C : ℝ} (hC : 0 < C) (α f : ℝ) {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) :
    founderCount C α f e = founderCount 1 α f e := by
  have hpt : ∀ j, founderPoint C α e j = C ^ (1 / α) * founderPoint 1 α e j := by
    intro j
    have hΓ : 0 ≤ PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) (j + 1) e := by
      unfold PoissonProcess.arrivalTime
      exact Finset.sum_nonneg fun k _ => he k
    simp only [founderPoint, div_one]
    rw [Real.div_rpow hΓ hC.le, Real.rpow_neg hC.le, div_inv_eq_mul, mul_comm]
  have hsum : founderSum C α e = C ^ (1 / α) * founderSum 1 α e := by
    simp only [founderSum, hpt, tsum_mul_left]
  have hc : 0 < C ^ (1 / α) := Real.rpow_pos_of_pos hC _
  simp only [founderCount, hsum, hpt]
  congr 1
  ext j
  change f * (C ^ (1 / α) * founderSum 1 α e) ≤ C ^ (1 / α) * founderPoint 1 α e j ↔
    f * founderSum 1 α e ≤ founderPoint 1 α e j
  rw [mul_left_comm]
  exact ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩

/-- **Founder spectrum of Eq. (4).** `founderSFS α f = sin (π α) / (π α) · (1 / f - 1)^α`, with
Mathlib's real power (`0 ^ α = 0` for `α ≠ 0`) and `x / 0 = 0`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
noncomputable def founderSFS (α f : ℝ) : ℝ :=
  Real.sin (π * α) / (π * α) * (1 / f - 1) ^ α

/-- **Integral form of the founder spectrum.** Let `0 < α < 1` and `0 < f ≤ 1`. Then
`∫_f^1 sin (π α) / π · x^{-α-1} (1 - x)^{α-1} dx` equals `founderSFS α f`, that is,
`sin (π α) / (π α) · (1 / f - 1)^α`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
theorem integral_founderSFS {α f : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hf₀ : 0 < f) (hf₁ : f ≤ 1) :
    ∫ x in f..1, Real.sin (π * α) / π * (x ^ (-α - 1) * (1 - x) ^ (α - 1)) =
      founderSFS α f := by
  have hc : 0 ≤ Real.sin (π * α) / π :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos])) pi_pos.le
  let G : ℝ → ℝ := fun x => -(Real.sin (π * α) / π / α) * ((1 - x) / x) ^ α
  have hcont : ContinuousOn G (Icc f 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun x _ => Or.inr hα₀.le)
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun x hx => (hf₀.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ Ioo f 1,
      HasDerivAt G (Real.sin (π * α) / π * (x ^ (-α - 1) * (1 - x) ^ (α - 1))) x := by
    intro x hx
    have hx0 : 0 < x := hf₀.trans hx.1
    have hx1 : 0 < 1 - x := sub_pos.2 hx.2
    have h1 : HasDerivAt (fun y => (1 - y) / y) ((-1 * x - (1 - x) * 1) / x ^ 2) x :=
      ((hasDerivAt_id' x).const_sub 1).div (hasDerivAt_id' x) hx0.ne'
    have h2 := (h1.rpow_const (p := α) (Or.inl (div_pos hx1 hx0).ne')).const_mul
      (-(Real.sin (π * α) / π / α))
    convert h2 using 1
    have hxa : x ^ (-α - 1) = (x ^ (α - 1) * x ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
      congr 1
      push_cast
      ring
    have hpos : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx0 _
    rw [Real.div_rpow hx1.le hx0.le, hxa]
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun x => Real.sin (π * α) / π * (x ^ (-α - 1) * (1 - x) ^ (α - 1))) volume f 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := G) ?_ ?_ ?_
    · rwa [uIcc_of_le hf₁]
    · simpa only [min_eq_left hf₁, max_eq_right hf₁] using hderiv
    · intro x hx
      rw [min_eq_left hf₁, max_eq_right hf₁] at hx
      have hx0 : 0 < x := hf₀.trans hx.1
      have hx1 : 0 < 1 - x := sub_pos.2 hx.2
      exact mul_nonneg hc (mul_nonneg (Real.rpow_pos_of_pos hx0 _).le
        (Real.rpow_pos_of_pos hx1 _).le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hf₁ hcont hderiv hint]
  simp only [G, sub_self, zero_div, Real.zero_rpow hα₀.ne', mul_zero, zero_sub, founderSFS]
  rw [show (1 - f) / f = 1 / f - 1 by field_simp]
  ring

/-- **The founder spectrum at `α = 1 / 2`.** For every real `f`,
`founderSFS (1 / 2) f = (2 / π) (1 / f - 1)^{1/2}`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
after Eq. (4). -/
theorem founderSFS_half (f : ℝ) :
    founderSFS (1 / 2) f = 2 / π * (1 / f - 1) ^ (1 / 2 : ℝ) := by
  rw [founderSFS, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, one_div_div]

/-! ### The random two-type model -/

/-- **Law of the interarrival times.** `arrivalLaw` is the product, on `ℕ → ℝ`, of countably
many copies of Mathlib's exponential law `expMeasure 1` of rate `1`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4
(interarrival times of a Poisson process). -/
noncomputable def arrivalLaw : Measure (ℕ → ℝ) :=
  haveI := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  Measure.infinitePi fun _ : ℕ => expMeasure 1

instance isProbabilityMeasure_arrivalLaw : IsProbabilityMeasure arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  unfold arrivalLaw
  infer_instance

/-- **Founding times of the type-1 families.** For interarrival times `e`,
`mutationTime l₀ u₁ V₀ e i = l₀⁻¹ log (l₀ Γ_{i+1} / (u₁ V₀))`, where
`Γ_{i+1} = e 0 + ⋯ + e i` is `ProbabilityTheory.PoissonProcess.arrivalTime`; Mathlib's `log` has
`log 0 = 0` and `log (-x) = log x`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, A two-type model and
Limit theorems (type-0 to type-1 mutations at rate `u₁` from `Z₀*(t) = V₀ e^{λ₀ t}`). -/
noncomputable def mutationTime (l₀ u₁ V₀ : ℝ) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  l₀⁻¹ * Real.log
    (l₀ * PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) (i + 1) e / (u₁ * V₀))

/-- **Size of the type-1 population.** For interarrival times `e` and family noises `ω`,
`typeOneSize l₀ l₁ u₁ V₀ t (e, ω)` is the sum over `i` of
`popSize 1 1 (1 - l₁) (t - s_i) (ω i)` when `s_i = mutationTime l₀ u₁ V₀ e i ≤ t`, and of `0`
otherwise: family `i` is the birth–death cell tree of `BirthDeathTumourTree` with one founder,
birth rate `1` and death rate `1 - l₁`, observed `t - s_i` after its founding. The sum is
Mathlib's `tsum` (`0` for a series that is not summable).

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, A two-type model and
Limit theorems (the type-1 population `Z₁*(t)` with `a₁ = 1`). -/
noncomputable def typeOneSize (l₀ l₁ u₁ V₀ t : ℝ) (p : (ℕ → ℝ) × (ℕ → Noise)) : ℝ :=
  ∑' i, if mutationTime l₀ u₁ V₀ p.1 i ≤ t then
    (popSize 1 1 (1 - l₁) (t - mutationTime l₀ u₁ V₀ p.1 i) (p.2 i) : ℝ) else 0

/-- **Law of the two-type model.** `twoTypeLaw` is the product of `arrivalLaw` (interarrival
times of the type-1 mutations) and countably many copies of `noiseLaw 0` (noise of the type-1
families; `typeOneSize` reads no mutation counts).

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, A two-type model and
Limit theorems. -/
noncomputable def twoTypeLaw : Measure ((ℕ → ℝ) × (ℕ → Noise)) :=
  arrivalLaw.prod (Measure.infinitePi fun _ : ℕ => noiseLaw 0)

instance isProbabilityMeasure_twoTypeLaw : IsProbabilityMeasure twoTypeLaw := by
  unfold twoTypeLaw
  infer_instance

/-! ### The `1 / f` law of a deterministic exponential population -/

/-- **Exponentially growing population.** `expPopulation V l s₀ s = V e^{l (s - s₀)}`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (proof of
Theorem 2, `N(s) ≈ V̄₁ e^{λ₁ (s - s_{1/2})}`). -/
noncomputable def expPopulation (V l s₀ s : ℝ) : ℝ :=
  V * exp (l * (s - s₀))

/-- **Frequency time.** `frequencyTime V l s₀ f = s₀ - l⁻¹ log (f V)`; Mathlib's `log` has
`log 0 = 0` and `log (-x) = log x`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (proof of
Theorem 2, `t_f = s_{1/2} - λ₁⁻¹ log (f V̄₁)`). -/
noncomputable def frequencyTime (V l s₀ f : ℝ) : ℝ :=
  s₀ - l⁻¹ * Real.log (f * V)

/-- **Neutral spectrum of a deterministic population.** For a population size `N`, a mutation
rate `ν`, a time `t` and a frequency `f`,
`neutralSFS ν N t f = ν ∫_{s ≤ t, f N(s) ≤ 1} N(s) ds`: mutations arise at rate `ν N(s)` up to
time `t`, and one arising at time `s` is given frequency `1 / N(s)`. The integral is Bochner's
(`0` when the integrand is not integrable on that set).

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (Simple
derivations of the `1/f` spectrum, proof of Theorem 2). -/
noncomputable def neutralSFS (ν : ℝ) (N : ℝ → ℝ) (t f : ℝ) : ℝ :=
  ν * ∫ s in {s | s ≤ t ∧ f * N s ≤ 1}, N s

/-- **The population reaches `1 / f` at the frequency time.** Let `0 < V`, `l ≠ 0`, `0 < f`
and let `s₀` be real. Then `expPopulation V l s₀ (frequencyTime V l s₀ f) = 1 / f`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (proof of
Theorem 2, `N(t_f) ≈ 1 / f`). -/
theorem expPopulation_frequencyTime {V l f : ℝ} (hV : 0 < V) (hl : l ≠ 0) (hf : 0 < f)
    (s₀ : ℝ) : expPopulation V l s₀ (frequencyTime V l s₀ f) = 1 / f := by
  unfold expPopulation frequencyTime
  have h : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  rw [show l * (s₀ - l⁻¹ * Real.log (f * V) - s₀) = -Real.log (f * V) by
      linear_combination (-Real.log (f * V)) * h,
    Real.exp_neg, Real.exp_log (mul_pos hf hV), mul_inv, mul_left_comm,
    mul_inv_cancel₀ hV.ne', mul_one, one_div]

/-- **Mutations accumulated by an exponential population.** Let `0 < l` and let `V`, `s₀`, `t`
be real. Then `∫_{s ≤ t} V e^{l (s - s₀)} ds = V e^{l (t - s₀)} / l`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (Eq. (8) and
the proof of Theorem 2, lower limit dropped). -/
theorem integral_expPopulation_Iic {l : ℝ} (hl : 0 < l) (V s₀ t : ℝ) :
    ∫ s in Iic t, expPopulation V l s₀ s = expPopulation V l s₀ t / l := by
  have h : ∀ s, expPopulation V l s₀ s = V * exp (-(l * s₀)) * exp (l * s) := by
    intro s
    rw [expPopulation, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Iic hl]
  ring

private theorem mul_expPopulation_le_one_iff {V l f : ℝ} (hV : 0 < V) (hl : 0 < l)
    (hf : 0 < f) (s₀ s : ℝ) :
    f * expPopulation V l s₀ s ≤ 1 ↔ s ≤ frequencyTime V l s₀ f := by
  have hmono : StrictMono (expPopulation V l s₀) := fun a b hab => by
    unfold expPopulation
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hV
  rw [show s ≤ frequencyTime V l s₀ f ↔
      expPopulation V l s₀ s ≤ expPopulation V l s₀ (frequencyTime V l s₀ f) from
      hmono.le_iff_le.symm, expPopulation_frequencyTime hV hl.ne' hf, le_div_iff₀ hf, mul_comm]

/-- **The `1 / f` law (Eq. (8), Theorem 2).** Let `0 < V`, `0 < l`, `0 < f`, let `s₀` and `ν`
be real, and let `t` be at least the frequency time `t_f = frequencyTime V l s₀ f`. For the
population `N(s) = V e^{l (s - s₀)}`, the neutral mutations of frequency at least `f` number
`neutralSFS ν N t f = ν / (l f)`. With `V = 1`, `s₀ = 0` this is Eq. (8) for a single
exponentially growing type; with `V = V̄₁`, `s₀ = s_{1/2}` and `l = λ₁` it is the count
`ν / (λ₁ f)` of Theorem 2 for the type-1 population.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods, Eq. (8) and the
proof of Theorem 2. -/
theorem neutralSFS_eq {V l f t : ℝ} (hV : 0 < V) (hl : 0 < l) (hf : 0 < f) (s₀ ν : ℝ)
    (ht : frequencyTime V l s₀ f ≤ t) :
    neutralSFS ν (expPopulation V l s₀) t f = ν / (l * f) := by
  have hset : {s | s ≤ t ∧ f * expPopulation V l s₀ s ≤ 1} = Iic (frequencyTime V l s₀ f) := by
    ext s
    change s ≤ t ∧ f * expPopulation V l s₀ s ≤ 1 ↔ s ≤ frequencyTime V l s₀ f
    rw [mul_expPopulation_le_one_iff hV hl hf]
    exact ⟨fun h => h.2, fun h => ⟨h.trans ht, h⟩⟩
  rw [neutralSFS, hset, integral_expPopulation_Iic hl,
    expPopulation_frequencyTime hV hl.ne' hf, div_div, mul_one_div, mul_comm f l]

/-- **Before the frequency time every mutation is frequent.** Let `0 < V`, `0 < l`, `0 < f`,
let `s₀` and `ν` be real, and let `t < frequencyTime V l s₀ f`. For the population
`N(s) = V e^{l (s - s₀)}`, `neutralSFS ν N t f = ν N(t) / l`, the number of all mutations that
arose up to time `t`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (Simple
derivations of the `1/f` spectrum). -/
theorem neutralSFS_eq_of_lt {V l f t : ℝ} (hV : 0 < V) (hl : 0 < l) (hf : 0 < f) (s₀ ν : ℝ)
    (ht : t < frequencyTime V l s₀ f) :
    neutralSFS ν (expPopulation V l s₀) t f = ν * expPopulation V l s₀ t / l := by
  have hset : {s | s ≤ t ∧ f * expPopulation V l s₀ s ≤ 1} = Iic t := by
    ext s
    change s ≤ t ∧ f * expPopulation V l s₀ s ≤ 1 ↔ s ≤ t
    rw [mul_expPopulation_le_one_iff hV hl hf]
    exact ⟨fun h => h.1, fun h => ⟨h, h.trans ht.le⟩⟩
  rw [neutralSFS, hset, integral_expPopulation_Iic hl, mul_div_assoc]

/-- **Mutations at frequency at least `f` (Theorem 3, Eq. (7)).** Let `0 < l`, `0 < f`, let `μ`
be real, and let `t ≥ t_f = -l⁻¹ log f`. For the population `N(s) = e^{l s}` with mutations at
rate `μ l N(s)` (rate `μ` per division at division rate `l`), the mutations of frequency at
least `f` number `neutralSFS (μ l) N t f = μ / f`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods, Theorem 3,
Eq. (7). -/
theorem neutralSFS_birth {l f t : ℝ} (hl : 0 < l) (hf : 0 < f) (μ : ℝ)
    (ht : -(l⁻¹ * Real.log f) ≤ t) :
    neutralSFS (μ * l) (expPopulation 1 l 0) t f = μ / f := by
  have ht' : frequencyTime 1 l 0 f ≤ t := by
    rwa [frequencyTime, mul_one, zero_sub]
  rw [neutralSFS_eq one_pos hl hf 0 (μ * l) ht']
  field_simp

/-- **Mutation count from one cell.** Let `l ≠ 0` and let `μ`, `t` be real. Then
`μ l ∫_0^t e^{l s} ds = μ (e^{l t} - 1)`, the count `M(t)` of mutations by time `t` in the
population `N(s) = e^{l s}` with mutations at rate `μ l N(s)`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (Simple
derivations of the `1/f` spectrum, before Theorem 3). -/
theorem birthMutations_eq {l : ℝ} (hl : l ≠ 0) (μ t : ℝ) :
    μ * l * ∫ s in (0 : ℝ)..t, exp (l * s) = μ * (exp (l * t) - 1) := by
  rw [intervalIntegral.integral_comp_mul_left (f := fun s => exp s) hl, integral_exp, mul_zero,
    exp_zero, smul_eq_mul]
  field_simp

end Domains.Biology.CancerGenomics.FounderMutationSFS
