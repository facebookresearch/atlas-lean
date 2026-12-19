/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.UnlimitedGrowthCriterionWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix Asymptotics

/-- Euclidean norm on `Fin d → ℝ`: `eNorm d x = √(∑ i, x i ^ 2)`.
The source uses the Euclidean norm throughout (drift little-o, transverse
bounds, moment bound, and the unlimited-growth event), while the norm on
`Fin d → ℝ` is the supremum norm, so it is stated explicitly. -/
noncomputable def eNorm (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- **Unlimited growth criterion for critical stochastic difference equations.**
Let `(X n)` be random row vectors in `ℝ₊^d` satisfying
`X (n+1) = (X n) ᵥ* M + g (X n) + xi n`, where `M` is a non-negative primitive
`d × d` matrix with Perron root `1` (critical case), `g` maps `ℝ₊^d` into itself
with `eNorm d (g x) = o(eNorm d x)`,
and `E (xi n ∣ F n) = 0` for the natural filtration. Let `u` and `v` be the right
and left Perron eigenvectors normalized by `v ⬝ᵥ u = u ⬝ᵥ u = 1`, and let
`sig2` satisfy `E (((xi n) ⬝ᵥ u)^2 ∣ F n) = sig2 (X n)` as an identity of
extended conditional expectations (`MeasureTheory.condLExp` of the
`ENNReal.ofReal` images, so no unconditional moment integrability is assumed).
Write `x - (x ⬝ᵥ u) • v` for the component transverse to the Perron direction
(`x (I - u v)` for row vectors), and `eNorm d x = √(∑ i, x i ^ 2)` for the
Euclidean norm used throughout the source.

Assume (A1): for some `α ∈ (-1, 1)` and `c1, d1 > 0`,
`(g x) ⬝ᵥ u = c1 (x ⬝ᵥ u)^α + h1 y + f1 x` and
`sig2 x = d1 (x ⬝ᵥ u)^(1+α) + h2 y + f2 x` with `|h1 y| ≤ c2 (eNorm d y)^α`
(`h1 ≡ 0` if `α ≤ 0`), `|h2 y| ≤ d2 (eNorm d y)^(1+α)`, `f1 = o((x ⬝ᵥ u)^α)` and
`f2 = o((x ⬝ᵥ u)^(1+α))`; and (A2):
`E ((eNorm d (xi n))^(2+δ) ∣ F n) ≤ A1 (sig2 (X n))^((2+δ)/2)` for some
`δ, A1 > 0`, again as extended conditional expectations.
Then (1) if `c1 < d1 / 2` then `P (eNorm d (X n) → ∞) = 0`, and (2) if
`c1 > d1 / 2` and (A3) each level is reached with positive probability,
(A4) `(g x) ⬝ᵥ u` is bounded away from `0` on strips above a threshold, and
(A5) `sig2` is bounded on `eNorm`-bounded sets, then
`P (eNorm d (X n) → ∞) > 0`.

Standard hypotheses omitted from the terse page are supplied: `0 < d`,
strict positivity of `u` and `v`, measurability of `X` and `xi`,
integrability of `xi` (for the mean-zero condition only), non-negativity of
`sig2` on the orthant, and `0 ≤ c2`, `0 ≤ d2`.
The critical case `ρ = 1` is encoded by the eigenvalue equations
`M *ᵥ u = u` and `v ᵥ* M = v` for a primitive non-negative `M`.

Source: E. Adam, _Criterion of unlimited growth for critical multidimensional
stochastic models_, arXiv:1502.04046 (2015),
https://doi.org/10.48550/arXiv.1502.04046. Published version: Advances in
Applied Probability 48(4) (2016), 972–988,
https://doi.org/10.1017/apr.2016.61; Theorem 2.1. -/
theorem_wanted unlimited_growth_criterion
    (d : ℕ) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Ω → (Fin d → ℝ))
    (xi : ℕ → Ω → (Fin d → ℝ))
    (u v : Fin d → ℝ)
    (sig2 : (Fin d → ℝ) → ℝ)
    (α c1 d1 c2 d2 : ℝ)
    (h1 h2 f1 f2 : (Fin d → ℝ) → ℝ)
    (δ A1 : ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (hM_prim : Matrix.IsPrimitive M)
    (hu_pos : ∀ i, 0 < u i)
    (hv_pos : ∀ i, 0 < v i)
    (hu_eig : M *ᵥ u = u)
    (hv_eig : v ᵥ* M = v)
    (huv_norm : v ⬝ᵥ u = 1)
    (huu_norm : u ⬝ᵥ u = 1)
    (hg_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ g x j)
    (hg_littleo : (fun x => eNorm d (g x)) =o[Filter.atTop.comap (fun x : Fin d → ℝ => eNorm d x) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => eNorm d x))
    (hX_nonneg : ∀ n ω i, 0 ≤ X n ω i)
    (hX_meas : ∀ n, StronglyMeasurable (X n))
    (hxi_meas : ∀ n, StronglyMeasurable (xi n))
    (hxi_int : ∀ n, Integrable (xi n) μ)
    (hdyn : ∀ n ω, X (n + 1) ω = (X n ω) ᵥ* M + g (X n ω) + xi n ω)
    (hxi_mean : ∀ n, μ[xi n | Filtration.natural X hX_meas n] =ᵐ[μ] fun _ => 0)
    (hsig2_eq : ∀ n, MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal (((xi n ω) ⬝ᵥ u) ^ 2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (sig2 (X n ω)))
    (hsig2_nonneg : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ sig2 x)
    (hα : -1 < α ∧ α < 1)
    (hc1 : 0 < c1)
    (hd1 : 0 < d1)
    (hc2 : 0 ≤ c2)
    (hd2 : 0 ≤ d2)
    (hA1_drift : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      (g x) ⬝ᵥ u = c1 * (x ⬝ᵥ u) ^ α + h1 (x - (x ⬝ᵥ u) • v) + f1 x)
    (hA1_var : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      sig2 x = d1 * (x ⬝ᵥ u) ^ (1 + α) + h2 (x - (x ⬝ᵥ u) • v) + f2 x)
    (hA1_h1 : ∀ y, |h1 y| ≤ c2 * (eNorm d y) ^ α)
    (hA1_h1_zero : α ≤ 0 → ∀ y, h1 y = 0)
    (hA1_h2 : ∀ y, |h2 y| ≤ d2 * (eNorm d y) ^ (1 + α))
    (hA1_f1 : f1 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ α))
    (hA1_f2 : f2 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ (1 + α)))
    (hδ : 0 < δ)
    (hA1pos : 0 < A1)
    (hA2 : ∀ n, ∀ᵐ ω ∂μ, (MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal ((eNorm d (xi n ω)) ^ (2 + δ))) ω) ≤
      ENNReal.ofReal (A1 * (sig2 (X n ω)) ^ ((2 + δ) / 2))) :
    (c1 < d1 / 2 → μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop} = 0) ∧
    (c1 > d1 / 2 →
      (∀ C, 0 < C → ∃ n, 0 < μ {ω | C ≤ (X n ω) ⬝ᵥ u}) →
      (∃ s1, ∀ a b, s1 < a → a < b → ∃ ε, 0 < ε ∧ ∀ x, (∀ i, 0 ≤ x i) →
        a < x ⬝ᵥ u → x ⬝ᵥ u < b → ε ≤ (g x) ⬝ᵥ u) →
      (∀ R, ∃ B, ∀ x, (∀ i, 0 ≤ x i) → eNorm d x ≤ R → sig2 x ≤ B) →
      0 < μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop})

end WantedExt.Biology.UnlimitedGrowthCriterionWanted
