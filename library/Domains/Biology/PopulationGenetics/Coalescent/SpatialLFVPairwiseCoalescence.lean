/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.Survival.CoxHazard

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Pairwise coalescence time in the Gaussian spatial Λ-Fleming–Viot process

In the Gaussian spatial Λ-Fleming–Viot process (SLFV) on `ℝ²`, reproduction events occur at
Poisson rate `λ` per unit area and time (`lam`). An event centred at `z` draws a parental
location `w` from the density `(2πθ²)⁻¹ exp(-‖z - w‖² / (2θ²))` (`parentalDensity`), and at each
location `z'` the fraction `p(z', z) = u₀ exp(-‖z' - z‖² / (2θ²))` (`gaussianImpact`) of the
population is replaced by offspring of the parent. Backwards in time a lineage at `x` is hit with
probability `p(x, z)` and jumps to the parental location; two lineages hit by the same event
coalesce. Time runs backwards from the sampling time `0`. Throughout `θ ≠ 0` and `λ ≥ 0`; the
hit probabilities lie in `[0, 1]` exactly when `0 ≤ u₀ ≤ 1`.

* `lam_mul_integral_eq_pairCoalescenceRate`: two lineages at squared distance `d = ‖x - y‖²`
  coalesce at rate `ρ*(d) = λ ∫_{ℝ²} p(x, z) p(y, z) dz = π θ² u₀² λ exp(-d / (4θ²))`
  (`pairCoalescenceRate`), from the exact Gaussian integral
  `integral_gaussianImpact_mul_gaussianImpact`.
* `integral_discImpact_mul_discImpact`: for ball-shaped events of radius `R` and impact `u`, the
  same integral is the overlap-volume kernel `u² |B(x, R) ∩ B(y, R)|`.
* Bounded habitat `A`: `lam_mul_area_mul_uniformPairHitProbability` identifies the event rate
  `λ|A|` times the per-event probability for a uniform centre with `λ ∫_A p(x, z) p(y, z) dz`;
  `lam_mul_area_mul_uniformPairHitProbability_eq_iff` shows that dropping the factor `|A|`
  changes the hazard whenever `|A| ≠ 1`.
  `IsPairTransitionFamily.log_survival_eq_neg_integral_habitat` is the hazard representation of
  the lineage pair on `A` (`pairGeneratorOn`, rate `habitatPairRate`):
  `log Pr(T₀ > t) = -∫_0^t E[λ |A| u₀² exp(-(‖X_u - Z‖² + ‖Y_u - Z‖²) / (2θ²)) | T₀ > u] du`
  for `Z` uniform on `A`.
* Cox description: `slfvCox_measureReal_le`, `Pr(T₀ ≤ t) = 1 - E[exp(-∫_0^t ρ(u) du)]` for the
  first point `T₀` of a Poisson process with intensity `ρ(u) = π θ² u₀² λ exp(-δ(u) / (4θ²))`
  along a random squared-distance path `δ`, and its hazard form
  `slfvCox_survival_eq_exp_neg_integral_survivalMGF`.
* Pair process: `pairGenerator` (states `PairState`, with an absorbing coalesced state) and its
  transition laws `IsPairTransitionFamily`, characterized by Dynkin formulas.
  `IsPairTransitionFamily.survival_eq_one_sub_integral_survivalMGF` and
  `IsPairTransitionFamily.survival_eq_exp_neg_integral_survivalMGF` give, with
  `Z_t = D_t / (4θ²)` and `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]`,
  `Pr(T₀ > t) = 1 - π θ² u₀² λ ∫_0^t 𝓜_u(1) du = exp(-π θ² u₀² λ ∫_0^t 𝓜_u(1) / 𝓜_u(0) du)`;
  the generic `ProbabilityTheory.survivalMGF` lemmas give `Pr(T₀ ≤ t) = 1 - 𝓜_t(0)`, and
  `∂_s^k 𝓜_t(0) / 𝓜_t(0) = E[(-Z_t)^k | T₀ > t]` when `Z_t` has an exponential moment on
  `{T₀ > t}`. For `λ u₀ > 0` and `t > 0` the squared distance after a Poisson number of Gaussian
  jumps has none, so for the SLFV pair the identity is read with derivatives from the right at
  `s = 0`, as stated in `WantedExt`. With exactly Gaussian parental jumps,
  `IsPairTransitionFamily.hasDerivAt_survivalMGF` is the exact equation
  `∂_t 𝓜_t(s) = 2Δλ (𝓜_t(s/(1+s))/(1+s) - 𝓜_t(s) - 2u₀ 𝓜_t(1+s/(3s+4))/(3s+4))
  + (Δλu₀/2) 𝓜_t(1+s)`, `Δ = 2π θ² u₀`.
* `nonCoalescingGenerator` and `IsNonCoalescingPairProcess`: the first stage of the Cox
  description, in which events hitting both lineages are discarded. `WantedExt` states the
  page's identities for the SLFV lineage pair together, including that the Cox description has
  the law of its coalescence time.

Conventions. The pair process is started from positions `x₀, y₀`; on `ℝ²` the coalescence rate
depends on them only through `d₀ = ‖x₀ - y₀‖²`, and the source conditions on `d₀`. The squared
distance of the coalesced state is `0`, as in the source (`D_t = 0` for `T₀ ≤ t`). The source
sets `u₀ = 1` from its Section 4 on; the statements here keep `u₀`. The transition laws and the
non-coalescing process are characterized, not constructed: the tests exhibit them for `λ = 0`, and
their existence for `λ > 0` is not proved here. With exactly Gaussian
parental jumps the closed form of `∂_t 𝓜_t(s)` (source Eqs. (36)–(37)) is proved
(`IsPairTransitionFamily.hasDerivAt_survivalMGF`); the moment equations obtained from it by
differentiating in `s` (Eqs. (48)–(49)) need unbounded test functions and are stated in
`WantedExt`. The large-time closures (Eqs. (50)–(58)) and the large-time approximation on a
bounded habitat (Eqs. (27)–(29)) are approximations and are not formalized.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002; equation numbers as in arXiv:2109.05833v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

/-- **The Euclidean plane.** `ℝ²` with its Euclidean norm and Lebesgue measure.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1 (the habitat `H = ℝ²`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Gaussian kernels and the pair coalescence rate -/

/-- **Gaussian impact profile of a reproduction event.** An event centred at `z` replaces the
fraction `p(z', z) = u₀ exp(-‖z' - z‖² / (2θ²))` of the population at `z'`; backwards in time,
this is the probability that a lineage at `z'` is hit by the event.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(2), Eq. (3). -/
noncomputable def gaussianImpact (u₀ θ : ℝ) (z' z : Plane) : ℝ :=
  u₀ * exp (-‖z' - z‖ ^ 2 / (2 * θ ^ 2))

/-- **Gaussian parental-location density.** An event centred at `z` draws its parental location
`w` from the density `(2πθ²)⁻¹ exp(-‖z - w‖² / (2θ²))` on `ℝ²`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(2). -/
noncomputable def parentalDensity (θ : ℝ) (z w : Plane) : ℝ :=
  (2 * π * θ ^ 2)⁻¹ * exp (-‖z - w‖ ^ 2 / (2 * θ ^ 2))

/-- **Pair coalescence rate of the Gaussian SLFV.** Two lineages at squared distance `d` are hit
by the same event, and merge, at rate `ρ*(d) = π θ² u₀² λ exp(-d / (4θ²))` (`lam` is the event
intensity `λ` per unit area and time).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (13)–(14). -/
noncomputable def pairCoalescenceRate (lam u₀ θ d : ℝ) : ℝ :=
  π * θ ^ 2 * u₀ ^ 2 * lam * exp (-d / (4 * θ ^ 2))

private lemma integral_exp_neg_mul_sq_norm_sub {b : ℝ} (hb : 0 < b) (m : Plane) :
    ∫ z : Plane, exp (-b * ‖z - m‖ ^ 2) = π / b := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure Plane))
    (fun z : Plane => exp (-b * ‖z‖ ^ 2)) m
  rw [h, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  norm_num

private lemma sq_norm_sub_add_sq_norm_sub (x y z : Plane) :
    ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 =
      2 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real x z, norm_sub_sq_real y z, norm_sub_sq_real z, norm_sub_sq_real x y,
    norm_smul, inner_smul_right, inner_add_right, mul_pow, norm_add_sq_real]
  simp only [real_inner_comm z x, real_inner_comm z y, Real.norm_eq_abs]
  norm_num
  ring

/-- **The Gaussian parental density is a probability density.** For `θ ≠ 0`,
`∫_{ℝ²} (2πθ²)⁻¹ exp(-‖z - w‖² / (2θ²)) dw = 1`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(2). -/
theorem integral_parentalDensity {θ : ℝ} (hθ : θ ≠ 0) (z : Plane) :
    ∫ w, parentalDensity θ z w = 1 := by
  have hb : 0 < (2 * θ ^ 2)⁻¹ := by positivity
  have h : ∀ w, parentalDensity θ z w =
      (2 * π * θ ^ 2)⁻¹ * exp (-(2 * θ ^ 2)⁻¹ * ‖w - z‖ ^ 2) := by
    intro w
    rw [parentalDensity, norm_sub_rev]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm_sub hb]
  field_simp

/-- **Gaussian overlap integral of two hit probabilities.** For `θ ≠ 0` and any lineage
positions `x, y ∈ ℝ²`,
`∫_{ℝ²} p(x, z) p(y, z) dz = π θ² u₀² exp(-‖x - y‖² / (4θ²))`:
the product of the two Gaussian impact profiles is, after completing the square around the
midpoint `(x + y) / 2`, a Gaussian of variance `θ² / 2` per coordinate.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eq. (13). -/
theorem integral_gaussianImpact_mul_gaussianImpact (u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (x y : Plane) :
    ∫ z, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z =
      π * θ ^ 2 * u₀ ^ 2 * exp (-‖x - y‖ ^ 2 / (4 * θ ^ 2)) := by
  set m : Plane := (1 / 2 : ℝ) • (x + y)
  have key : ∀ z, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z =
      u₀ ^ 2 * exp (-‖x - y‖ ^ 2 / (4 * θ ^ 2)) * exp (-(θ ^ 2)⁻¹ * ‖z - m‖ ^ 2) := by
    intro z
    have hsq := sq_norm_sub_add_sq_norm_sub x y z
    have hab : -‖x - z‖ ^ 2 / (2 * θ ^ 2) + -‖y - z‖ ^ 2 / (2 * θ ^ 2) =
        -‖x - y‖ ^ 2 / (4 * θ ^ 2) + -(θ ^ 2)⁻¹ * ‖z - m‖ ^ 2 := by
      rw [show -‖x - z‖ ^ 2 / (2 * θ ^ 2) + -‖y - z‖ ^ 2 / (2 * θ ^ 2) =
        -(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * θ ^ 2) by ring, hsq]
      field_simp
      ring
    calc gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z
        = u₀ ^ 2 * (exp (-‖x - z‖ ^ 2 / (2 * θ ^ 2)) * exp (-‖y - z‖ ^ 2 / (2 * θ ^ 2))) := by
          rw [gaussianImpact, gaussianImpact]; ring
      _ = _ := by rw [← exp_add, hab, exp_add]; ring
  simp_rw [key]
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm_sub (by positivity)]
  field_simp

/-- **The pair coalescence rate integrates the product of hit probabilities.** Events occur at
rate `λ` per unit area and time, and two lineages at `x` and `y` are both hit by an event centred
at `z` with probability `p(x, z) p(y, z)`, so for `θ ≠ 0`
`λ ∫_{ℝ²} p(x, z) p(y, z) dz = ρ*(‖x - y‖²) = π θ² u₀² λ exp(-‖x - y‖² / (4θ²))`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (10) and (13). -/
theorem lam_mul_integral_eq_pairCoalescenceRate (lam u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (x y : Plane) :
    lam * ∫ z, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z =
      pairCoalescenceRate lam u₀ θ (‖x - y‖ ^ 2) := by
  rw [integral_gaussianImpact_mul_gaussianImpact u₀ hθ, pairCoalescenceRate]
  ring

/-- **Pair coalescence rate in the standardized distance.** With `Z = d / (4θ²)`,
`ρ*(d) = π θ² u₀² λ e^{-Z}`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eq. (14) and Definition 2(4). -/
theorem pairCoalescenceRate_eq_exp_neg_standardized (lam u₀ θ d : ℝ) :
    pairCoalescenceRate lam u₀ θ d = π * θ ^ 2 * u₀ ^ 2 * lam * exp (-(d / (4 * θ ^ 2))) := by
  rw [pairCoalescenceRate, neg_div]

/-! ### Ball-shaped events -/

/-- **Hit probability of a ball-shaped event.** In the disc model an event of radius `R` centred
at `z` hits each lineage strictly inside the disc with probability `u`, and no other lineage:
`p_R(x, z) = u 𝟙{‖x - z‖ < R}`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(1) (disc-based events, for a given radius). -/
noncomputable def discImpact (u R : ℝ) (x z : Plane) : ℝ :=
  if dist x z < R then u else 0

/-- **Overlap-volume kernel of ball-shaped events.** Integrating the product of the two disc hit
probabilities over event centres gives `u²` times the area of the intersection of the two discs
of radius `R` around the lineages:
`∫_{ℝ²} p_R(x, z) p_R(y, z) dz = u² |B(x, R) ∩ B(y, R)|`, so two lineages coalesce at rate
`λ u² |B(x, R) ∩ B(y, R)|` in the disc model.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(1) (disc-based events, for a given radius). -/
theorem integral_discImpact_mul_discImpact (u R : ℝ) (x y : Plane) :
    ∫ z, discImpact u R x z * discImpact u R y z =
      u ^ 2 * volume.real (Metric.ball x R ∩ Metric.ball y R) := by
  have h : ∀ z, discImpact u R x z * discImpact u R y z =
      (Metric.ball x R ∩ Metric.ball y R).indicator (fun _ => u ^ 2) z := by
    intro z
    have hmx : z ∈ Metric.ball x R ↔ dist x z < R := by rw [Metric.mem_ball, dist_comm]
    have hmy : z ∈ Metric.ball y R ↔ dist y z < R := by rw [Metric.mem_ball, dist_comm]
    by_cases hx : dist x z < R <;> by_cases hy : dist y z < R <;>
      simp [discImpact, Set.mem_inter_iff, hmx, hmy, hx, hy, sq]
  simp_rw [h]
  rw [integral_indicator_const _ (measurableSet_ball.inter measurableSet_ball), smul_eq_mul,
    mul_comm]

/-- **Distant lineages are never hit by the same ball-shaped event.** If `2R ≤ ‖x - y‖`, the two
discs are disjoint and the overlap kernel vanishes.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(1) (disc-based events, for a given radius). -/
theorem discOverlap_eq_zero {R : ℝ} {x y : Plane} (h : 2 * R ≤ dist x y) :
    volume.real (Metric.ball x R ∩ Metric.ball y R) = 0 := by
  rw [(Metric.ball_disjoint_ball (by linarith)).inter_eq, measureReal_empty]

/-! ### Bounded habitats -/

/-- **Per-event probability that both lineages are hit, for a uniform event centre.** On a
habitat `A` of finite positive area, an event centre `Z` uniform on `A` hits the lineages at `x`
and `y` simultaneously with probability
`E[u₀² exp(-(‖x - Z‖² + ‖y - Z‖²) / (2θ²))]` (`volume[|A]` is the uniform law on `A`). When
`|A| = 0` or `|A| = ∞`, `volume[|A]` is the zero measure and the value is `0`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eq. (8). -/
noncomputable def uniformPairHitProbability (u₀ θ : ℝ) (A : Set Plane) (x y : Plane) : ℝ :=
  ∫ z, u₀ ^ 2 * exp (-(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * θ ^ 2)) ∂(volume[|A])

/-- **Coalescence rate on a bounded habitat.** Events on `A` occur at total rate `λ|A|`, so the
pair coalescence rate is the event rate times the per-event probability, which is `λ` times the
integral of the hit-probability product over `A`:
`λ|A| E[u₀² exp(-(‖x - Z‖² + ‖y - Z‖²)/(2θ²))] = λ ∫_A p(x, z) p(y, z) dz`, for a
habitat `A` with `0 < |A| < ∞` (the source's habitat is a rectangle).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (5), (8) and (10). -/
theorem lam_mul_area_mul_uniformPairHitProbability (lam u₀ θ : ℝ) {A : Set Plane}
    (h0 : volume A ≠ 0) (htop : volume A ≠ ∞) (x y : Plane) :
    lam * volume.real A * uniformPairHitProbability u₀ θ A x y =
      lam * ∫ z in A, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z := by
  have h : ∀ z, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z =
      u₀ ^ 2 * exp (-(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * θ ^ 2)) := by
    intro z
    rw [gaussianImpact, gaussianImpact,
      show -(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * θ ^ 2) =
        -‖x - z‖ ^ 2 / (2 * θ ^ 2) + -‖y - z‖ ^ 2 / (2 * θ ^ 2) by ring, exp_add]
    ring
  simp_rw [h]
  rw [uniformPairHitProbability, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, Measure.real]
  have hpos : (volume A).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩
  field_simp

/-- **The uniform-centre hit probability is positive.** For `u₀ ≠ 0` and a habitat of finite
positive area.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eq. (8). -/
theorem uniformPairHitProbability_pos {u₀ : ℝ} (hu : u₀ ≠ 0) (θ : ℝ) {A : Set Plane}
    (h0 : volume A ≠ 0) (htop : volume A ≠ ∞) (x y : Plane) :
    0 < uniformPairHitProbability u₀ θ A x y := by
  have : IsProbabilityMeasure (volume[|A]) := cond_isProbabilityMeasure_of_finite h0 htop
  rw [uniformPairHitProbability, integral_const_mul]
  refine mul_pos (by positivity) (integral_exp_pos ?_)
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_one_iff.2 ?_
  have : 0 ≤ ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := by positivity
  have : 0 ≤ 2 * θ ^ 2 := by positivity
  rw [neg_div]
  exact neg_nonpos.2 (div_nonneg (by assumption) this)

/-- **The habitat-area factor matters.** The pair coalescence rate `λ|A| E[…]` on a habitat of
finite positive area equals `λ E[…]`, the expected-value integrand without the factor `|A|`,
only when `|A| = 1` (for `λ ≠ 0`, `u₀ ≠ 0`); so the two normalizations already differ in the
coalescence hazard at time `0` whenever `|A| ≠ 1`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (5), (8) and (10); Section 3.3, Eq. (26). -/
theorem lam_mul_area_mul_uniformPairHitProbability_eq_iff {lam u₀ : ℝ} (hlam : lam ≠ 0)
    (hu : u₀ ≠ 0) (θ : ℝ) {A : Set Plane} (h0 : volume A ≠ 0) (htop : volume A ≠ ∞)
    (x y : Plane) :
    lam * volume.real A * uniformPairHitProbability u₀ θ A x y =
        lam * uniformPairHitProbability u₀ θ A x y ↔ volume.real A = 1 := by
  have hp := (uniformPairHitProbability_pos hu θ h0 htop x y).ne'
  constructor
  · intro h
    have h' : lam * uniformPairHitProbability u₀ θ A x y * (volume.real A - 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (mul_ne_zero hlam hp)
    · linarith
  · intro h; rw [h, mul_one]

section Cox

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-! ### The Gaussian SLFV intensity along a path -/

/-- **Gaussian SLFV coalescence intensity along a path.** For the squared distance `δ(y, u)` of
the non-coalescing lineage pair along the path `y`, the intensity of potential coalescence events
is `ρ(u) = ρ*(δ(u)) = π θ² u₀² λ exp(-δ(u) / (4θ²))`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eq. (22). -/
noncomputable def slfvIntensity (lam u₀ θ : ℝ) (δ : 𝒴 → ℝ → ℝ) (y : 𝒴) (u : ℝ) : ℝ :=
  pairCoalescenceRate lam u₀ θ (δ y u)

/-- **The Gaussian SLFV intensity defines a Cox construction.** If the squared-distance path is
jointly measurable and nonnegative, `λ ≥ 0`, and the clock `E` is a standard exponential
variable independent of the path, the intensity `ρ*(δ)` satisfies the standing hypotheses with
bound `π θ² u₀² λ`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eqs. (22)–(23). -/
theorem isCoxConstruction_slfvIntensity {μ : Measure Ω} {Y : Ω → 𝒴} {E : Ω → ℝ}
    {δ : 𝒴 → ℝ → ℝ} {lam u₀ θ : ℝ} (hY : Measurable Y) (hE : Measurable E)
    (hind : IndepFun Y E μ) (htail : ∀ a, 0 ≤ a → μ {ω | a < E ω} = ENNReal.ofReal (exp (-a)))
    (hδ : Measurable (Function.uncurry δ)) (hδ0 : ∀ y u, 0 ≤ δ y u) (hlam : 0 ≤ lam) :
    IsCoxConstruction μ Y E (slfvIntensity lam u₀ θ δ) (π * θ ^ 2 * u₀ ^ 2 * lam) where
  measurable_path := hY
  measurable_clock := hE
  indep := hind
  clock_tail := htail
  measurable_rate := by
    change Measurable fun p : 𝒴 × ℝ =>
      π * θ ^ 2 * u₀ ^ 2 * lam * exp (-δ p.1 p.2 / (4 * θ ^ 2))
    exact measurable_const.mul (Real.measurable_exp.comp (hδ.neg.div_const _))
  rate_nonneg y u := by
    unfold slfvIntensity pairCoalescenceRate
    positivity
  rate_le y u := by
    unfold slfvIntensity pairCoalescenceRate
    have h1 : exp (-δ y u / (4 * θ ^ 2)) ≤ 1 := by
      rw [exp_le_one_iff, neg_div]
      exact neg_nonpos.2 (div_nonneg (hδ0 y u) (by positivity))
    have h2 : 0 ≤ π * θ ^ 2 * u₀ ^ 2 * lam := by positivity
    simpa using mul_le_mul_of_nonneg_left h1 h2

/-- **Distribution of the first point of a Cox process with the Gaussian SLFV intensity.**
Place potential coalescence events as a Poisson process with intensity
`ρ(u) = π θ² u₀² λ exp(-δ(u) / (4θ²))` along an arbitrary random squared-distance path `δ`
(independent of the exponential clock); the first such event `T₀`
satisfies, for `t ≥ 0`, `Pr(T₀ ≤ t) = 1 - E[exp(-∫_0^t ρ(u) du)]`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eqs. (22)–(24). -/
theorem slfvCox_measureReal_le {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴}
    {E : Ω → ℝ} {δ : 𝒴 → ℝ → ℝ} {lam u₀ θ c : ℝ}
    (h : IsCoxConstruction μ Y E (slfvIntensity lam u₀ θ δ) c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | coxTime Y E (slfvIntensity lam u₀ θ δ) ω ≤ ENNReal.ofReal t} =
      1 - ∫ ω, exp (-∫ u in 0..t,
        π * θ ^ 2 * u₀ ^ 2 * lam * exp (-δ (Y ω) u / (4 * θ ^ 2))) ∂μ :=
  h.measureReal_le ht

/-- **Hazard form for the first point of a Cox process with the Gaussian SLFV intensity.**
For the first point `T₀` of a Cox process with intensity `ρ*(δ)` along an arbitrary random
squared-distance path `δ`, standardized distance `Z_u = δ(u) / (4θ²)` and
`𝓜_u(s) = E[e^{-s Z_u} 𝟙{T₀ > u}]`, for `t ≥ 0`
`Pr(T₀ > t) = exp(-π θ² u₀² λ ∫_0^t 𝓜_u(1) / 𝓜_u(0) du)`,
where `𝓜_u(1) / 𝓜_u(0) = E[e^{-Z_u} | T₀ > u]`: the conditional coalescence hazard at time `u`
is `π θ² u₀² λ 𝓜_u(1) / 𝓜_u(0)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eqs. (20)–(21); Section 4, Eqs. (30) and (35). -/
theorem slfvCox_survival_eq_exp_neg_integral_survivalMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → 𝒴} {E : Ω → ℝ} {δ : 𝒴 → ℝ → ℝ} {lam u₀ θ c : ℝ}
    (h : IsCoxConstruction μ Y E (slfvIntensity lam u₀ θ δ) c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ENNReal.ofReal t < coxTime Y E (slfvIntensity lam u₀ θ δ) ω} =
      exp (-(π * θ ^ 2 * u₀ ^ 2 * lam * ∫ u in 0..t,
        survivalMGF μ (fun ω => δ (Y ω) u / (4 * θ ^ 2))
            {ω | ENNReal.ofReal u < coxTime Y E (slfvIntensity lam u₀ θ δ) ω} 1 /
          survivalMGF μ (fun ω => δ (Y ω) u / (4 * θ ^ 2))
            {ω | ENNReal.ofReal u < coxTime Y E (slfvIntensity lam u₀ θ δ) ω} 0)) := by
  rw [h.measureReal_survival_eq_exp_neg_integral_hazard ht, ← intervalIntegral.integral_const_mul]
  congr 2
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  have hA := h.measurableSet_survival hu.1
  set A := {ω | ENNReal.ofReal u < coxTime Y E (slfvIntensity lam u₀ θ δ) ω}
  have hpt : ∀ ω, slfvIntensity lam u₀ θ δ (Y ω) u * A.indicator 1 ω =
      A.indicator (fun ω => π * θ ^ 2 * u₀ ^ 2 * lam *
        exp (-1 * (δ (Y ω) u / (4 * θ ^ 2)))) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one, slfvIntensity,
        pairCoalescenceRate]
      congr 2; ring
    · simp [Set.indicator_of_notMem hω]
  simp only [hpt]
  rw [integral_indicator hA, integral_const_mul, survivalMGF_eq, survivalMGF_zero, mul_div_assoc]

end Cox

/-! ### The Gaussian SLFV pair process -/

/-- **State of a pair of lineages.** `Sum.inl (x, y)`: two lineages at `x` and `y` that have not
coalesced; `Sum.inr ()`: the lineages have coalesced (an absorbing cemetery state).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 2(1)–(2). -/
abbrev PairState := (Plane × Plane) ⊕ Unit

/-- **Squared distance of a pair state.** `D = ‖x - y‖²` before coalescence and `0` after it
(the source's convention `D_t = 0` for `T₀ ≤ t`).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 2(3). -/
noncomputable def pairSqDist : PairState → ℝ :=
  Sum.elim (fun p => ‖p.1 - p.2‖ ^ 2) fun _ => 0

/-- **Not-yet-coalesced pair states.** The event `{T₀ > t}` is `{X_t ∈ notCoalesced}`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 2(2). -/
def notCoalesced : Set PairState :=
  Set.range Sum.inl

/-- **Gaussian parental-location law.** The law of the parental location of an event centred at
`z`: the measure on `ℝ²` with density `parentalDensity θ z` (a probability measure for `θ ≠ 0`;
the zero measure for `θ = 0`, where the density is `0`).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(2) and Section 2. -/
noncomputable def gaussianParentLaw (θ : ℝ) (z : Plane) : Measure Plane :=
  volume.withDensity fun w => ENNReal.ofReal (parentalDensity θ z w)

/-- **The Gaussian parental-location law is a probability measure** (for `θ ≠ 0`).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Definition 1(2). -/
theorem isProbabilityMeasure_gaussianParentLaw {θ : ℝ} (hθ : θ ≠ 0) (z : Plane) :
    IsProbabilityMeasure (gaussianParentLaw θ z) := by
  have hint : Integrable (parentalDensity θ z) := by
    by_contra hni
    have := integral_undef hni
    rw [integral_parentalDensity hθ] at this
    exact one_ne_zero this
  constructor
  rw [gaussianParentLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => by
      unfold parentalDensity; positivity), integral_parentalDensity hθ, ENNReal.ofReal_one]

/-- **Generator of the Gaussian SLFV lineage pair.** Backwards in time, events centred at `z`
arrive at rate `λ dz`. Each lineage is hit independently, the one at `x` with probability
`p(x, z)`. If exactly one lineage is hit, it jumps to a parental location drawn from
`parent z`; if both are hit, they merge (move to the cemetery state). So, for `f` on pair
states,
`L f(x, y) = λ ∫ [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))`
`  + p(x,z) p(y,z) (f(∂) - f(x, y))] dz`, and `L f(∂) = 0`. With `parent = gaussianParentLaw θ`
the parental location has the Gaussian density of mean `z` and covariance `θ² I`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2 (backward lineage dynamics), Eqs. (11)–(15). -/
noncomputable def pairGenerator (lam u₀ θ : ℝ) (parent : Plane → Measure Plane)
    (f : PairState → ℝ) : PairState → ℝ
  | .inl (x, y) => lam * ∫ z,
      (gaussianImpact u₀ θ x z * (1 - gaussianImpact u₀ θ y z) *
          ((∫ w, f (.inl (w, y)) ∂parent z) - f (.inl (x, y))) +
        (1 - gaussianImpact u₀ θ x z) * gaussianImpact u₀ θ y z *
          ((∫ w, f (.inl (x, w)) ∂parent z) - f (.inl (x, y))) +
        gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z * (f (.inr ()) - f (.inl (x, y))))
  | .inr _ => 0

/-- **Transition laws of a pair process.** `κ t` is the law at time `t ≥ 0` of a pair process
with generator `L` started from `s₀`: every `κ t` is a probability measure, and Dynkin's formula
`∫ f dκ_t = f(s₀) + ∫_0^t ∫ L f dκ_u du` (the integrated Kolmogorov forward equation) holds for
every bounded measurable `f` with `L f` measurable, the time integrand being integrable.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Sections 2 and 3.1 (the lineage pair and its coalescence time). -/
structure IsPairTransitionFamily (L : (PairState → ℝ) → PairState → ℝ) (s₀ : PairState)
    (κ : ℝ → Measure PairState) : Prop where
  /-- Each transition law is a probability measure. -/
  isProbabilityMeasure : ∀ t, IsProbabilityMeasure (κ t)
  /-- Dynkin's formula for bounded measurable test functions. -/
  dynkin : ∀ f : PairState → ℝ, Measurable f → (∃ C, ∀ s, |f s| ≤ C) → Measurable (L f) →
    ∀ t, 0 ≤ t → IntervalIntegrable (fun u => ∫ s, L f s ∂κ u) volume 0 t ∧
      ∫ s, f s ∂κ t = f s₀ + ∫ u in 0..t, ∫ s, L f s ∂κ u

private lemma measurable_pairSqDist : Measurable pairSqDist :=
  Measurable.sumElim (by fun_prop) measurable_const

private lemma measurableSet_notCoalesced : MeasurableSet notCoalesced :=
  measurableSet_range_inl

/-- **The generator kills the pair at the coalescence rate.** For `θ ≠ 0` and probability
parental laws, the generator applied to the indicator of the not-yet-coalesced states is
`-ρ*(D)` on those states and `0` at the cemetery: single-lineage jumps keep the pair uncoalesced,
and both lineages are hit at total rate `λ ∫ p(x, z) p(y, z) dz = ρ*(‖x - y‖²)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (13) and (15). -/
theorem pairGenerator_indicator_notCoalesced (lam u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    {parent : Plane → Measure Plane} (hparent : ∀ z, IsProbabilityMeasure (parent z)) :
    pairGenerator lam u₀ θ parent (notCoalesced.indicator 1) = fun s =>
      -notCoalesced.indicator (fun s => pairCoalescenceRate lam u₀ θ (pairSqDist s)) s := by
  have hin : ∀ p : Plane × Plane, (Sum.inl p : PairState) ∈ notCoalesced := fun p => ⟨p, rfl⟩
  have hout : (Sum.inr () : PairState) ∉ notCoalesced := by rintro ⟨p, hp⟩; cases hp
  have hone : ∀ z, ∫ _w, (1 : ℝ) ∂parent z = 1 := fun z => by
    have := hparent z; simp
  funext s
  rcases s with ⟨x, y⟩ | ⟨⟩
  · simp only [pairGenerator, Set.indicator_of_mem (hin _), Set.indicator_of_notMem hout,
      Pi.one_apply, hone, sub_self, mul_zero, zero_add, zero_sub, mul_neg, mul_one]
    rw [integral_neg, mul_neg, lam_mul_integral_eq_pairCoalescenceRate lam u₀ hθ x y]
    rfl
  · simp [pairGenerator, Set.indicator_of_notMem hout]

private lemma pairCoalescenceRate_pairSqDist_eq (lam u₀ θ : ℝ) (s : PairState) :
    pairCoalescenceRate lam u₀ θ (pairSqDist s) =
      π * θ ^ 2 * u₀ ^ 2 * lam * exp (-1 * (pairSqDist s / (4 * θ ^ 2))) := by
  unfold pairCoalescenceRate
  congr 2
  ring

private lemma setIntegral_rate_eq_survivalMGF (lam u₀ θ : ℝ) (ν : Measure PairState) :
    ∫ s in notCoalesced, pairCoalescenceRate lam u₀ θ (pairSqDist s) ∂ν =
      π * θ ^ 2 * u₀ ^ 2 * lam *
        survivalMGF ν (fun s => pairSqDist s / (4 * θ ^ 2)) notCoalesced 1 := by
  simp only [pairCoalescenceRate_pairSqDist_eq]
  rw [integral_const_mul, survivalMGF_eq]

private lemma IsPairTransitionFamily.survival_aux_of_rate
    {L : (PairState → ℝ) → PairState → ℝ} {s₀ : PairState} (hs₀ : s₀ ∈ notCoalesced)
    {κ : ℝ → Measure PairState} (hκ : IsPairTransitionFamily L s₀ κ) {g : PairState → ℝ}
    {c : ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgc : ∀ s, g s ≤ c)
    (hL : L (notCoalesced.indicator 1) = fun s => -notCoalesced.indicator g s) :
    (∀ s, 0 ≤ s → (κ s).real notCoalesced = 1 - ∫ u in 0..s, ∫ x in notCoalesced, g x ∂κ u) ∧
      (∀ t, 0 ≤ t →
        IntervalIntegrable (fun u => ∫ x in notCoalesced, g x ∂κ u) volume 0 t) ∧
      ∀ u, 0 ≤ ∫ x in notCoalesced, g x ∂κ u ∧
        ∫ x in notCoalesced, g x ∂κ u ≤ c * (κ u).real notCoalesced := by
  have hNC := measurableSet_notCoalesced
  have hf : Measurable (notCoalesced.indicator (1 : PairState → ℝ)) :=
    measurable_one.indicator hNC
  have hfC : ∃ C, ∀ s, |notCoalesced.indicator (1 : PairState → ℝ) s| ≤ C :=
    ⟨1, fun s => by by_cases hs : s ∈ notCoalesced <;> simp [hs]⟩
  have hLm : Measurable (L (notCoalesced.indicator 1)) := by
    rw [hL]; exact (hg.indicator hNC).neg
  have hint_g : ∀ u, Integrable g (κ u) := fun u => by
    have := hκ.isProbabilityMeasure u
    exact Integrable.of_bound hg.aestronglyMeasurable c (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s)]; exact hgc s)
  have hLint : ∀ u, ∫ s, L (notCoalesced.indicator 1) s ∂κ u =
      -∫ s in notCoalesced, g s ∂κ u := fun u => by
    rw [hL, integral_neg, integral_indicator hNC]
  refine ⟨fun s hs => ?_, fun t ht => ?_, fun u => ?_⟩
  · have h2 := (hκ.dynkin _ hf hfC hLm s hs).2
    simp only [hLint, intervalIntegral.integral_neg, integral_indicator_one hNC,
      Set.indicator_of_mem hs₀, Pi.one_apply] at h2
    rw [h2]; ring
  · have h1 := (hκ.dynkin _ hf hfC hLm t ht).1
    simp only [hLint] at h1
    convert h1.neg using 1
    ext u
    simp only [Pi.neg_apply, neg_neg]
  · have := hκ.isProbabilityMeasure u
    refine ⟨setIntegral_nonneg hNC fun s _ => hg0 s, ?_⟩
    calc ∫ s in notCoalesced, g s ∂κ u ≤ ∫ s in notCoalesced, c ∂κ u :=
          setIntegral_mono (hint_g u).integrableOn (integrable_const c).integrableOn hgc
      _ = c * (κ u).real notCoalesced := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma IsPairTransitionFamily.survival_eq_exp_of_rate
    {L : (PairState → ℝ) → PairState → ℝ} {s₀ : PairState} (hs₀ : s₀ ∈ notCoalesced)
    {κ : ℝ → Measure PairState} (hκ : IsPairTransitionFamily L s₀ κ) {g : PairState → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgc : ∀ s, g s ≤ c)
    (hL : L (notCoalesced.indicator 1) = fun s => -notCoalesced.indicator g s) {t : ℝ}
    (ht : 0 ≤ t) :
    (κ t).real notCoalesced =
      exp (-∫ u in 0..t, (∫ x in notCoalesced, g x ∂κ u) / (κ u).real notCoalesced) := by
  obtain ⟨hS, hH, hHS⟩ := hκ.survival_aux_of_rate hs₀ hg hg0 hgc hL
  exact survival_eq_exp_neg_integral_hazard hc ht (hH t ht) (fun u _ => hHS u)
    (fun s hs => hS s hs.1)

private lemma IsPairTransitionFamily.survival_aux {lam u₀ θ : ℝ} (hlam : 0 ≤ lam) (hθ : θ ≠ 0)
    {parent : Plane → Measure Plane} (hparent : ∀ z, IsProbabilityMeasure (parent z))
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ parent) (.inl (x₀, y₀)) κ) :
    (∀ s, 0 ≤ s → (κ s).real notCoalesced =
        1 - ∫ u in 0..s, ∫ x in notCoalesced, pairCoalescenceRate lam u₀ θ (pairSqDist x) ∂κ u) ∧
      (∀ t, 0 ≤ t → IntervalIntegrable
        (fun u => ∫ x in notCoalesced, pairCoalescenceRate lam u₀ θ (pairSqDist x) ∂κ u)
        volume 0 t) ∧
      ∀ u, 0 ≤ ∫ x in notCoalesced, pairCoalescenceRate lam u₀ θ (pairSqDist x) ∂κ u ∧
        ∫ x in notCoalesced, pairCoalescenceRate lam u₀ θ (pairSqDist x) ∂κ u ≤
          π * θ ^ 2 * u₀ ^ 2 * lam * (κ u).real notCoalesced := by
  set c := π * θ ^ 2 * u₀ ^ 2 * lam
  have hc : 0 ≤ c := by positivity
  have hg : Measurable fun s => pairCoalescenceRate lam u₀ θ (pairSqDist s) := by
    change Measurable fun s => c * exp (-pairSqDist s / (4 * θ ^ 2))
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_pairSqDist.neg.div_const _))
  have hD0 : ∀ s, 0 ≤ pairSqDist s := by
    rintro (p | _) <;> simp [pairSqDist]
  have hg0 : ∀ s, 0 ≤ pairCoalescenceRate lam u₀ θ (pairSqDist s) := fun s => by
    change 0 ≤ c * exp (-pairSqDist s / (4 * θ ^ 2)); positivity
  have hgc : ∀ s, pairCoalescenceRate lam u₀ θ (pairSqDist s) ≤ c := fun s => by
    change c * exp (-pairSqDist s / (4 * θ ^ 2)) ≤ c
    have h1 : exp (-pairSqDist s / (4 * θ ^ 2)) ≤ 1 := by
      rw [exp_le_one_iff, neg_div]
      exact neg_nonpos.2 (div_nonneg (hD0 s) (by positivity))
    simpa using mul_le_mul_of_nonneg_left h1 hc
  exact hκ.survival_aux_of_rate ⟨_, rfl⟩ hg hg0 hgc
    (pairGenerator_indicator_notCoalesced lam u₀ hθ hparent)

/-- **Survival probability of the Gaussian SLFV pair as an integrated hazard.** Let `κ` be the
transition laws of the lineage pair started from positions `x₀, y₀` (generator `pairGenerator`,
any probability parental laws), with `λ ≥ 0` and `θ ≠ 0`. With `Z = D / (4θ²)` and
`𝓜_u(s) = E[e^{-s Z_u} 𝟙{T₀ > u}]`, for `t ≥ 0`
`Pr(T₀ > t) = 𝓜_t(0) = 1 - π θ² u₀² λ ∫_0^t 𝓜_u(1) du`, the integrated form of
`∂_t Pr(T₀ > t) = -π θ² u₀² λ 𝓜_t(1)` (the source's Eq. (38), stated there for `u₀ = 1`).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (30) and (38). -/
theorem IsPairTransitionFamily.survival_eq_one_sub_integral_survivalMGF {lam u₀ θ : ℝ}
    (hlam : 0 ≤ lam) (hθ : θ ≠ 0) {parent : Plane → Measure Plane}
    (hparent : ∀ z, IsProbabilityMeasure (parent z)) {x₀ y₀ : Plane}
    {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ parent) (.inl (x₀, y₀)) κ) {t : ℝ}
    (ht : 0 ≤ t) :
    (κ t).real notCoalesced = 1 - π * θ ^ 2 * u₀ ^ 2 * lam * ∫ u in 0..t,
      survivalMGF (κ u) (fun s => pairSqDist s / (4 * θ ^ 2)) notCoalesced 1 := by
  rw [(hκ.survival_aux hlam hθ hparent).1 t ht, ← intervalIntegral.integral_const_mul]
  simp only [setIntegral_rate_eq_survivalMGF]

/-- **Hazard representation for the Gaussian SLFV pair process.** Let `κ` be the transition laws
of the lineage pair started from positions `x₀, y₀` (generator `pairGenerator`, any probability
parental laws), with `λ ≥ 0` and `θ ≠ 0`. With `Z = D / (4θ²)` and
`𝓜_u(s) = E[e^{-s Z_u} 𝟙{T₀ > u}]`, for `t ≥ 0`
`Pr(T₀ > t) = exp(-π θ² u₀² λ ∫_0^t 𝓜_u(1) / 𝓜_u(0) du)`, where
`𝓜_u(1) / 𝓜_u(0) = E[e^{-Z_u} | T₀ > u]`: the conditional coalescence hazard is
`π θ² u₀² λ 𝓜_u(1) / 𝓜_u(0)` (the source's Eqs. (20), (21) and (35)).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eqs. (17)–(21); Section 4, Eqs. (30) and (35). -/
theorem IsPairTransitionFamily.survival_eq_exp_neg_integral_survivalMGF {lam u₀ θ : ℝ}
    (hlam : 0 ≤ lam) (hθ : θ ≠ 0) {parent : Plane → Measure Plane}
    (hparent : ∀ z, IsProbabilityMeasure (parent z)) {x₀ y₀ : Plane}
    {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ parent) (.inl (x₀, y₀)) κ) {t : ℝ}
    (ht : 0 ≤ t) :
    (κ t).real notCoalesced =
      exp (-(π * θ ^ 2 * u₀ ^ 2 * lam * ∫ u in 0..t,
        survivalMGF (κ u) (fun s => pairSqDist s / (4 * θ ^ 2)) notCoalesced 1 /
          survivalMGF (κ u) (fun s => pairSqDist s / (4 * θ ^ 2)) notCoalesced 0)) := by
  obtain ⟨hS, hH, hHS⟩ := hκ.survival_aux hlam hθ hparent
  refine (survival_eq_exp_neg_integral_hazard (by positivity) ht (hH t ht)
    (fun u _ => hHS u) (fun s hs => hS s hs.1)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [setIntegral_rate_eq_survivalMGF, survivalMGF_zero, mul_div_assoc]

/-! ### The exact equation for the survival-restricted Laplace transform -/

/-- **Two-centre Gaussian integrand.** `exp(-A ‖z - a‖² - B ‖z - b‖²)`. -/
private noncomputable def gaussPair (A B : ℝ) (a b z : Plane) : ℝ :=
  exp (-A * ‖z - a‖ ^ 2 - B * ‖z - b‖ ^ 2)

private lemma integral_gaussPair {A B : ℝ} (hB : 0 ≤ B) (h : 0 < A + B)
    (a b : Plane) :
    ∫ z, gaussPair A B a b z = π / (A + B) * exp (-(A * B / (A + B)) * ‖a - b‖ ^ 2) := by
  set m : Plane := a + (B / (A + B)) • (b - a)
  have key : ∀ z : Plane, gaussPair A B a b z =
      exp (-(A + B) * ‖z - m‖ ^ 2) * exp (-(A * B / (A + B)) * ‖a - b‖ ^ 2) := by
    intro z
    rw [gaussPair, ← exp_add]
    congr 1
    have e1 : z - b = (z - a) - (b - a) := by abel
    have e2 : z - m = (z - a) - (B / (A + B)) • (b - a) := by simp only [m]; abel
    have e3 : a - b = -(b - a) := by abel
    rw [e1, e2, e3, norm_neg, norm_sub_sq_real (z - a) (b - a),
      norm_sub_sq_real (z - a) ((B / (A + B)) • (b - a)), norm_smul, inner_smul_right,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB h.le)]
    field_simp
    ring
  simp_rw [key]
  rw [integral_mul_const, integral_exp_neg_mul_sq_norm_sub h m]

private lemma integrable_gaussPair {A B : ℝ} (hB : 0 ≤ B) (h : 0 < A + B)
    (a b : Plane) : Integrable (gaussPair A B a b) := by
  by_contra hni
  have h1 := integral_undef hni
  rw [integral_gaussPair hB h] at h1
  have : 0 < π / (A + B) * exp (-(A * B / (A + B)) * ‖a - b‖ ^ 2) := by positivity
  linarith

private lemma integral_gaussianParentLaw_exp {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (z y : Plane) :
    ∫ w, exp (-s * (‖w - y‖ ^ 2 / (4 * θ ^ 2))) ∂gaussianParentLaw θ z =
      2 / (2 + s) * exp (-(s / (2 * θ ^ 2 * (2 + s))) * ‖z - y‖ ^ 2) := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  rw [gaussianParentLaw, integral_withDensity_eq_integral_toReal_smul₀
    (by unfold parentalDensity; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpt : ∀ w, (ENNReal.ofReal (parentalDensity θ z w)).toReal •
      exp (-s * (‖w - y‖ ^ 2 / (4 * θ ^ 2))) =
      (2 * π * θ ^ 2)⁻¹ * gaussPair (2 * θ ^ 2)⁻¹ (s / (4 * θ ^ 2)) z y w := by
    intro w
    rw [ENNReal.toReal_ofReal (by unfold parentalDensity; positivity), smul_eq_mul,
      parentalDensity, gaussPair, mul_assoc, ← exp_add, norm_sub_rev z w]
    congr 2
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussPair (by positivity) (by positivity)]
  rw [show (2 * θ ^ 2)⁻¹ * (s / (4 * θ ^ 2)) / ((2 * θ ^ 2)⁻¹ + s / (4 * θ ^ 2)) =
    s / (2 * θ ^ 2 * (2 + s)) by field_simp; ring]
  field_simp
  ring

private lemma integral_gaussianParentLaw_exp' {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (z x : Plane) :
    ∫ w, exp (-s * (‖x - w‖ ^ 2 / (4 * θ ^ 2))) ∂gaussianParentLaw θ z =
      2 / (2 + s) * exp (-(s / (2 * θ ^ 2 * (2 + s))) * ‖z - x‖ ^ 2) := by
  simp_rw [norm_sub_rev x]
  exact integral_gaussianParentLaw_exp hθ hs z x

/-- **Survival-restricted exponential test function.** `f_s = e^{-s Z} 𝟙{not coalesced}` with
`Z = D / (4θ²)`; its integral against the law at time `t` is `𝓜_t(s)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eq. (30). -/
noncomputable def laplaceTest (θ s : ℝ) : PairState → ℝ :=
  notCoalesced.indicator fun st => exp (-s * (pairSqDist st / (4 * θ ^ 2)))

/-- **Generator of the Gaussian SLFV pair on the exponential test functions.** With exactly
Gaussian parental jumps (`gaussianParentLaw θ`), `θ ≠ 0`, `s ≥ 0` and `Δ = 2π θ² u₀`,
`L f_s = 2Δλ (f_{s/(1+s)} / (1+s) - f_s - 2u₀ f_{1+s/(3s+4)} / (3s+4)) + (Δλu₀/2) f_{1+s}`
on every pair state (both sides vanish at the coalesced state).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (36)–(37) and Appendix, with `u₀` kept general. -/
theorem pairGenerator_gaussianParentLaw_laplaceTest (lam u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) :
    pairGenerator lam u₀ θ (gaussianParentLaw θ) (laplaceTest θ s) = fun st =>
      2 * (2 * π * θ ^ 2 * u₀) * lam *
          (laplaceTest θ (s / (1 + s)) st / (1 + s) - laplaceTest θ s st -
            2 * u₀ * laplaceTest θ (1 + s / (3 * s + 4)) st / (3 * s + 4)) +
        2 * π * θ ^ 2 * u₀ * lam * u₀ / 2 * laplaceTest θ (1 + s) st := by
  have hin : ∀ p : Plane × Plane, (Sum.inl p : PairState) ∈ notCoalesced := fun p => ⟨p, rfl⟩
  have hout : (Sum.inr () : PairState) ∉ notCoalesced := by rintro ⟨p, hp⟩; cases hp
  have hθ2 : 0 < θ ^ 2 := by positivity
  funext st
  rcases st with ⟨x, y⟩ | ⟨⟩
  swap
  · simp [pairGenerator, laplaceTest, Set.indicator_of_notMem hout]
  simp only [pairGenerator, laplaceTest, Set.indicator_of_mem (hin _), Set.indicator_of_notMem hout,
    pairSqDist, Sum.elim_inl, integral_gaussianParentLaw_exp hθ hs,
    integral_gaussianParentLaw_exp' hθ hs]
  set α : ℝ := (2 * θ ^ 2)⁻¹ with hα
  set γ : ℝ := s / (2 * θ ^ 2 * (2 + s)) with hγ
  set c : ℝ := 2 / (2 + s) with hc
  set f : ℝ := exp (-s * (‖x - y‖ ^ 2 / (4 * θ ^ 2))) with hf
  have hα0 : 0 < α := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hpt : ∀ z, gaussianImpact u₀ θ x z * (1 - gaussianImpact u₀ θ y z) *
        (c * exp (-γ * ‖z - y‖ ^ 2) - f) +
      (1 - gaussianImpact u₀ θ x z) * gaussianImpact u₀ θ y z *
        (c * exp (-γ * ‖z - x‖ ^ 2) - f) +
      gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z * (0 - f) =
      u₀ * c * gaussPair α γ x y z - u₀ ^ 2 * c * gaussPair α (α + γ) x y z +
        u₀ * c * gaussPair α γ y x z - u₀ ^ 2 * c * gaussPair α (α + γ) y x z -
        f * u₀ * gaussPair α 0 x x z - f * u₀ * gaussPair α 0 y y z +
        f * u₀ ^ 2 * gaussPair α α x y z := by
    intro z
    have ex : gaussianImpact u₀ θ x z = u₀ * exp (-α * ‖z - x‖ ^ 2) := by
      rw [gaussianImpact, norm_sub_rev x z, hα]; congr 2; field_simp
    have ey : gaussianImpact u₀ θ y z = u₀ * exp (-α * ‖z - y‖ ^ 2) := by
      rw [gaussianImpact, norm_sub_rev y z, hα]; congr 2; field_simp
    have g1 : gaussPair α γ x y z = exp (-α * ‖z - x‖ ^ 2) * exp (-γ * ‖z - y‖ ^ 2) := by
      rw [gaussPair, ← exp_add]; ring_nf
    have g2 : gaussPair α (α + γ) x y z =
        exp (-α * ‖z - x‖ ^ 2) * exp (-α * ‖z - y‖ ^ 2) * exp (-γ * ‖z - y‖ ^ 2) := by
      rw [gaussPair, ← exp_add, ← exp_add]; ring_nf
    have g3 : gaussPair α γ y x z = exp (-α * ‖z - y‖ ^ 2) * exp (-γ * ‖z - x‖ ^ 2) := by
      rw [gaussPair, ← exp_add]; ring_nf
    have g4 : gaussPair α (α + γ) y x z =
        exp (-α * ‖z - y‖ ^ 2) * exp (-α * ‖z - x‖ ^ 2) * exp (-γ * ‖z - x‖ ^ 2) := by
      rw [gaussPair, ← exp_add, ← exp_add]; ring_nf
    have g5 : gaussPair α 0 x x z = exp (-α * ‖z - x‖ ^ 2) := by
      rw [gaussPair]; ring_nf
    have g6 : gaussPair α 0 y y z = exp (-α * ‖z - y‖ ^ 2) := by
      rw [gaussPair]; ring_nf
    have g7 : gaussPair α α x y z = exp (-α * ‖z - x‖ ^ 2) * exp (-α * ‖z - y‖ ^ 2) := by
      rw [gaussPair, ← exp_add]; ring_nf
    rw [ex, ey, g1, g2, g3, g4, g5, g6, g7]
    ring
  simp_rw [hpt]
  have h1 : 0 < α + γ := by linarith
  have h2 : 0 ≤ α + γ := h1.le
  have h3 : 0 < α + (α + γ) := by linarith
  have h4 : 0 < α + 0 := by linarith
  have h5 : 0 < α + α := by linarith
  have i1 := (integrable_gaussPair hγ0 h1 x y).const_mul (u₀ * c)
  have i2 := (integrable_gaussPair h2 h3 x y).const_mul (u₀ ^ 2 * c)
  have i3 := (integrable_gaussPair hγ0 h1 y x).const_mul (u₀ * c)
  have i4 := (integrable_gaussPair h2 h3 y x).const_mul (u₀ ^ 2 * c)
  have i5 := (integrable_gaussPair le_rfl h4 x x).const_mul (f * u₀)
  have i6 := (integrable_gaussPair le_rfl h4 y y).const_mul (f * u₀)
  have i7 := (integrable_gaussPair hα0.le h5 x y).const_mul (f * u₀ ^ 2)
  set T1 : Plane → ℝ := fun z => u₀ * c * gaussPair α γ x y z
  set T2 : Plane → ℝ := fun z => u₀ ^ 2 * c * gaussPair α (α + γ) x y z
  set T3 : Plane → ℝ := fun z => u₀ * c * gaussPair α γ y x z
  set T4 : Plane → ℝ := fun z => u₀ ^ 2 * c * gaussPair α (α + γ) y x z
  set T5 : Plane → ℝ := fun z => f * u₀ * gaussPair α 0 x x z
  set T6 : Plane → ℝ := fun z => f * u₀ * gaussPair α 0 y y z
  set T7 : Plane → ℝ := fun z => f * u₀ ^ 2 * gaussPair α α x y z
  have j2 : Integrable fun z => T1 z - T2 z := i1.sub i2
  have j3 : Integrable fun z => T1 z - T2 z + T3 z := j2.add i3
  have j4 : Integrable fun z => T1 z - T2 z + T3 z - T4 z := j3.sub i4
  have j5 : Integrable fun z => T1 z - T2 z + T3 z - T4 z - T5 z := j4.sub i5
  have j6 : Integrable fun z => T1 z - T2 z + T3 z - T4 z - T5 z - T6 z := j5.sub i6
  have hsplit : ∫ z, (T1 z - T2 z + T3 z - T4 z - T5 z - T6 z + T7 z) =
      (∫ z, T1 z) - (∫ z, T2 z) + (∫ z, T3 z) - (∫ z, T4 z) - (∫ z, T5 z) - (∫ z, T6 z) +
        ∫ z, T7 z := by
    rw [integral_add j6 i7, integral_sub j5 i6, integral_sub j4 i5, integral_sub j3 i4,
      integral_add j2 i3, integral_sub i1 i2]
  rw [hsplit]
  simp only [T1, T2, T3, T4, T5, T6, T7, integral_const_mul]
  rw [integral_gaussPair hγ0 h1, integral_gaussPair h2 h3, integral_gaussPair hγ0 h1 y x,
    integral_gaussPair h2 h3 y x, integral_gaussPair le_rfl h4, integral_gaussPair le_rfl h4 y y,
    integral_gaussPair hα0.le h5, norm_sub_rev y x]
  have k1 : α * γ / (α + γ) = s / (1 + s) / (4 * θ ^ 2) := by
    rw [hα, hγ]; field_simp; ring
  have k2 : α * (α + γ) / (α + (α + γ)) = (1 + s / (3 * s + 4)) / (4 * θ ^ 2) := by
    rw [hα, hγ]; field_simp; ring
  have k3 : α * α / (α + α) = 1 / (4 * θ ^ 2) := by
    rw [hα]; field_simp; ring
  have hfe : f * exp (-(1 / (4 * θ ^ 2)) * ‖x - y‖ ^ 2) =
      exp (-(1 + s) * (‖x - y‖ ^ 2 / (4 * θ ^ 2))) := by
    rw [hf, ← exp_add]; congr 1; ring
  rw [k1, k2, k3]
  simp only [mul_zero, zero_div, neg_zero, zero_mul, exp_zero, mul_one, add_zero]
  rw [show exp (-(s / (1 + s) / (4 * θ ^ 2)) * ‖x - y‖ ^ 2) =
      exp (-(s / (1 + s)) * (‖x - y‖ ^ 2 / (4 * θ ^ 2))) by congr 1; ring,
    show exp (-((1 + s / (3 * s + 4)) / (4 * θ ^ 2)) * ‖x - y‖ ^ 2) =
      exp (-(1 + s / (3 * s + 4)) * (‖x - y‖ ^ 2 / (4 * θ ^ 2))) by congr 1; ring,
    show f * u₀ ^ 2 * (π / (α + α) * exp (-(1 / (4 * θ ^ 2)) * ‖x - y‖ ^ 2)) =
      u₀ ^ 2 * (π / (α + α)) * (f * exp (-(1 / (4 * θ ^ 2)) * ‖x - y‖ ^ 2)) by ring, hfe]
  rw [hα, hγ, hc]
  field_simp
  ring

private lemma pairSqDist_nonneg (st : PairState) : 0 ≤ pairSqDist st := by
  rcases st with p | _ <;> simp [pairSqDist]

private lemma measurable_laplaceTest (θ s : ℝ) : Measurable (laplaceTest θ s) :=
  (Real.measurable_exp.comp ((measurable_pairSqDist.div_const _).const_mul (-s))).indicator
    measurableSet_notCoalesced

private lemma abs_laplaceTest_le (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) (st : PairState) :
    |laplaceTest θ s st| ≤ 1 := by
  unfold laplaceTest
  by_cases h : st ∈ notCoalesced
  · rw [Set.indicator_of_mem h, abs_of_pos (exp_pos _), exp_le_one_iff]
    have : 0 ≤ pairSqDist st / (4 * θ ^ 2) := div_nonneg (pairSqDist_nonneg st) (by positivity)
    nlinarith
  · simp [Set.indicator_of_notMem h]

private lemma integral_laplaceTest (θ s : ℝ) (ν : Measure PairState) :
    ∫ st, laplaceTest θ s st ∂ν =
      survivalMGF ν (fun st => pairSqDist st / (4 * θ ^ 2)) notCoalesced s := by
  rw [laplaceTest, integral_indicator measurableSet_notCoalesced, survivalMGF_eq]

/-- **Right-hand side of the exact Laplace-transform equation.** For a function `M` of `s` and
`Δ = 2π θ² u₀`: `2Δλ (M(s/(1+s)) / (1+s) - M(s) - 2u₀ M(1 + s/(3s+4)) / (3s+4)) + (Δλu₀/2) M(1+s)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (36)–(37), with `u₀` kept general. -/
noncomputable def laplaceRHS (lam u₀ θ : ℝ) (M : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * (2 * π * θ ^ 2 * u₀) * lam *
      (M (s / (1 + s)) / (1 + s) - M s - 2 * u₀ * M (1 + s / (3 * s + 4)) / (3 * s + 4)) +
    2 * π * θ ^ 2 * u₀ * lam * u₀ / 2 * M (1 + s)

private lemma integral_pairGenerator_laplaceTest (lam u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (ν : Measure PairState) [IsProbabilityMeasure ν] :
    ∫ st, pairGenerator lam u₀ θ (gaussianParentLaw θ) (laplaceTest θ s) st ∂ν =
      laplaceRHS lam u₀ θ
        (survivalMGF ν (fun st => pairSqDist st / (4 * θ ^ 2)) notCoalesced) s := by
  have hI : ∀ r, 0 ≤ r → Integrable (laplaceTest θ r) ν := fun r hr =>
    Integrable.of_bound (measurable_laplaceTest θ r).aestronglyMeasurable 1
      (ae_of_all _ fun st => by simpa [Real.norm_eq_abs] using abs_laplaceTest_le θ hr st)
  have h1 : 0 ≤ s / (1 + s) := by positivity
  have h3 : 0 ≤ 1 + s / (3 * s + 4) := by positivity
  have h4 : 0 ≤ 1 + s := by positivity
  set a := s / (1 + s)
  set b := 1 + s / (3 * s + 4)
  have e1 : Integrable (fun st => laplaceTest θ a st / (1 + s) - laplaceTest θ s st) ν :=
    ((hI a h1).div_const _).sub (hI s hs)
  have e2 : Integrable (fun st => 2 * u₀ * laplaceTest θ b st / (3 * s + 4)) ν :=
    ((hI b h3).const_mul _).div_const _
  have e3 : Integrable (fun st => laplaceTest θ a st / (1 + s) - laplaceTest θ s st -
      2 * u₀ * laplaceTest θ b st / (3 * s + 4)) ν := e1.sub e2
  rw [pairGenerator_gaussianParentLaw_laplaceTest lam u₀ hθ hs,
    integral_add (e3.const_mul _) ((hI _ h4).const_mul _), integral_const_mul, integral_const_mul,
    integral_sub e1 e2, integral_sub ((hI a h1).div_const _) (hI s hs), integral_div,
    integral_div, integral_const_mul]
  simp only [integral_laplaceTest, laplaceRHS, a, b]

/-- **Exact Laplace-transform equation of the Gaussian SLFV pair, integrated form.** Let `κ` be
the transition laws of the lineage pair with exactly Gaussian parental jumps
(`gaussianParentLaw θ`, `θ ≠ 0`) started from `x₀, y₀`, and `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]`
with `Z = D / (4θ²)`. For `s ≥ 0` and `t ≥ 0`,
`𝓜_t(s) = e^{-s ‖x₀ - y₀‖² / (4θ²)} + ∫_0^t laplaceRHS(𝓜_u)(s) du`, where
`laplaceRHS(M)(s) = 2Δλ (M(s/(1+s))/(1+s) - M(s) - 2u₀ M(1+s/(3s+4))/(3s+4)) + (Δλu₀/2) M(1+s)`
and `Δ = 2π θ² u₀`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (30) and (36)–(37), with `u₀` kept general. -/
theorem IsPairTransitionFamily.survivalMGF_eq_add_integral {lam u₀ θ : ℝ} (hθ : θ ≠ 0)
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ)) (.inl (x₀, y₀)) κ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivalMGF (κ t) (fun st => pairSqDist st / (4 * θ ^ 2)) notCoalesced s =
      exp (-s * (‖x₀ - y₀‖ ^ 2 / (4 * θ ^ 2))) + ∫ u in 0..t,
        laplaceRHS lam u₀ θ (survivalMGF (κ u) (fun st => pairSqDist st / (4 * θ ^ 2))
          notCoalesced) s := by
  have hLm : Measurable (pairGenerator lam u₀ θ (gaussianParentLaw θ) (laplaceTest θ s)) := by
    rw [pairGenerator_gaussianParentLaw_laplaceTest lam u₀ hθ hs]
    have := measurable_laplaceTest θ
    fun_prop
  have h := (hκ.dynkin _ (measurable_laplaceTest θ s) ⟨1, abs_laplaceTest_le θ hs⟩ hLm t ht).2
  have hpt : ∀ u, ∫ st, pairGenerator lam u₀ θ (gaussianParentLaw θ) (laplaceTest θ s) st ∂κ u =
      laplaceRHS lam u₀ θ (survivalMGF (κ u) (fun st => pairSqDist st / (4 * θ ^ 2))
        notCoalesced) s := fun u => by
    have := hκ.isProbabilityMeasure u
    exact integral_pairGenerator_laplaceTest lam u₀ hθ hs (κ u)
  simp only [hpt, integral_laplaceTest] at h
  rw [h]
  simp [laplaceTest, Set.indicator_of_mem (show (Sum.inl (x₀, y₀) : PairState) ∈ notCoalesced
    from ⟨_, rfl⟩), pairSqDist]

private lemma IsPairTransitionFamily.intervalIntegrable_laplaceRHS {lam u₀ θ : ℝ} (hθ : θ ≠ 0)
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ)) (.inl (x₀, y₀)) κ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => laplaceRHS lam u₀ θ (survivalMGF (κ u)
      (fun st => pairSqDist st / (4 * θ ^ 2)) notCoalesced) s) volume 0 t := by
  have hLm : Measurable (pairGenerator lam u₀ θ (gaussianParentLaw θ) (laplaceTest θ s)) := by
    rw [pairGenerator_gaussianParentLaw_laplaceTest lam u₀ hθ hs]
    have := measurable_laplaceTest θ
    fun_prop
  have h := (hκ.dynkin _ (measurable_laplaceTest θ s) ⟨1, abs_laplaceTest_le θ hs⟩ hLm t ht).1
  refine h.congr fun u _ => ?_
  have := hκ.isProbabilityMeasure u
  exact integral_pairGenerator_laplaceTest lam u₀ hθ hs (κ u)

private lemma IsPairTransitionFamily.continuousAt_survivalMGF {lam u₀ θ : ℝ} (hθ : θ ≠ 0)
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ)) (.inl (x₀, y₀)) κ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ContinuousAt (fun u => survivalMGF (κ u) (fun st => pairSqDist st / (4 * θ ^ 2))
      notCoalesced s) t := by
  have hI := hκ.intervalIntegrable_laplaceRHS hθ hs (t := t + 1) (by linarith)
  have hprim := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  rw [uIcc_of_le (by linarith)] at hprim
  have hc := (hprim.continuousAt (Icc_mem_nhds ht (by linarith))).const_add
    (exp (-s * (‖x₀ - y₀‖ ^ 2 / (4 * θ ^ 2))))
  refine hc.congr ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (hκ.survivalMGF_eq_add_integral hθ hs (le_of_lt hu)).symm

/-- **Exact Laplace-transform equation of the Gaussian SLFV pair.** Let `κ` be the transition
laws of the lineage pair with exactly Gaussian parental jumps (`gaussianParentLaw θ`, `θ ≠ 0`)
started from `x₀, y₀`, and `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]` with `Z = D / (4θ²)`. For `s ≥ 0`
and `t > 0`, `t ↦ 𝓜_t(s)` is differentiable at `t` with
`∂_t 𝓜_t(s) = 2Δλ (𝓜_t(s/(1+s))/(1+s) - 𝓜_t(s) - 2u₀ 𝓜_t(1+s/(3s+4))/(3s+4)) + (Δλu₀/2) 𝓜_t(1+s)`
and `Δ = 2π θ² u₀`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (36)–(37), with `u₀` kept general. -/
theorem IsPairTransitionFamily.hasDerivAt_survivalMGF {lam u₀ θ : ℝ} (hθ : θ ≠ 0)
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ)) (.inl (x₀, y₀)) κ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    HasDerivAt (fun u => survivalMGF (κ u) (fun st => pairSqDist st / (4 * θ ^ 2)) notCoalesced s)
      (laplaceRHS lam u₀ θ (survivalMGF (κ t) (fun st => pairSqDist st / (4 * θ ^ 2))
        notCoalesced) s) t := by
  set Z : PairState → ℝ := fun st => pairSqDist st / (4 * θ ^ 2)
  have hcont : ∀ r, 0 ≤ r → ∀ t', 0 < t' →
      ContinuousAt (fun u => survivalMGF (κ u) Z notCoalesced r) t' := fun r hr t' ht' =>
    hκ.continuousAt_survivalMGF hθ hr ht'
  have h1 : 0 ≤ s / (1 + s) := by positivity
  have h3 : 0 ≤ 1 + s / (3 * s + 4) := by positivity
  have h4 : 0 ≤ 1 + s := by positivity
  have hRHS : ∀ t', 0 < t' →
      ContinuousAt (fun u => laplaceRHS lam u₀ θ (survivalMGF (κ u) Z notCoalesced) s) t' := by
    intro t' ht'
    have c1 := hcont _ h1 t' ht'
    have c2 := hcont _ hs t' ht'
    have c3 := hcont _ h3 t' ht'
    have c4 := hcont _ h4 t' ht'
    unfold laplaceRHS
    exact (((c1.div_const _).sub c2).sub ((c3.const_mul _).div_const _)).const_mul _ |>.add
      (c4.const_mul _)
  have hmeas : StronglyMeasurableAtFilter
      (fun u => laplaceRHS lam u₀ θ (survivalMGF (κ u) Z notCoalesced) s) (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun t' ht' => (hRHS t' ht').continuousWithinAt) t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hκ.intervalIntegrable_laplaceRHS hθ hs ht.le) hmeas (hRHS t ht)).const_add
    (exp (-s * (‖x₀ - y₀‖ ^ 2 / (4 * θ ^ 2))))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact hκ.survivalMGF_eq_add_integral hθ hs (le_of_lt hu)

/-! ### Bounded habitats: the pair process -/

/-- **Generator of the SLFV lineage pair on a habitat.** As `pairGenerator`, with event centres
restricted to a habitat `A ⊆ ℝ²` (events at rate `λ` per unit area of `A`):
`L_A f(x, y) = λ ∫_A [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))`
`  + p(x,z) p(y,z) (f(∂) - f(x, y))] dz`, and `L_A f(∂) = 0`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (4)–(10). -/
noncomputable def pairGeneratorOn (A : Set Plane) (lam u₀ θ : ℝ)
    (parent : Plane → Measure Plane) (f : PairState → ℝ) : PairState → ℝ
  | .inl (x, y) => lam * ∫ z in A,
      (gaussianImpact u₀ θ x z * (1 - gaussianImpact u₀ θ y z) *
          ((∫ w, f (.inl (w, y)) ∂parent z) - f (.inl (x, y))) +
        (1 - gaussianImpact u₀ θ x z) * gaussianImpact u₀ θ y z *
          ((∫ w, f (.inl (x, w)) ∂parent z) - f (.inl (x, y))) +
        gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z * (f (.inr ()) - f (.inl (x, y))))
  | .inr _ => 0

/-- **Pair coalescence rate on a habitat.** `ρ_A(x, y) = λ ∫_A p(x, z) p(y, z) dz` for a pair at
`x, y`, and `0` at the coalesced state.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eq. (10). -/
noncomputable def habitatPairRate (A : Set Plane) (lam u₀ θ : ℝ) : PairState → ℝ :=
  Sum.elim (fun p => lam * ∫ z in A, gaussianImpact u₀ θ p.1 z * gaussianImpact u₀ θ p.2 z)
    fun _ => 0

/-- **The habitat generator kills the pair at the habitat coalescence rate.** For probability
parental laws, `L_A 𝟙{not coalesced} = -ρ_A` on the not-yet-coalesced states and `0` at the
cemetery.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 2, Eqs. (5), (8) and (10). -/
theorem pairGeneratorOn_indicator_notCoalesced (A : Set Plane) (lam u₀ θ : ℝ)
    {parent : Plane → Measure Plane} (hparent : ∀ z, IsProbabilityMeasure (parent z)) :
    pairGeneratorOn A lam u₀ θ parent (notCoalesced.indicator 1) = fun s =>
      -notCoalesced.indicator (habitatPairRate A lam u₀ θ) s := by
  have hin : ∀ p : Plane × Plane, (Sum.inl p : PairState) ∈ notCoalesced := fun p => ⟨p, rfl⟩
  have hout : (Sum.inr () : PairState) ∉ notCoalesced := by rintro ⟨p, hp⟩; cases hp
  have hone : ∀ z, ∫ _w, (1 : ℝ) ∂parent z = 1 := fun z => by
    have := hparent z; simp
  funext s
  rcases s with ⟨x, y⟩ | ⟨⟩
  · simp only [pairGeneratorOn, Set.indicator_of_mem (hin _), Set.indicator_of_notMem hout,
      Pi.one_apply, hone, sub_self, mul_zero, zero_add, zero_sub, mul_neg, mul_one]
    rw [integral_neg, mul_neg]
    rfl
  · simp [pairGeneratorOn, Set.indicator_of_notMem hout]

private lemma gaussianImpact_mul_eq (u₀ θ : ℝ) (x y z : Plane) :
    gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z =
      u₀ ^ 2 * (exp (-‖x - z‖ ^ 2 / (2 * θ ^ 2)) * exp (-‖y - z‖ ^ 2 / (2 * θ ^ 2))) := by
  unfold gaussianImpact; ring

private lemma integrable_gaussianImpact_mul (u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) (x y : Plane) :
    Integrable fun z => gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z := by
  by_cases hu : u₀ = 0
  · simp [gaussianImpact, hu]
  · by_contra hni
    have h1 := integral_undef hni
    rw [integral_gaussianImpact_mul_gaussianImpact u₀ hθ] at h1
    have : 0 < π * θ ^ 2 * u₀ ^ 2 * exp (-‖x - y‖ ^ 2 / (4 * θ ^ 2)) := by positivity
    linarith

private lemma measurable_habitatPairRate (A : Set Plane) (lam u₀ θ : ℝ) :
    Measurable (habitatPairRate A lam u₀ θ) := by
  have hF : Measurable fun q : (Plane × Plane) × Plane =>
      gaussianImpact u₀ θ q.1.1 q.2 * gaussianImpact u₀ θ q.1.2 q.2 := by
    unfold gaussianImpact; fun_prop
  exact Measurable.sumElim ((hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict A)).measurable.const_mul lam) measurable_const

private lemma habitatPairRate_nonneg (A : Set Plane) {lam : ℝ} (hlam : 0 ≤ lam) (u₀ θ : ℝ)
    (s : PairState) : 0 ≤ habitatPairRate A lam u₀ θ s := by
  rcases s with ⟨x, y⟩ | _
  · refine mul_nonneg hlam (integral_nonneg fun z => ?_)
    rw [gaussianImpact_mul_eq]; positivity
  · simp [habitatPairRate]

private lemma habitatPairRate_le (A : Set Plane) {lam : ℝ} (hlam : 0 ≤ lam) (u₀ : ℝ) {θ : ℝ}
    (hθ : θ ≠ 0) (s : PairState) : habitatPairRate A lam u₀ θ s ≤ π * θ ^ 2 * u₀ ^ 2 * lam := by
  rcases s with ⟨x, y⟩ | _
  · change lam * ∫ z in A, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z ≤ _
    calc lam * ∫ z in A, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z
        ≤ lam * ∫ z, gaussianImpact u₀ θ x z * gaussianImpact u₀ θ y z :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral
            (integrable_gaussianImpact_mul u₀ hθ x y) (ae_of_all _ fun z => by
              simp only [Pi.zero_apply]; rw [gaussianImpact_mul_eq]; positivity)) hlam
      _ = π * θ ^ 2 * u₀ ^ 2 * lam * exp (-‖x - y‖ ^ 2 / (4 * θ ^ 2)) := by
          rw [integral_gaussianImpact_mul_gaussianImpact u₀ hθ]; ring
      _ ≤ π * θ ^ 2 * u₀ ^ 2 * lam := by
          have h1 : exp (-‖x - y‖ ^ 2 / (4 * θ ^ 2)) ≤ 1 := by
            rw [exp_le_one_iff, neg_div]
            exact neg_nonpos.2 (div_nonneg (by positivity) (by positivity))
          have h2 : 0 ≤ π * θ ^ 2 * u₀ ^ 2 * lam := by positivity
          simpa using mul_le_mul_of_nonneg_left h1 h2
  · change (0 : ℝ) ≤ _
    positivity

/-- **Hazard representation on a bounded habitat.** Let `A` be a habitat of finite positive area
`|A|`, `λ ≥ 0`, `θ ≠ 0`, and `κ` transition laws of the lineage pair on `A` started from
positions `x₀, y₀` (generator `pairGeneratorOn A`, any probability parental laws). With `Z`
uniform on `A`, independent of the lineages, for `t ≥ 0`
`log Pr(T₀ > t) = -∫_0^t E[λ |A| u₀² exp(-(‖X_u - Z‖² + ‖Y_u - Z‖²) / (2θ²)) | T₀ > u] du`,
where the inner expectation over `Z` is `uniformPairHitProbability` (the source's Eq. (26),
with the factor `|A|` that its Eqs. (5), (8) and (10) require).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.3, Eqs. (25)–(26); Section 2, Eqs. (5), (8) and (10). -/
theorem IsPairTransitionFamily.log_survival_eq_neg_integral_habitat {A : Set Plane}
    (h0 : volume A ≠ 0) (htop : volume A ≠ ∞) {lam u₀ θ : ℝ} (hlam : 0 ≤ lam) (hθ : θ ≠ 0)
    {parent : Plane → Measure Plane} (hparent : ∀ z, IsProbabilityMeasure (parent z))
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGeneratorOn A lam u₀ θ parent) (.inl (x₀, y₀)) κ)
    {t : ℝ} (ht : 0 ≤ t) :
    log ((κ t).real notCoalesced) = -∫ u in 0..t,
      (∫ s in notCoalesced, Sum.elim
          (fun p => lam * volume.real A * uniformPairHitProbability u₀ θ A p.1 p.2)
          (fun _ => 0) s ∂κ u) /
        (κ u).real notCoalesced := by
  have hrate : habitatPairRate A lam u₀ θ = Sum.elim
      (fun p => lam * volume.real A * uniformPairHitProbability u₀ θ A p.1 p.2)
      (fun _ => 0) := by
    funext s
    rcases s with ⟨x, y⟩ | _
    · exact (lam_mul_area_mul_uniformPairHitProbability lam u₀ θ h0 htop x y).symm
    · rfl
  have h := hκ.survival_eq_exp_of_rate ⟨_, rfl⟩ (c := π * θ ^ 2 * u₀ ^ 2 * lam)
    (by positivity) (measurable_habitatPairRate A lam u₀ θ)
    (habitatPairRate_nonneg A hlam u₀ θ) (habitatPairRate_le A hlam u₀ hθ)
    (pairGeneratorOn_indicator_notCoalesced A lam u₀ θ hparent) ht
  rw [h, log_exp, hrate]

/-! ### The non-coalescing pair process -/

/-- **Generator of the non-coalescing lineage pair.** The first stage of the source's two-stage
description: the pair moves by the single-lineage jumps of `pairGenerator` only, events hitting
both lineages being discarded, so that every retained event moves exactly one lineage:
`L₀ f(x, y) = λ ∫ [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))] dz`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2 (first stage), Eqs. (15)–(16). -/
noncomputable def nonCoalescingGenerator (lam u₀ θ : ℝ) (parent : Plane → Measure Plane)
    (f : Plane × Plane → ℝ) (p : Plane × Plane) : ℝ :=
  lam * ∫ z,
    (gaussianImpact u₀ θ p.1 z * (1 - gaussianImpact u₀ θ p.2 z) *
        ((∫ w, f (w, p.2) ∂parent z) - f p) +
      (1 - gaussianImpact u₀ θ p.1 z) * gaussianImpact u₀ θ p.2 z *
        ((∫ w, f (p.1, w) ∂parent z) - f p))

section NonCoalescing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Non-coalescing lineage pair process.** `Y_t ∈ ℝ² × ℝ²` is jointly measurable in time and
outcome, adapted to `ℱ`, starts from `(x₀, y₀)`, and solves the martingale problem of
`nonCoalescingGenerator`: for every bounded measurable `f` with `L₀ f` measurable and
`0 ≤ s ≤ t`, `E[f(Y_t) - ∫_s^t L₀ f(Y_u) du | ℱ_s] = f(Y_s)` almost surely.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2 (first stage). -/
structure IsNonCoalescingPairProcess (lam u₀ θ : ℝ) (parent : Plane → Measure Plane)
    (x₀ y₀ : Plane) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (Y : ℝ → Ω → Plane × Plane) :
    Prop where
  /-- The process is jointly measurable in outcome and time. -/
  measurable : Measurable fun q : Ω × ℝ => Y q.2 q.1
  /-- The process is adapted. -/
  adapted : ∀ t, Measurable[ℱ t] (Y t)
  /-- The process starts from `(x₀, y₀)`. -/
  start : ∀ ω, Y 0 ω = (x₀, y₀)
  /-- Martingale problem of the non-coalescing generator. -/
  martingale : ∀ f : Plane × Plane → ℝ, Measurable f → (∃ C, ∀ p, |f p| ≤ C) →
    Measurable (nonCoalescingGenerator lam u₀ θ parent f) → ∀ s t, 0 ≤ s → s ≤ t →
      μ[fun ω => f (Y t ω) - ∫ u in s..t, nonCoalescingGenerator lam u₀ θ parent f (Y u ω) |
        ℱ s] =ᵐ[μ] fun ω => f (Y s ω)

end NonCoalescing

end Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence
