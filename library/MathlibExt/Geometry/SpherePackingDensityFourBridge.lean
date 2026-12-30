/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicPackingDensity
public import MathlibExt.Geometry.PeriodicApproximation

/-!
# From the Cohn–Elkies bound for periodic packings to the four-dimensional density bounds

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1, Appendix A and Table 3.

`PeriodicPackingDensity.upperDensity_le_of_isPeriodic_cohnElkies` bounds the upper density of a
periodic packing of radius `ρ` by `vol(B_ρ) · Re f(0) / Re 𝓕 f(0)` for any Schwartz `f` with
`Re f ≤ 0` outside the ball of radius `2ρ` and `Re 𝓕 f ≥ 0`. This file joins that bound to the
statements of `SpherePackingDensityFourWanted`:

* `upperDensity_le_of_cohnElkiesCert`: rescaling `f` from minimal distance `1` to `2ρ`
  (`fourier_comp_continuousLinearEquiv`, determinant `(2ρ)⁻⁴`), a unit-distance certificate of
  ratio `Re f(0) / Re 𝓕 f(0) ≤ 16δ` bounds every periodic packing by `(π²/2) · δ`; a packing with
  no centres has density `0`.
* `spherePackingDensity4_le_of_cohnElkiesCert`: with `periodicApproximation` this bounds `Δ₄`.
* `upperBound_CE2003_new_of`, `upperBound_CE2003_Rogers_of`: the two Table 3 bounds of the
  Wanted file, from the two inputs below.

By CE2003 Theorem 3.1, a certificate satisfying `CohnElkiesCert4 δ` bounds the centre
density of packings in `ℝ⁴` by `δ` (balls of radius `1/2` have volume `vol(B₁)/16`).
This bridge connects two inputs supplied by companion modules:

* `CohnElkiesCert4 (13126 / 100000)`: an explicit auxiliary function in dimension four with
  ratio at most `16 · 0.13126`, proved in `SpherePackingDensityFourCert`;
* `SpherePackingDensityFourWanted.periodicApproximation` (CE2003 Appendix A), proved as
  `periodicApproximation_wanted` in `PeriodicApproximation`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Filter
open MathlibExt.Analysis.Fourier.CohnElkiesLP MathlibExt.Geometry.PeriodicPackingDensity
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped FourierTransform SchwartzMap

noncomputable section

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- **Statement of the Rogers upper bound in dimension four.** The proposition that the sphere
packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all packings
of congruent balls in $\mathbb{R}^4$, satisfies
$\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{13127}{100000}$.

Source: CE2003 Table 3, Rogers center-density upper bound `0.13127`,
converted exactly; displayed `0.647791…` is only an approximation. -/
def upperBound_CE2003_Rogers : Prop :=
  spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13127 : ℝ) / 100000))

/-- **Statement of the Cohn–Elkies upper bound in dimension four.** The proposition that the
sphere packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all
packings of congruent balls in $\mathbb{R}^4$, satisfies
$\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{13126}{100000}$.

Source: CE2003 Table 3, new center-density upper bound `0.13126`,
converted exactly; displayed `0.647742…` is only an approximation. -/
def upperBound_CE2003_new : Prop :=
  spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13126 : ℝ) / 100000))

end MathlibExt.Geometry.SpherePackingDensityFourWanted

namespace MathlibExt.Geometry.SpherePackingDensityFourBridge

/-- **Cohn–Elkies certificate in dimension four at unit distance.** The proposition, for a
real `δ`, that there is a Schwartz function `f : ℝ⁴ → ℂ` with `Re f(y) ≤ 0` whenever
`‖y‖ ≥ 1`, `Re 𝓕 f ≥ 0` everywhere, `Re 𝓕 f(0) > 0`, and `Re f(0) ≤ 16δ · Re 𝓕 f(0)`.

Source: [H. Cohn and N. Elkies, *New upper bounds on sphere packings I* (Theorem 3.1, p. 694,
and Table 3, p. 711)][cohn2003sphere]. -/
def CohnElkiesCert4 (δ : ℝ) : Prop :=
  ∃ f : 𝓢(Space, ℂ), (∀ y : Space, 1 ≤ ‖y‖ → (f y).re ≤ 0) ∧
    (∀ ξ : Space, 0 ≤ (𝓕 (⇑f) ξ).re) ∧ 0 < (𝓕 (⇑f) 0).re ∧
      (f 0).re ≤ 16 * δ * (𝓕 (⇑f) 0).re

/- Scaling by a nonzero real as a continuous linear equivalence of `ℝ⁴`. -/
def scaleEquiv (t : ℝ) (ht : t ≠ 0) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)

theorem scaleEquiv_apply (t : ℝ) (ht : t ≠ 0) (x : Space) : scaleEquiv t ht x = t • x := rfl

/- The covolume of `t • ℤ⁴` is `|t|⁴`. -/
theorem latticeDet_scaleEquiv (t : ℝ) (ht : t ≠ 0) : latticeDet (scaleEquiv t ht) = |t| ^ 4 := by
  have h : (scaleEquiv t ht).toLinearEquiv.toLinearMap = t • LinearMap.id := by
    ext x; simp [scaleEquiv_apply]
  rw [latticeDet, h, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow,
    finrank_euclideanSpace, Fintype.card_fin]

/- A packing with no centres covers nothing, so its upper density is `0`. -/
theorem upperDensity_eq_zero_of_centers_eq_empty {P : Packing} (h : P.centers = ∅) :
    upperDensity P = 0 := by
  have hreg : packingRegion P = ∅ := by simp [packingRegion, h]
  have hfin : ∀ R, centeredRadiusDensity P R = 0 := fun R => by
    simp [centeredRadiusDensity, finiteRadiusDensity, hreg]
  simp [upperDensity, funext hfin]

/- **A unit-distance Cohn–Elkies certificate bounds every periodic packing.** If `f` witnesses
`CohnElkiesCert4 δ`, every periodic packing of congruent balls in `ℝ⁴` has upper density at most
`(π²/2) · δ`. The certificate is rescaled to minimal distance `2ρ` for a packing of radius `ρ`. -/
theorem upperDensity_le_of_cohnElkiesCert {δ : ℝ} (hcert : CohnElkiesCert4 δ) {P : Packing}
    (hP : P.IsPeriodic) :
    upperDensity P ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  rcases P.centers.eq_empty_or_nonempty with hemp | hne
  · rw [upperDensity_eq_zero_of_centers_eq_empty hemp]; exact zero_le
  obtain ⟨f, hf, hFf, hF0, hratio⟩ := hcert
  set ρ := P.radius with hρdef
  have hρ : 0 < ρ := P.radius_pos
  have hs : (2 * ρ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  set A := scaleEquiv (2 * ρ)⁻¹ hs
  set g : 𝓢(Space, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg : ∀ x, g x = f ((2 * ρ)⁻¹ • x) := fun x => rfl
  have hdet : latticeDet A = ((2 * ρ) ^ 4)⁻¹ := by
    rw [latticeDet_scaleEquiv, abs_inv, abs_of_pos (by positivity), inv_pow]
  have hFg : ∀ ξ, 𝓕 (⇑g) ξ = ((2 * ρ) ^ 4 : ℝ) • 𝓕 (⇑f) (dualMap A ξ) := fun ξ => by
    have h := fourier_comp_continuousLinearEquiv A (⇑f) ξ
    rw [hdet, inv_inv] at h
    exact h
  have hFg_re : ∀ ξ, (𝓕 (⇑g) ξ).re = (2 * ρ) ^ 4 * (𝓕 (⇑f) (dualMap A ξ)).re := fun ξ => by
    rw [hFg, Complex.real_smul, Complex.re_ofReal_mul]
  have hdual0 : dualMap A 0 = 0 := map_zero _
  -- the three Cohn–Elkies conditions for `g` at distance `2ρ`
  have hg_neg : ∀ y, 2 * P.radius ≤ ‖y‖ → (g y).re ≤ 0 := fun y hy => by
    rw [hg]
    refine hf _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ)]
    rw [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 * ρ), mul_one]
    exact hy
  have hg_F : ∀ ξ, 0 ≤ (𝓕 (⇑g) ξ).re := fun ξ => by
    rw [hFg_re]; exact mul_nonneg (by positivity) (hFf _)
  have hg_F0 : 0 < (𝓕 (⇑g) 0).re := by
    rw [hFg_re, hdual0]; exact mul_pos (by positivity) hF0
  refine (upperDensity_le_of_isPeriodic_cohnElkies hP hne g hg_neg hg_F hg_F0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- arithmetic: `vol(B_ρ) · f(0) / ((2ρ)⁴ 𝓕 f(0)) ≤ (π²/2) δ`
  have hvol : (volume (ball (0 : Space) ρ)).toReal = ρ ^ 4 * (Real.pi ^ 2 / 2) := by
    rw [Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace, Fintype.card_fin]
    have h1 := unitBallVolume4_eq
    rw [unitBallVolume4] at h1
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [hFg_re, hdual0, hg 0, smul_zero, hvol, div_le_iff₀ (mul_pos (by positivity) hF0)]
  have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
  have key : ρ ^ 4 * (Real.pi ^ 2 / 2) * (f 0).re ≤
      ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f) 0).re) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  calc ρ ^ 4 * (Real.pi ^ 2 / 2) * (f 0).re
      ≤ ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f) 0).re) := key
    _ = Real.pi ^ 2 / 2 * δ * ((2 * ρ) ^ 4 * (𝓕 (⇑f) 0).re) := by ring

/- **The density of `ℝ⁴` from a certificate and periodic approximation.** If periodic packings
approach `Δ₄` (`periodicApproximation`, CE2003 Appendix A) and `CohnElkiesCert4 δ` holds, then
`Δ₄ ≤ (π²/2) · δ`. -/
theorem spherePackingDensity4_le_of_cohnElkiesCert {δ : ℝ} (hcert : CohnElkiesCert4 δ)
    (happrox : periodicApproximation) :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP, hle⟩ := happrox ε hε
  calc spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε := hle
    _ ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + ENNReal.ofReal ε := by
        gcongr; exact upperDensity_le_of_cohnElkiesCert hcert hP
    _ = ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + ε := by rw [ENNReal.ofReal_coe_nnreal]

/- **Cohn–Elkies bound `δ₄ ≤ 0.13126`, from its certificate and periodic approximation.** The
statement `upperBound_CE2003_new` of the Wanted file, from `CohnElkiesCert4 (13126 / 100000)` and
`periodicApproximation`. -/
theorem upperBound_CE2003_new_of (hcert : CohnElkiesCert4 (13126 / 100000))
    (happrox : periodicApproximation) : upperBound_CE2003_new :=
  spherePackingDensity4_le_of_cohnElkiesCert hcert happrox

/- **Rogers bound `δ₄ ≤ 0.13127` follows from the Cohn–Elkies bound.** -/
theorem upperBound_CE2003_Rogers_of_new (h : upperBound_CE2003_new) :
    upperBound_CE2003_Rogers := by
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have : (0 : ℝ) ≤ Real.pi ^ 2 / 2 := by positivity
  exact mul_le_mul_of_nonneg_left (by norm_num) this

/- **Rogers bound `δ₄ ≤ 0.13127`, from the Cohn–Elkies certificate and periodic
approximation.** -/
theorem upperBound_CE2003_Rogers_of (hcert : CohnElkiesCert4 (13126 / 100000))
    (happrox : periodicApproximation) : upperBound_CE2003_Rogers :=
  upperBound_CE2003_Rogers_of_new (upperBound_CE2003_new_of hcert happrox)

end MathlibExt.Geometry.SpherePackingDensityFourBridge
