/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Allowed beta spectrum shape and endpoint behavior

For an endpoint `W₀ > 1`, the allowed beta density is continuous, nonnegative and integrable.
Its normalization, endpoint limits and slopes, and affine Kurie continuation are established.

`WantedExt.Physics.allowedBetaSpectrum_shape` states the continuity, sign and support,
integrability and normalization, the two endpoint limits and the Kurie identity, with
$\sqrt{W^2 - 1}$ written out in place of `p W`; it is
`MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints` with those conjuncts selected, and keeps
the full name, statement and docstring of the wanted statement it realizes.

Source: ["Beta decay", Wikipedia, revision 1387075637][beta], sections "Beta emission spectrum"
and "Kurie plot".

[beta]: https://en.wikipedia.org/w/index.php?title=Beta_decay&oldid=1387075637
-/

public section

open MeasureTheory Filter Topology Set

namespace MathlibExt.Physics

/-- In energy units `m_e * c ^ 2 = 1` and momentum units `m_e * c = 1`, let `W₀ > 1`,
`p W = √(W ^ 2 - 1)`, and let `ρ W = p W * W * (W₀ - W) ^ 2` on `[1, W₀]`, zero elsewhere.
With kinetic energy `T = W - 1` and endpoint `Q = W₀ - 1`, this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with constant shape factor and Coulomb correction `1`.

The density is continuous, nonnegative, positive exactly on `(1, W₀)`, and integrable.
Its normalizing integral `Z` is a positive finite real number, and `ρ / Z` is an integrable,
nonnegative probability density with integral `1`. At `W₀` the density vanishes quadratically,
with positive leading coefficient `p W₀ * W₀` and derivative `0`. At `1` it vanishes like
`√(W - 1)`, with positive leading coefficient `√2 * (W₀ - 1) ^ 2` and infinite right-hand
slope. The endpoint ratio limits use punctured one-sided neighborhoods. On `(1, W₀)` the Kurie
function `√(ρ W / (p W * W))` equals the affine continuation `L W = W₀ - W`, whose unique
zero on the real line is `W₀`.

Source: ["Beta decay", Wikipedia, revision 1387075637][beta], sections "Beta emission spectrum"
and "Kurie plot". The model fixes the Coulomb correction to `1`; forbidden transitions,
measured values and neutrino-mass corrections are outside its scope.

[beta]: https://en.wikipedia.org/w/index.php?title=Beta_decay&oldid=1387075637 -/
public theorem allowedBetaSpectrum_shape_endpoints {W₀ : ℝ} (hW₀ : 1 < W₀) :
    let p : ℝ → ℝ := fun W => Real.sqrt (W ^ 2 - 1)
    let ρ : ℝ → ℝ := fun W => if 1 ≤ W ∧ W ≤ W₀ then p W * W * (W₀ - W) ^ 2 else 0
    let Z : ℝ := ∫ W, ρ W
    let f : ℝ → ℝ := fun W => ρ W / Z
    let K : ℝ → ℝ := fun W => Real.sqrt (ρ W / (p W * W))
    let L : ℝ → ℝ := fun W => W₀ - W
    (Continuous ρ ∧ (∀ W : ℝ, 0 ≤ ρ W) ∧
      (∀ W : ℝ, 0 < ρ W ↔ W ∈ Ioo 1 W₀) ∧ Integrable ρ ∧ 0 < Z) ∧
    (Integrable f ∧ (∀ W : ℝ, 0 ≤ f W) ∧ (∫ W, f W) = 1) ∧
    (ρ W₀ = 0 ∧
      Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀) (𝓝 (p W₀ * W₀)) ∧
      0 < p W₀ * W₀ ∧ HasDerivAt ρ 0 W₀) ∧
    (ρ 1 = 0 ∧
      Tendsto (fun W => ρ W / Real.sqrt (W - 1)) (𝓝[>] (1 : ℝ))
        (𝓝 (Real.sqrt 2 * (W₀ - 1) ^ 2)) ∧
      0 < Real.sqrt 2 * (W₀ - 1) ^ 2 ∧
      Tendsto (fun W => (ρ W - ρ 1) / (W - 1)) (𝓝[>] (1 : ℝ)) atTop) ∧
    (∀ W ∈ Ioo 1 W₀, K W = L W) ∧
    (∀ W V t : ℝ, L ((1 - t) * W + t * V) = (1 - t) * L W + t * L V) ∧
    (∀ W : ℝ, L W = 0 ↔ W = W₀)
    := by
  intro p ρ Z f K L
  have hp : Continuous p := Real.continuous_sqrt.comp (continuous_id.pow 2 |>.sub continuous_const)
  have hg : Continuous (fun W => p W * W * (W₀ - W) ^ 2) :=
    (hp.mul continuous_id).mul ((continuous_const.sub continuous_id).pow 2)
  have hρone : ρ 1 = 0 := by simp [ρ, p]
  have hρend : ρ W₀ = 0 := by simp [ρ]
  have hc : Continuous ρ := by
    apply Continuous.if _ hg continuous_const
    intro W hW
    change W ∈ frontier (Icc 1 W₀) at hW
    rw [frontier_Icc hW₀.le] at hW
    rcases hW with hW | hW
    · subst W
      simp [p]
    · simp only [mem_singleton_iff] at hW
      subst W
      simp
  have hn : ∀ W, 0 ≤ ρ W := by
    intro W
    by_cases hW : 1 ≤ W ∧ W ≤ W₀
    · dsimp only [ρ]
      rw [ite_eq_left hW]
      exact mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hW.1])) (sq_nonneg _)
    · simp [ρ, hW]
  have hpos : ∀ W, 0 < ρ W ↔ W ∈ Ioo 1 W₀ := by
    intro W
    constructor
    · intro h
      by_cases hW : 1 ≤ W ∧ W ≤ W₀
      · have h1 : W ≠ 1 := by intro e; subst W; simp [hρone] at h
        have h0 : W ≠ W₀ := by intro e; subst W; simp [hρend] at h
        exact ⟨lt_of_le_of_ne hW.1 (Ne.symm h1), lt_of_le_of_ne hW.2 h0⟩
      · simp [ρ, hW] at h
    · intro hW
      dsimp only [ρ]
      rw [ite_eq_left ⟨hW.1.le, hW.2.le⟩]
      have hpW : 0 < p W := Real.sqrt_pos.2 (by nlinarith [hW.1])
      exact mul_pos (mul_pos hpW (by linarith [hW.1]))
        (sq_pos_of_pos (sub_pos.2 hW.2))
  have hcompact : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (K := Icc 1 W₀) isCompact_Icc ?_
    intro W hW
    exact ite_eq_right hW
  have hi : Integrable ρ := hc.integrable_of_hasCompactSupport hcompact
  have hZ : 0 < Z := by
    apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcompact hn
    exact ne_of_gt ((hpos ((1 + W₀) / 2)).2 ⟨by linarith, by linarith⟩)
  have hupperpos : 0 < p W₀ * W₀ :=
    mul_pos (Real.sqrt_pos.2 (by nlinarith)) (by linarith)
  have hlowerpos : 0 < Real.sqrt 2 * (W₀ - 1) ^ 2 :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (sq_pos_of_pos (sub_pos.2 hW₀))
  have hleft : ∀ᶠ W in 𝓝[<] W₀, W ∈ Ioo 1 W₀ := by
    filter_upwards [(eventually_gt_nhds hW₀).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with W h1 h0
    exact ⟨h1, h0⟩
  have hright : ∀ᶠ W in 𝓝[>] (1 : ℝ), W ∈ Ioo 1 W₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hW₀).filter_mono nhdsWithin_le_nhds] with W h1 h0
    exact ⟨h1, h0⟩
  have hu : Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀)
      (𝓝 (p W₀ * W₀)) := by
    apply ((hp.mul continuous_id).tendsto W₀).mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [hleft] with W hW
    dsimp only [ρ]
    rw [ite_eq_left ⟨hW.1.le, hW.2.le⟩,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (ne_of_gt (sub_pos.2 hW.2)))]
    rfl
  have hl : Tendsto (fun W => ρ W / Real.sqrt (W - 1)) (𝓝[>] (1 : ℝ))
      (𝓝 (Real.sqrt 2 * (W₀ - 1) ^ 2)) := by
    have ht : Continuous (fun W : ℝ => Real.sqrt (W + 1) * W * (W₀ - W) ^ 2) :=
      ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).mul
        continuous_id).mul ((continuous_const.sub continuous_id).pow 2)
    have ht' : Tendsto (fun W : ℝ => Real.sqrt (W + 1) * W * (W₀ - W) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.sqrt 2 * (W₀ - 1) ^ 2)) := by
      simpa only [one_add_one_eq_two, mul_one] using
        (ht.tendsto 1).mono_left nhdsWithin_le_nhds
    apply ht'.congr'
    filter_upwards [hright] with W hW
    have hs : Real.sqrt (W - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (sub_pos.2 hW.1))
    dsimp only [ρ, p]
    rw [ite_eq_left ⟨hW.1.le, hW.2.le⟩,
      (by ring : W ^ 2 - 1 = (W - 1) * (W + 1)), Real.sqrt_mul (sub_nonneg.2 hW.1.le)]
    field_simp
  have hd : HasDerivAt ρ 0 W₀ := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have ht : Tendsto (fun W => -(p W * W * (W₀ - W))) (𝓝[<] W₀) (𝓝 0) := by
        have ht' : Continuous (fun W => -(p W * W * (W₀ - W))) :=
          ((hp.mul continuous_id).mul (continuous_const.sub continuous_id)).neg
        simpa only [sub_self, mul_zero, neg_zero] using
          (ht'.tendsto W₀).mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [hleft] with W hW
      have hne : W - W₀ ≠ 0 := sub_ne_zero.2 (ne_of_lt hW.2)
      simp only [slope, vsub_eq_sub, smul_eq_mul, hρend, sub_zero]
      dsimp only [ρ]
      rw [ite_eq_left ⟨hW.1.le, hW.2.le⟩]
      field_simp
      ring
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with W hW
      have hout : ¬ (1 ≤ W ∧ W ≤ W₀) := by
        intro h
        exact (not_le_of_gt hW) h.2
      simp [slope, ρ, hout, hρend]
  have hslope : Tendsto (fun W => (ρ W - ρ 1) / (W - 1)) (𝓝[>] (1 : ℝ)) atTop := by
    have hs : Tendsto (fun W : ℝ => Real.sqrt (W - 1)) (𝓝[>] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have ht : Continuous (fun W : ℝ => Real.sqrt (W - 1)) :=
          Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
        simpa only [sub_self, Real.sqrt_zero] using
          (ht.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with W hW
        exact Real.sqrt_pos.2 (sub_pos.2 hW)
    apply (hl.pos_mul_atTop hlowerpos hs.inv_tendsto_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with W hW
    have hs0 : Real.sqrt (W - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (sub_pos.2 hW))
    have hs2 := Real.sq_sqrt (sub_nonneg.2 (le_of_lt hW))
    rw [hρone, sub_zero]
    dsimp only [Pi.inv_apply]
    field_simp [hs0, sub_ne_zero.2 (ne_of_gt hW)]
    rw [hs2]
  refine ⟨⟨hc, hn, hpos, hi, hZ⟩,
    ⟨hi.div_const Z, fun W => div_nonneg (hn W) hZ.le, ?_⟩,
    ⟨hρend, hu, hupperpos, hd⟩, ⟨hρone, hl, hlowerpos, hslope⟩, ?_, ?_, ?_⟩
  · exact (integral_div Z ρ).trans (div_self (ne_of_gt hZ))
  · intro W hW
    have hpW : p W * W ≠ 0 := ne_of_gt
      (mul_pos (Real.sqrt_pos.2 (by nlinarith [hW.1])) (by linarith [hW.1]))
    dsimp only [K, L, ρ]
    rw [ite_eq_left ⟨hW.1.le, hW.2.le⟩, mul_div_cancel_left₀ _ hpW]
    exact Real.sqrt_sq (sub_nonneg.2 hW.2.le)
  · intro W V t
    dsimp only [L]
    ring
  · intro W
    exact sub_eq_zero.trans eq_comm

end MathlibExt.Physics

namespace WantedExt.Physics

open Real

/-- Work in units with `m_e * c ^ 2 = 1` for energies and `m_e * c = 1` for momenta, and let
`W₀ > 1`. For `W ≥ 1` let `p W = √(W ^ 2 - 1)`, and define the allowed beta spectrum shape
`ρ W = p W * W * (W₀ - W) ^ 2` for `1 ≤ W ≤ W₀` and `ρ W = 0` otherwise; with kinetic energy
`T = W - 1` and endpoint `Q = W₀ - 1` this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with a
constant shape factor and the Coulomb correction factor set to `1`. Then:

1. `ρ` is continuous and nonnegative, and positive exactly on `(1, W₀)`; hence `ρ` is integrable
   with `Z = ∫ W, ρ W` satisfying `0 < Z`, and `ρ / Z` is a probability density: it is nonnegative
   with integral `1`;
2. `ρ W / (W₀ - W) ^ 2 → p W₀ * W₀` as `W → W₀⁻`;
3. `ρ W / √(W - 1) → √2 * (W₀ - 1) ^ 2` as `W → 1⁺`;
4. on `(1, W₀)` the Kurie function `√(ρ W / (p W * W))` equals `W₀ - W`.

The density is a mathematical model only: the Coulomb factor, forbidden shapes and every measured
value lie outside it.

Sources: "Beta decay", Wikipedia (revision 1387075637), sections "Beta emission spectrum" and
"Kurie plot". The originals, E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Zeitschrift für
Physik 88 (1934), 161–177, and F. N. D. Kurie, J. R. Richardson and H. C. Paxton, Physical Review 49
(1936), 368–381, are cited for attribution only and were not consulted. -/
public theorem allowedBetaSpectrum_shape {W₀ : ℝ} (hW₀ : 1 < W₀) :
    let ρ : ℝ → ℝ := fun W => if 1 ≤ W ∧ W ≤ W₀ then √(W ^ 2 - 1) * W * (W₀ - W) ^ 2 else 0
    (Continuous ρ ∧ (∀ W, 0 ≤ ρ W) ∧ (∀ W, 0 < ρ W ↔ W ∈ Ioo 1 W₀) ∧ Integrable ρ ∧
      0 < ∫ W, ρ W ∧ (∀ W, 0 ≤ ρ W / ∫ W', ρ W') ∧ ∫ W, ρ W / (∫ W', ρ W') = 1) ∧
    Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀) (𝓝 (√(W₀ ^ 2 - 1) * W₀)) ∧
    Tendsto (fun W => ρ W / √(W - 1)) (𝓝[>] 1) (𝓝 (√2 * (W₀ - 1) ^ 2)) ∧
    ∀ W ∈ Ioo 1 W₀, √(ρ W / (√(W ^ 2 - 1) * W)) = W₀ - W := by
  obtain ⟨⟨hc, hn, hpos, hint, hZ⟩, ⟨-, hfn, hf1⟩, ⟨-, hlimW0, -, -⟩, ⟨-, hlim1, -, -⟩, hK, -, -⟩ :=
    MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints hW₀
  exact ⟨⟨hc, hn, hpos, hint, hZ, hfn, hf1⟩, hlimW0, hlim1, hK⟩

end WantedExt.Physics
