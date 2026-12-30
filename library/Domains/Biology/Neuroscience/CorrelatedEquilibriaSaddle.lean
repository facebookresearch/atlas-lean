/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import Domains.Biology.Neuroscience.WilsonCowanMoments

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Correlated equilibria of the one-population moment field

Write `g(ν) = -αν + f(wν + I)` for the uncorrected mean velocity. The potential
`V(ν, Δ) = ∫₀^ν g(z) dz + g'(ν) Δ / 2` satisfies `dV/dt = (dν/dt)² + g'(ν)² Δ`.
On the closed half-plane `Δ ≥ 0` this derivative is nonnegative, and it vanishes only when
both velocities vanish. This yields the nonlinear conclusions without an index argument.

## References

* [J. Touboul and G. B. Ermentrout, *Finite-size and correlation-induced effects in mean-field
  dynamics* (Theorem 2)][touboulErmentrout2011].
* [J. Touboul and G. B. Ermentrout, *Finite-size and correlation-induced effects in mean-field
  dynamics* (preprint, Theorem 2, equations (11)–(12))][touboulErmentrout2011preprint].
-/

namespace WantedExt.Biology.CorrelatedEquilibriaSaddleWanted

open WantedExt.Biology.WilsonCowanStabilityWanted
open Filter Topology Polynomial
open scoped ContDiff

noncomputable section

@[expose] public section

/-- A one-population state in the mean and symmetric-correlation coordinates of `momentField`. -/
def state (ν Δ : ℝ) : MomentIndex 1 → ℝ
  | .inl _ => ν
  | .inr _ => Δ

/-- Nonlinear local asymptotic stability: an equilibrium is Lyapunov stable, all sufficiently
nearby initial states have forward solutions on `[0, ∞)`, and every such solution converges to
the equilibrium. The stability and attraction conditions quantify over all forward solutions. -/
def AsymptoticallyStable
    (F : (MomentIndex 1 → ℝ) → MomentIndex 1 → ℝ) (x : MomentIndex 1 → ℝ) : Prop :=
  F x = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → MomentIndex 1 → ℝ,
    IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) → dist (u 0) x < δ →
      ∀ t, 0 ≤ t → dist (u t) x < ε) ∧
  ∃ r > 0,
    (∀ y : MomentIndex 1 → ℝ, dist y x < r →
      ∃ u : ℝ → MomentIndex 1 → ℝ,
        IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) ∧ u 0 = y) ∧
    (∀ u : ℝ → MomentIndex 1 → ℝ,
      IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) → dist (u 0) x < r →
        Tendsto u atTop (𝓝 x))

end

private abbrev X₁ := MomentIndex 1 → ℝ

private abbrev μ₁ : MomentIndex 1 := .inl 0

private abbrev κ₁ : MomentIndex 1 := .inr ⟨(0, 0), le_rfl⟩

private lemma index_cases (i : MomentIndex 1) : i = μ₁ ∨ i = κ₁ := by
  rcases i with i | p
  · exact Or.inl (congrArg Sum.inl (Subsingleton.elim i 0))
  · exact Or.inr (congrArg Sum.inr (Subtype.ext (Subsingleton.elim _ _)))

private abbrev field (α w I : ℝ) (f : ℝ → ℝ) :=
  momentField 1 (fun _ _ => w) (fun _ => α) (fun _ => I) (fun _ => f)

variable {α w I : ℝ} {f : ℝ → ℝ}

private abbrev drift (α w I : ℝ) (f : ℝ → ℝ) (x : ℝ) := -α * x + f (w * x + I)

private abbrev slope (α w I : ℝ) (f : ℝ → ℝ) (x : ℝ) := -α + w * deriv f (w * x + I)

private abbrev bend (w I : ℝ) (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) (w * x + I) * w ^ 2

private lemma field_mean (x : X₁) : field α w I f x μ₁ =
    drift α w I f (x μ₁) + (1 / 2 : ℝ) * bend w I f (x μ₁) * x κ₁ := by
  simp [field, momentField, wcField, input, correlation, drift, bend, μ₁, κ₁]
  ring

private lemma field_corr (x : X₁) : field α w I f x κ₁ = 2 * slope α w I f (x μ₁) * x κ₁ := by
  simp [field, momentField, input, correlation, slope, μ₁, κ₁]
  ring

private lemma gain_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt

private lemma input_deriv (w I x : ℝ) : HasDerivAt (fun z => w * z + I) w x := by
  simpa using ((hasDerivAt_id x).const_mul w).add_const I

private lemma drift_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (drift α w I f) (slope α w I f x) x := by
  convert ((hasDerivAt_id x).const_mul (-α)).add
    ((gain_deriv hf _).comp x (input_deriv w I x)) using 1
  · funext z
    rfl
  · unfold slope
    ring

private lemma slope_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (slope α w I f) (bend w I f x) x := by
  have h := (gain_deriv (contDiff_infty_iff_deriv.mp hf).2 _).comp x (input_deriv w I x)
  convert ((h.const_mul w).const_add (-α)) using 1
  · funext z
    rfl
  · unfold bend
    ring

private lemma bend_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (bend w I f) (deriv (deriv (deriv f)) (w * x + I) * w ^ 3) x := by
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h := (gain_deriv (contDiff_infty_iff_deriv.mp h₁).2 _).comp x (input_deriv w I x)
  convert h.mul_const (w ^ 2) using 1
  · funext z
    rfl
  · ring

-- Evaluate the two rows of the Fréchet derivative on the coordinate vectors.
private lemma jacobian_entries (hf : ContDiff ℝ ∞ f) (x : X₁)
    (hs : slope α w I f (x μ₁) = 0) :
    let J := jacobian (field α w I f) x
    J μ₁ μ₁ = 1 / 2 * deriv (deriv (deriv f)) (w * x μ₁ + I) * w ^ 3 * x κ₁ ∧
    J μ₁ κ₁ = 1 / 2 * bend w I f (x μ₁) ∧
    J κ₁ μ₁ = 2 * bend w I f (x μ₁) * x κ₁ ∧ J κ₁ κ₁ = 0 := by
  have hm := hasFDerivAt_apply (𝕜 := ℝ) μ₁ x
  have hk := hasFDerivAt_apply (𝕜 := ℝ) κ₁ x
  have h₁ := ((drift_deriv (α := α) (w := w) (I := I) hf _).comp_hasFDerivAt x hm).add
    ((((bend_deriv (w := w) (I := I) hf _).comp_hasFDerivAt x hm).const_mul (1 / 2)).mul hk)
  have hslope := (slope_deriv (α := α) (w := w) (I := I) hf _).comp_hasFDerivAt x hm
  have h₂ := (hslope.const_mul 2).mul hk
  have hm' := h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun z => field_mean (α := α) (w := w) (I := I) (f := f) z))
  have hk' := h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun z => field_corr (α := α) (w := w) (I := I) (f := f) z))
  have hd : DifferentiableAt ℝ (field α w I f) x := differentiableAt_pi.mpr fun i => by
    rcases index_cases i with rfl | rfl
    · exact hm'.differentiableAt
    · exact hk'.differentiableAt
  have row (i j : MomentIndex 1) : jacobian (field α w I f) x i j =
      fderiv ℝ (fun z => field α w I f z i) x (Pi.single j 1) := by
    rw [fderiv_apply hd]
    rfl
  dsimp only
  simp only [row, hm'.fderiv, hk'.fderiv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hs, μ₁, κ₁] <;> ring

private def coordinates : Fin 2 ≃ MomentIndex 1 where
  toFun := ![μ₁, κ₁]
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases index_cases i with rfl | rfl <;> rfl

private lemma det_coordinates (A : Matrix (MomentIndex 1) (MomentIndex 1) ℝ) :
    A.det = A μ₁ μ₁ * A κ₁ κ₁ - A μ₁ κ₁ * A κ₁ μ₁ := by
  rw [← Matrix.det_reindex_self coordinates.symm A, Matrix.det_fin_two]
  rfl

private lemma charpoly_coordinates (A : Matrix (MomentIndex 1) (MomentIndex 1) ℝ) :
    characteristic A = X ^ 2 - C (A.trace : ℂ) * X + C (A.det : ℂ) := by
  have hn : Fintype.card (MomentIndex 1) = 2 := (Fintype.card_congr coordinates.symm).trans rfl
  change (A.map Complex.ofRealHom).charpoly = _
  rw [Matrix.charpoly_map, A.charpoly_of_card_eq_two hn]
  simp

private lemma opposite_roots {A : Matrix (MomentIndex 1) (MomentIndex 1) ℝ} (hd : A.det < 0) :
    EquilibriumUnstable (characteristic A) ∧ ∃ l p : ℝ, l < 0 ∧ 0 < p ∧
      characteristic A = (X - C (l : ℂ)) * (X - C (p : ℂ)) := by
  let m := A.trace / 2
  let r := Real.sqrt (m ^ 2 - A.det)
  have hr : r ^ 2 = m ^ 2 - A.det := Real.sq_sqrt (by nlinarith [sq_nonneg m])
  have hpos : |m| < r := by
    apply (sq_lt_sq₀ (abs_nonneg m) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hr]
    linarith
  have hl : m - r < 0 := by linarith [le_abs_self m]
  have hp : 0 < m + r := by linarith [neg_abs_le m]
  have hsum : ((m - r : ℝ) : ℂ) + ((m + r : ℝ) : ℂ) = (A.trace : ℂ) := by
    exact_mod_cast (show (m - r) + (m + r) = A.trace by dsimp [m]; ring)
  have hprod : ((m - r : ℝ) : ℂ) * ((m + r : ℝ) : ℂ) = (A.det : ℂ) := by
    exact_mod_cast (show (m - r) * (m + r) = A.det by linarith only [hr])
  have fac : characteristic A = (X - C ((m - r : ℝ) : ℂ)) * (X - C ((m + r : ℝ) : ℂ)) := by
    rw [charpoly_coordinates, ← hsum, ← hprod, map_add, map_mul]
    ring
  refine ⟨⟨↑(m + r), ?_, by simpa using hp⟩, m - r, m + r, hl, hp, fac⟩
  simp [fac, Polynomial.IsRoot.def]

private def primitive (α w I : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z in 0..x, drift α w I f z

private lemma primitive_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (primitive α w I f) (drift α w I f x) x := by
  have hc : Continuous (drift α w I f) := continuous_iff_continuousAt.mpr fun _ =>
    (drift_deriv hf _).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private def potential (α w I : ℝ) (f : ℝ → ℝ) (x : X₁) :=
  primitive α w I f (x μ₁) + 1 / 2 * slope α w I f (x μ₁) * x κ₁

private lemma continuous_potential (hf : ContDiff ℝ ∞ f) : Continuous (potential α w I f) := by
  have hp : Continuous (primitive α w I f) := continuous_iff_continuousAt.mpr fun _ =>
    (primitive_deriv hf _).continuousAt
  have hs : Continuous (slope α w I f) := continuous_iff_continuousAt.mpr fun _ =>
    (slope_deriv hf _).continuousAt
  exact (hp.comp (continuous_apply μ₁)).add
    ((continuous_const.mul (hs.comp (continuous_apply μ₁))).mul (continuous_apply κ₁))

private abbrev production (α w I : ℝ) (f : ℝ → ℝ) (x : X₁) :=
  (field α w I f x μ₁) ^ 2 + (slope α w I f (x μ₁)) ^ 2 * x κ₁

-- The potential derivative controls both components even when the correlation vanishes.
private lemma potential_deriv (hf : ContDiff ℝ ∞ f) {u : ℝ → X₁} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (field α w I f (u t)) s t) :
    HasDerivWithinAt (fun z => potential α w I f (u z)) (production α w I f (u t)) s t := by
  have hm := hasDerivWithinAt_pi.mp hu μ₁
  have hk := hasDerivWithinAt_pi.mp hu κ₁
  have hp := (primitive_deriv (α := α) (w := w) (I := I) hf _).comp_hasDerivWithinAt t hm
  have hs := (slope_deriv (α := α) (w := w) (I := I) hf _).comp_hasDerivWithinAt t hm
  apply (hp.add ((hs.const_mul (1 / 2)).mul hk)).congr_deriv
  simp only [production, field_mean, field_corr, Function.comp_apply]
  ring

private lemma potential_mono (hf : ContDiff ℝ ∞ f) {u : ℝ → X₁} {s : Set ℝ} (hc : Convex ℝ s)
    (hu : IsIntegralCurveOn u (fun _ => field α w I f) s) (hk : ∀ t ∈ s, 0 ≤ u t κ₁) :
    MonotoneOn (fun t => potential α w I f (u t)) s := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg hc
    (fun t ht => (potential_deriv hf (hu t ht)).continuousWithinAt)
    (fun t ht => (potential_deriv hf (hu t (interior_subset ht))).mono interior_subset)
  intro t ht
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hk t (interior_subset ht)))

private lemma stationary_of_zero_production {x : X₁} (hk : 0 ≤ x κ₁)
    (hz : production α w I f x = 0) : field α w I f x = 0 := by
  have hn := mul_nonneg (sq_nonneg (slope α w I f (x μ₁))) hk
  unfold production at hz
  have hm : field α w I f x μ₁ = 0 := by nlinarith only [hz, hn]
  rw [hm, zero_pow (by decide : 2 ≠ 0), zero_add] at hz
  funext i
  rcases index_cases i with rfl | rfl
  · exact hm
  · rw [field_corr]
    rcases mul_eq_zero.mp hz with h | h
    · rw [pow_eq_zero_iff (by decide : 2 ≠ 0)] at h
      simp [h]
    · simp [h]

private lemma const_of_const_potential (hf : ContDiff ℝ ∞ f) {u : ℝ → X₁} {s : Set ℝ}
    (hc : Convex ℝ s) (hd : UniqueDiffOn ℝ s) (hu : IsIntegralCurveOn u (fun _ => field α w I f) s)
    (hk : ∀ t ∈ s, 0 ≤ u t κ₁) {v : ℝ} (he : ∀ t ∈ s, potential α w I f (u t) = v)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : u a = u b := by
  have hz (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt u 0 s t := by
    apply (hu t ht).congr_deriv
    apply stationary_of_zero_production (hk t ht)
    have h := potential_deriv hf (hu t ht)
    have h' : HasDerivWithinAt (fun z => potential α w I f (u z)) 0 s t :=
      (hasDerivWithinAt_const t s v).congr_of_mem he ht
    exact (h.derivWithin (hd t ht)).symm.trans (h'.derivWithin (hd t ht))
  have hle := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hz
    (fun _ _ => le_of_eq norm_zero) hb ha
  exact sub_eq_zero.mp (by simpa using hle)

private lemma no_periodic (hf : ContDiff ℝ ∞ f) {T : ℝ} {u : ℝ → X₁} (hT : 0 < T)
    (hp : Function.Periodic u T) (hu : IsIntegralCurve u (fun _ => field α w I f))
    (hk : ∀ t, 0 ≤ u t κ₁) (a b : ℝ) : u a = u b := by
  let V := potential α w I f
  have hmono : Monotone (fun t => V (u t)) := monotoneOn_univ.mp
    (potential_mono hf convex_univ (hu.isIntegralCurveOn _) (fun t _ => hk t))
  have hle (t q : ℝ) : V (u t) ≤ V (u q) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - q) / T)
    have hlt := (div_lt_iff₀ hT).mp hn
    calc V (u t) ≤ V (u (q + n * T)) := hmono (by linarith)
         _ = V (u q) := congrArg V (hp.nat_mul n q)
  exact const_of_const_potential hf convex_univ uniqueDiffOn_univ (hu.isIntegralCurveOn _)
    (fun t _ => hk t) (fun t _ => le_antisymm (hle t 0) (hle 0 t)) (Set.mem_univ a) (Set.mem_univ b)

-- Perturb only the correlation. At zero slope this keeps the initial potential unchanged.
-- Stability would keep the trajectory in the positive region; attraction would force its
-- nondecreasing potential back to its initial value, hence force the trajectory to be constant.
private lemma not_attracting (hf : ContDiff ℝ ∞ f) {ν Δ : ℝ} (hΔ : 0 < Δ)
    (hs : slope α w I f ν = 0) : ¬AsymptoticallyStable (field α w I f) (state ν Δ) := by
  rintro ⟨_, hstable, r, hr, hex, hatt⟩
  obtain ⟨δ, hδ, hstay⟩ := hstable Δ hΔ
  let e := min δ r / 2
  have he : 0 < e := half_pos (lt_min hδ hr)
  have he' : e < min δ r := half_lt_self (lt_min hδ hr)
  let y := state ν (Δ + e)
  have hnear : dist y (state ν Δ) < min δ r := by
    apply (dist_pi_lt_iff (lt_min hδ hr)).mpr
    intro i
    rcases index_cases i with rfl | rfl
    · simpa [y, state, μ₁] using lt_min hδ hr
    · simpa [y, state, κ₁, Real.dist_eq, abs_of_pos he] using he'
  obtain ⟨u, hu, hu₀⟩ := hex y (lt_of_lt_of_le hnear (min_le_right _ _))
  have hd : dist (u 0) (state ν Δ) < min δ r := hu₀ ▸ hnear
  have hlim := hatt u hu (lt_of_lt_of_le hd (min_le_right _ _))
  have hk (t : ℝ) (ht : t ∈ Set.Ici 0) : 0 ≤ u t κ₁ := by
    have h := (dist_pi_lt_iff hΔ).mp (hstay u hu (lt_of_lt_of_le hd (min_le_left _ _)) t ht) κ₁
    change dist (u t κ₁) Δ < Δ at h
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  let V := potential α w I f
  have hmono := potential_mono hf (convex_Ici 0) hu hk
  have hinit : V (u 0) = V (state ν Δ) := by
    rw [hu₀]
    simp [V, y, potential, state, hs]
  have hV : Tendsto (fun t => V (u t)) atTop (𝓝 (V (state ν Δ))) :=
    (continuous_potential hf).continuousAt.tendsto.comp hlim
  have hlevel (t : ℝ) (ht : t ∈ Set.Ici 0) : V (u t) = V (state ν Δ) := by
    apply le_antisymm
    · apply ge_of_tendsto hV
      filter_upwards [eventually_ge_atTop t] with z hz
      exact hmono ht (le_trans ht hz) hz
    · rw [← hinit]
      exact hmono le_rfl ht ht
  have heq : u =ᶠ[atTop] fun _ => u 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact const_of_const_potential hf (convex_Ici 0) (uniqueDiffOn_Ici _) hu hk hlevel ht le_rfl
  have heqlim := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  have hκ := congrFun heqlim κ₁
  rw [hu₀] at hκ
  change Δ = Δ + e at hκ
  linarith

private lemma critical_of_fixed {ν Δ : ℝ} (hx : field α w I f (state ν Δ) = 0) (hΔ : Δ ≠ 0) :
    slope α w I f ν = 0 := by
  have hk := congrFun hx κ₁
  rw [field_corr] at hk
  change 2 * slope α w I f ν * Δ = 0 at hk
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hΔ)).resolve_left (by norm_num)

private lemma fixed_iff {ν : ℝ} (hs : slope α w I f ν = 0) (Δ : ℝ) :
    field α w I f (state ν Δ) = 0 ↔ drift α w I f ν + 1 / 2 * bend w I f ν * Δ = 0 := by
  constructor
  · intro h
    simpa only [field_mean, state, Pi.zero_apply] using congrFun h μ₁
  · intro hm
    funext i
    rcases index_cases i with rfl | rfl
    · exact (field_mean _).trans hm
    · simp only [field_corr, state, hs, mul_zero, zero_mul, Pi.zero_apply]

private lemma unique_corr_iff {ν : ℝ} (hs : slope α w I f ν = 0) (hw : w ≠ 0)
    (h₂ : deriv (deriv f) (w * ν + I) ≠ 0) (Δ : ℝ) :
    field α w I f (state ν Δ) = 0 ↔
      Δ = 2 * (α * ν - f (w * ν + I)) / (w ^ 2 * deriv (deriv f) (w * ν + I)) := by
  rw [fixed_iff hs, eq_div_iff (mul_ne_zero (pow_ne_zero _ hw) h₂)]
  unfold drift bend
  constructor <;> intro h <;> linarith only [h]

private lemma det_at_critical (hf : ContDiff ℝ ∞ f) {ν : ℝ} (hs : slope α w I f ν = 0) (Δ : ℝ) :
    (jacobian (field α w I f) (state ν Δ)).det =
      -(deriv (deriv f) (w * ν + I)) ^ 2 * w ^ 4 * Δ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := jacobian_entries hf (state ν Δ) hs
  rw [det_coordinates, h₁, h₂, h₃, h₄]
  dsimp [bend, state]
  ring

private lemma root_zero_of_det_zero {A : Matrix (MomentIndex 1) (MomentIndex 1) ℝ} (h : A.det = 0) :
    (characteristic A).IsRoot 0 := by simp [charpoly_coordinates, Polynomial.IsRoot.def, h]

/-- **Saddle structure of correlated equilibria in the one-population infinite-size moment
model.** For positive decay and a smooth gain, a fixed point with nonzero correlation requires
`w f'(s) = α`, hence `w ≠ 0`. On each mean-coordinate line satisfying this condition, nonzero
`f''(s)` determines exactly one correlation. The actual Fréchet Jacobian at a correlated fixed
point has determinant `-f''(s)^2 w^4 Δ`; positive correlation and nonzero `f''(s)` give real
eigenvalues of opposite sign, hence a saddle and exponential instability.

If `f''(s) = 0` on such a line, `α ν = f(s)` gives a whole line of fixed points, each with a zero
eigenvalue; otherwise there is no fixed point on that line. No acceptable fixed point (`ν ≥ 0`,
`Δ ≥ 0`) with `Δ > 0` is nonlinearly asymptotically stable or exponentially stable in the
source's spectral sense. This does not exclude Lyapunov stability. For example, with logistic
gain `f(s) = 1 / (1 + exp(-s))`, `α = 1`, `w = 4`, and `I = -2`, every `(1/2, Δ)` is a fixed
point with Jacobian `diag(-4Δ, 0)`; for `Δ > 0` these points are not asymptotically stable, and this
declaration does not state whether they are Lyapunov stable. With the same gain, decay and weight
but `I = 0`, the line `ν = 0` satisfies `w f'(0) = α` and `f''(0) = 0` but has mean velocity `1/2`,
so contains no fixed point.

If `f''(s) ≠ 0` at every input with `w f'(s) = α`, there is no nonconstant acceptable periodic
integral curve of positive period, and therefore no acceptable limit cycle. Smoothness is the
analytic hypothesis; Touboul and Ermentrout assume `f` sigmoidal (proof of Theorem 2), and no
sigmoid shape is imposed here. The model is exactly `momentField` specialized to one population; no
unproved prerequisite stability result is assumed. Nonlinear asymptotic stability is distinguished
from the spectral `EquilibriumStable`.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
Theorem 2 and its proof; https://doi.org/10.1007/s10827-011-0320-5,
preprint https://arxiv.org/abs/1008.2839. -/
public theorem correlated_equilibria_saddle_structure
    (α w I : ℝ) (f : ℝ → ℝ) (hα : 0 < α) (hf : ContDiff ℝ ∞ f) :
    let G := momentField 1 (fun _ _ => w) (fun _ => α) (fun _ => I) (fun _ => f)
    let μ : MomentIndex 1 := .inl 0
    let κ : MomentIndex 1 := .inr ⟨(0, 0), le_rfl⟩
    let f₂ := deriv (deriv f)
    let f₃ := deriv f₂
    (∀ ν Δ : ℝ,
      input 1 (fun _ _ => w) (fun _ => I) (state ν Δ ∘ Sum.inl) 0 = w * ν + I ∧
      G (state ν Δ) μ = -α * ν + f (w * ν + I) +
        (1 / 2 : ℝ) * f₂ (w * ν + I) * w ^ 2 * Δ ∧
      G (state ν Δ) κ = 2 * (-α + w * deriv f (w * ν + I)) * Δ) ∧
    (∀ ν Δ : ℝ, G (state ν Δ) = 0 → Δ ≠ 0 →
      let s := w * ν + I
      let J := jacobian G (state ν Δ)
      w * deriv f s = α ∧ w ≠ 0 ∧
      J μ μ = (1 / 2 : ℝ) * f₃ s * w ^ 3 * Δ ∧
      J μ κ = (1 / 2 : ℝ) * f₂ s * w ^ 2 ∧
      J κ μ = 2 * f₂ s * w ^ 2 * Δ ∧ J κ κ = 0 ∧
      J.det = -(f₂ s) ^ 2 * w ^ 4 * Δ ∧
      (f₂ s ≠ 0 → Δ = 2 * (α * ν - f s) / (w ^ 2 * f₂ s)) ∧
      (0 < Δ → f₂ s ≠ 0 →
        J.det < 0 ∧ EquilibriumUnstable (characteristic J) ∧
        ∃ lamMinus lamPlus : ℝ, lamMinus < 0 ∧ 0 < lamPlus ∧
          characteristic J = (X - C (lamMinus : ℂ)) * (X - C (lamPlus : ℂ)))) ∧
    (∀ ν : ℝ, w * deriv f (w * ν + I) = α → f₂ (w * ν + I) ≠ 0 →
      (∀ Δ : ℝ, G (state ν Δ) = 0 ↔
        Δ = 2 * (α * ν - f (w * ν + I)) / (w ^ 2 * f₂ (w * ν + I))) ∧
      ∃! Δ : ℝ, G (state ν Δ) = 0) ∧
    (∀ ν : ℝ, w * deriv f (w * ν + I) = α → f₂ (w * ν + I) = 0 →
      (α * ν = f (w * ν + I) → ∀ Δ : ℝ,
        G (state ν Δ) = 0 ∧ (characteristic (jacobian G (state ν Δ))).IsRoot 0) ∧
      (α * ν ≠ f (w * ν + I) → ∀ Δ : ℝ, G (state ν Δ) ≠ 0)) ∧
    (∀ ν Δ : ℝ, 0 ≤ ν → 0 < Δ → G (state ν Δ) = 0 →
      ¬AsymptoticallyStable G (state ν Δ) ∧
      ¬EquilibriumStable (characteristic (jacobian G (state ν Δ)))) ∧
    ((∀ s : ℝ, w * deriv f s = α → f₂ s ≠ 0) →
      ∀ (T : ℝ) (u : ℝ → MomentIndex 1 → ℝ), 0 < T → Function.Periodic u T →
        IsIntegralCurve u (fun _ => G) → (∀ t : ℝ, 0 ≤ u t μ ∧ 0 ≤ u t κ) →
        ¬∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂) := by
  dsimp only
  have weight {ν : ℝ} (h : w * deriv f (w * ν + I) = α) : w ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact hα.ne h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν Δ
    refine ⟨by simp [input, state], ?_, field_corr _⟩
    change field α w I f (state ν Δ) μ₁ = _
    rw [field_mean]
    change drift α w I f ν + 1 / 2 * bend w I f ν * Δ = _
    unfold drift bend
    ring
  · intro ν Δ hx hΔ
    have hs := critical_of_fixed hx hΔ
    have h : w * deriv f (w * ν + I) = α := by unfold slope at hs; linarith
    have hw := weight h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := jacobian_entries hf (state ν Δ) hs
    have hd := det_at_critical hf hs Δ
    refine ⟨h, hw, h₁, ?_, ?_, h₄, hd, fun hn => (unique_corr_iff hs hw hn Δ).mp hx, ?_⟩
    · rw [h₂]
      change 1 / 2 * bend w I f ν = _
      unfold bend
      ring
    · rw [h₃]
      change 2 * bend w I f ν * Δ = _
      unfold bend
      ring
    · intro hpos hn
      have hneg : (jacobian (field α w I f) (state ν Δ)).det < 0 := by
        rw [hd, neg_mul, neg_mul, neg_lt_zero]
        positivity
      exact ⟨hneg, opposite_roots hneg⟩
  · intro ν h hn
    have hs : slope α w I f ν = 0 := by simp [slope, h]
    have hiff := unique_corr_iff hs (weight h) hn
    exact ⟨hiff, _, (hiff _).mpr rfl, fun Δ hΔ => (hiff Δ).mp hΔ⟩
  · intro ν h hz
    have hs : slope α w I f ν = 0 := by simp [slope, h]
    have hiff (Δ : ℝ) : field α w I f (state ν Δ) = 0 ↔ α * ν = f (w * ν + I) := by
      rw [fixed_iff hs]
      simp only [drift, bend, hz, zero_mul, mul_zero, add_zero]
      constructor <;> intro he <;> linarith
    refine ⟨fun he Δ => ⟨(hiff Δ).mpr he, root_zero_of_det_zero ?_⟩,
      fun he Δ hx => he ((hiff Δ).mp hx)⟩
    simp [det_at_critical hf hs Δ, hz]
  · intro ν Δ _ hΔ hx
    have hs := critical_of_fixed hx hΔ.ne'
    have hd := det_at_critical hf hs Δ
    refine ⟨not_attracting hf hΔ hs, fun hstable => ?_⟩
    by_cases hz : deriv (deriv f) (w * ν + I) = 0
    · have hzero := root_zero_of_det_zero (by simpa [hz] using hd)
      exact lt_irrefl 0 (hstable 0 hzero)
    · have h : w * deriv f (w * ν + I) = α := by unfold slope at hs; linarith
      have hw := weight h
      have hneg : (jacobian (field α w I f) (state ν Δ)).det < 0 := by
        rw [hd, neg_mul, neg_mul, neg_lt_zero]
        positivity
      obtain ⟨z, hroot, hpos⟩ := (opposite_roots hneg).1
      exact (hstable z hroot).not_gt hpos
  · intro _ T u hT hp hu haccept
    rintro ⟨a, b, hab⟩
    exact hab (no_periodic hf hT hp hu (fun t => (haccept t).2) a b)

end

end WantedExt.Biology.CorrelatedEquilibriaSaddleWanted
