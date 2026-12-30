/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The single-class antigenicity model

The four coordinates are the healthy and infected cell populations, followed by the
infectious and noninfectious populations. Concavity controls the incidence function on
the nonnegative half-line. To handle arbitrary solutions at the boundary, we also need
a one-sided estimate on its negative arguments, not smoothness there.

Source: F. Dubois, H. V. J. Le Meur and C. Reiss, *Mathematical modeling of antigenicity
for HIV dynamics*, arXiv:0810.2988, §§3-4 and 4-1 (not read; unverified).
-/

open Set Filter Topology

namespace Domains.Biology.Epidemiology.Antigenicity

@[expose] public noncomputable section

/-- Parameters of the dimensionless single-class system with positive `β, τ, ω, α, ζ`,
nonnegative burst size `a` and infectious fraction `0 < θ < 1`. -/
structure Parameters where
  /-- Turnover rate of healthy cells. -/
  β : ℝ
  /-- Infection time scale. -/
  τ : ℝ
  /-- Coefficient of antigen-driven production. -/
  ω : ℝ
  /-- Loss rate of infected cells. -/
  α : ℝ
  /-- Clearance coefficient. -/
  ζ : ℝ
  /-- Burst size. -/
  a : ℝ
  /-- Infectious fraction. -/
  θ : ℝ
  hβ : 0 < β
  hτ : 0 < τ
  hω : 0 < ω
  hα : 0 < α
  hζ : 0 < ζ
  ha : 0 ≤ a
  hθ : θ ∈ Ioo (0 : ℝ) 1

/-- A saturation response is concave on `[0,∞)`, vanishes with unit derivative at zero,
tends to one at infinity and is bounded on `(-∞,0]`. The derivative at zero is two-sided;
no regularity at strictly negative inputs is assumed. -/
structure Saturating (J : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Ici 0) J
  zero : J 0 = 0
  slope : HasDerivAt J 1 0
  limit : Tendsto J atTop (𝓝 1)
  bounded : ∃ M : ℝ, ∀ x ≤ 0, |J x| ≤ M

/-- A state is in the biological region if `T > 0` and `U,V,W ≥ 0` in that order. -/
def Admissible (x : Fin 4 → ℝ) : Prop := 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3

/-- Single-class field in the order `T,U,V,W`, with time in days. The quotient at `T = 0`
is totalized to zero. The incidence term there vanishes because of the factor `T`. -/
def field (P : Parameters) (J : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let incidence := x 0 / P.τ * J (x 2 / x 0)
  ![P.β * (1 - x 0) - incidence + P.ω * (x 2 + x 3) * x 0,
    incidence - P.α * x 1, P.a * P.θ * x 1 - P.ζ * x 2 * x 0,
    P.a * (1 - P.θ) * x 1 - P.ζ * x 3 * x 0]

/-- Weighted population `T + U + (ω/ζ)(V + W)`. -/
def total (P : Parameters) (x : Fin 4 → ℝ) : ℝ :=
  x 0 + x 1 + P.ω / P.ζ * (x 2 + x 3)

/-- Net coefficient numerator `aω − αζ` in the weighted population equation. -/
def Parameters.eta (P : Parameters) := P.a * P.ω - P.α * P.ζ

/-- The magnitude of the coefficient of `U` in the weighted population equation. -/
def Parameters.gamma (P : Parameters) := |P.eta / P.ζ|

variable {J : ℝ → ℝ}

namespace Saturating

/-- Every saturating response is nondecreasing on the nonnegative half-line. -/
theorem monotoneOn (h : Saturating J) : MonotoneOn J (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ht : Tendsto (fun z => (J z - J y) / (z - y)) atTop (𝓝 0) :=
    (h.limit.sub_const _).div_atTop (by
      simpa only [id_eq, sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-y) tendsto_id)
  have hsec : 0 ≤ (J y - J x) / (y - x) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop y] with z hz
    exact h.concave.slope_anti_adjacent hx (mem_Ici.mpr (le_trans hy hz.le)) hlt hz
  rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hsec
  exact sub_nonneg.mp hsec

/-- On nonnegative inputs the saturation response is between zero and one. -/
theorem bounds (h : Saturating J) (x : ℝ) (hx : 0 ≤ x) : J x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨h.zero.ge.trans (h.monotoneOn le_rfl hx hx), ?_⟩
  apply ge_of_tendsto h.limit
  filter_upwards [eventually_ge_atTop x] with y hy using h.monotoneOn hx (hx.trans hy) hy

private theorem secant_le (h : Saturating J) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    J y - J x ≤ y - x := by
  have hz {z : ℝ} (hpos : 0 < z) : (J z - J 0) / (z - 0) ≤ 1 := by
    rw [← slope_def_field]
    exact h.concave.slope_le_of_hasDerivAt le_rfl hpos.le hpos h.slope
  rw [← div_le_one (sub_pos.mpr hxy)]
  rcases hx.eq_or_lt with rfl | hp
  · exact hz hxy
  · exact (h.concave.slope_anti_adjacent le_rfl (hx.trans hxy.le) hp hxy).trans (hz hp)

/-- The response clipped to nonnegative arguments is 1-Lipschitz on the real line. -/
theorem lipschitz_clipped (h : Saturating J) : LipschitzWith 1 (fun x : ℝ => J (max x 0)) := by
  have hs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : J y - J x ≤ |y - x| := by
    rcases lt_or_ge x y with hxy | hxy
    · exact (h.secant_le hx hxy).trans (le_abs_self _)
    · exact (sub_nonpos.mpr (h.monotoneOn hy hx hxy)).trans (abs_nonneg _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hclip := (lipschitzWith_posPart (α := ℝ)).dist_le_mul x y
  change dist (max x 0) (max y 0) ≤ _ at hclip
  refine le_trans ?_ hclip
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨hs (le_max_right _ _) (le_max_right _ _), by
    rw [abs_sub_comm]; exact hs (le_max_right _ _) (le_max_right _ _)⟩

/-- Differentiability at zero and boundedness on the negative half-line give a single
`C ≥ 0` with `J x ≥ C x` there. No Lipschitz condition on the negative half-line is needed. -/
theorem negative_lower (h : Saturating J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≤ 0, C * x ≤ J x := by
  obtain ⟨M, hM⟩ := h.bounded
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → _root_.slope J 0 x < 2 := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using
      (hasDerivAt_iff_tendsto_slope.mp h.slope).eventually_lt_const one_lt_two
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  let C := max 2 (M / δ)
  have hC : (2 : ℝ) ≤ C := le_max_left _ _
  have hc : 0 ≤ C := le_trans zero_le_two hC
  refine ⟨C, hc, fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hneg
  · simp [h.zero]
  by_cases hsmall : -x < δ
  · have hs := hlocal (y := x) (by rwa [Real.dist_eq, sub_zero, abs_of_neg hneg]) hneg.ne
    rw [slope_def_field, h.zero, sub_zero, sub_zero] at hs
    exact (div_le_iff_of_neg hneg).mp (hs.le.trans hC)
  · have hm : M ≤ C * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hc
    linarith [neg_le_abs (J x), hM x hx]

end Saturating
end
end Domains.Biology.Epidemiology.Antigenicity
