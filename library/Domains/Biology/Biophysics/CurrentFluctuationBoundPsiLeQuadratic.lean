/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The per-edge quadratic bound

For every real current, a nonzero reference current, and positive traffic,
`psi_le_quadratic` bounds the edge
function by its quadratic linear-response cost. The proof uses a tangent bound for a concave
function of the squared normalized current.

## Main results

- `psi_le_quadratic`:
  the per-edge quadratic bound.

The proof uses the private helpers
`mul_sqrt_arsinh_ge`,
`ratio_antitone`,
`radialCost`,
`radialCost_deriv`,
`radialCost_concave`,
`radialCost_tangent`,
`radialCost_sq`, and
`arsinh_abs_ratio`.

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eq. (12)
(with Ψ from Eqs. (9)–(10)) (arXiv:1512.02212).
-/

@[expose] public section

namespace Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic
open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

private lemma mul_sqrt_arsinh_ge (x : ℝ) (hx : 0 ≤ x) :
    x ≤ Real.sqrt (1 + x ^ 2) * Real.arsinh x := by
  let f : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2) * Real.arsinh t - t
  have hd (t : ℝ) : HasDerivAt f
      (t * Real.arsinh t / Real.sqrt (1 + t ^ 2)) t := by
    have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (by positivity)
    convert (((((hasDerivAt_id t).pow 2).const_add 1).sqrt
      (by dsimp; positivity)).mul (Real.hasDerivAt_arsinh t)).sub
      (hasDerivAt_id t) using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    exact div_nonneg (mul_nonneg ht0 (Real.arsinh_nonneg_iff.mpr ht0))
      (Real.sqrt_nonneg _)
  have h := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simpa [f] using h

private lemma ratio_antitone : AntitoneOn (fun t : ℝ => Real.arsinh t / t)
    (Set.Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t : ℝ => Real.arsinh t / t)
      ((t / Real.sqrt (1 + t ^ 2) - Real.arsinh t) / t ^ 2) t := by
    convert (Real.hasDerivAt_arsinh t).div (hasDerivAt_id t) ht.ne' using 1
    · rfl
    · dsimp
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht0 : 0 < t := by simpa using ht
  rw [(hd t ht0).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
  apply sub_nonpos.mpr
  exact (div_le_iff₀ (by positivity : 0 < Real.sqrt (1 + t ^ 2))).mpr
    (by simpa [mul_comm] using mul_sqrt_arsinh_ge t ht0.le)

private noncomputable def radialCost (s : ℝ) : ℝ :=
  Real.sqrt s * Real.arsinh (Real.sqrt s) - Real.sqrt (1 + s)

private lemma radialCost_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt radialCost
    (Real.arsinh (Real.sqrt s) / (2 * Real.sqrt s)) s := by
  have hroot : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hroot' : Real.sqrt (1 + s) ≠ 0 := ne_of_gt (by positivity)
  have heq : 1 + (Real.sqrt s) ^ 2 = 1 + s := by rw [Real.sq_sqrt hs.le]
  convert ((Real.hasDerivAt_sqrt hs.ne').mul
    ((Real.hasDerivAt_arsinh (Real.sqrt s)).comp s (Real.hasDerivAt_sqrt hs.ne'))).sub
    (((hasDerivAt_id s).const_add 1).sqrt (by dsimp; positivity)) using 1
  · rfl
  · dsimp
    rw [heq]
    field_simp
    ring

private lemma radialCost_concave : ConcaveOn ℝ (Set.Ici 0) radialCost := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · exact ((Real.continuous_sqrt.mul (Real.continuous_arsinh.comp Real.continuous_sqrt)).sub
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
  · intro s hs
    exact (radialCost_deriv s (by simpa using hs)).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    have hs0 : 0 < s := by simpa using hs
    have ht0 : 0 < t := by simpa using ht
    rw [(radialCost_deriv s hs0).deriv, (radialCost_deriv t ht0).deriv]
    have h := ratio_antitone (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr ht0)
      (Real.sqrt_le_sqrt hst)
    convert div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

private lemma radialCost_tangent (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    radialCost u ≤ radialCost v + (u - v) *
      (Real.arsinh (Real.sqrt v) / (2 * Real.sqrt v)) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have h := radialCost_concave.le_slope_of_hasDerivAt hu hv.le huv
      (radialCost_deriv v hv)
    rw [slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr huv)).mp h
    linarith
  · simp
  · have h := radialCost_concave.slope_le_of_hasDerivAt hv.le hu hvu
      (radialCost_deriv v hv)
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hvu)).mp h
    linarith

private lemma radialCost_sq (x : ℝ) : radialCost (x ^ 2) =
    x * Real.arsinh x - Real.sqrt (1 + x ^ 2) := by
  rw [radialCost, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.arsinh_neg]
    ring

private lemma arsinh_abs_ratio (x : ℝ) :
    Real.arsinh |x| / (2 * |x|) = Real.arsinh x / (2 * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.arsinh_neg]
    ring

/-- **The per-edge quadratic bound** (Gingrich et al. 2016, Eq. (12)). For all real `j`, every
`j̄ ≠ 0` and every `a > 0`,
`Ψ(j, j̄, a) ≤ (j - j̄)² / (4 j̄²) · 2 j̄ arsinh (j̄ / a)`.

Source: Gingrich, Horowitz, Perunov and England (2016), Eq. (12). -/
public theorem psi_le_quadratic (j jbar a : ℝ) (hjbar : jbar ≠ 0) (ha : 0 < a) :
    psi j jbar a ≤ (j - jbar) ^ 2 / (4 * jbar ^ 2) * (2 * jbar * Real.arsinh (jbar / a))
    := by
  have hb : jbar / a ≠ 0 := div_ne_zero hjbar ha.ne'
  have ht := radialCost_tangent ((j / a) ^ 2) ((jbar / a) ^ 2)
    (sq_nonneg _) (sq_pos_of_ne_zero hb)
  simp only [Real.sqrt_sq_eq_abs, arsinh_abs_ratio] at ht
  have hs (x : ℝ) : a * Real.sqrt (1 + (x / a) ^ 2) =
      Real.sqrt (a ^ 2 + x ^ 2) := by
    have h : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by
      field_simp
    rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    field_simp
  have heq : (j - jbar) ^ 2 / (4 * jbar ^ 2) *
      (2 * jbar * Real.arsinh (jbar / a)) - psi j jbar a =
      a * (radialCost ((jbar / a) ^ 2) + ((j / a) ^ 2 - (jbar / a) ^ 2) *
        (Real.arsinh (jbar / a) / (2 * (jbar / a))) - radialCost ((j / a) ^ 2)) := by
    rw [radialCost_sq, radialCost_sq]
    unfold psi
    rw [← hs j, ← hs jbar]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact mul_nonneg ha.le (sub_nonneg.mpr ht)

end Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic
