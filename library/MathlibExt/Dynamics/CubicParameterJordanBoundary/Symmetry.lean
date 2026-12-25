/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Access
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Param
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Symmetries of the inverse Boettcher coordinate in the parameter
-/

@[expose] public section

open Set Metric Filter Topology ComplexConjugate

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem IsInvCoord.eq_rad {lam : ℂ} (hlam : lam ≠ 0) {ψ : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h : IsInvCoord lam r ψ) : EqOn (psi lam) ψ (ball 0 r) :=
  ((isInvCoord_psi hlam).mono (h.le_rad hlam hr1)).eqOn hlam hr0 h

/- Conjugation of the inverse coordinate. -/
theorem IsInvCoord.conj_star {lam : ℂ} {ψ : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (h : IsInvCoord lam r ψ) :
    IsInvCoord (conj lam) r fun ω => conj (ψ (conj ω)) := by
  have hb : ∀ ω ∈ ball (0 : ℂ) r, conj ω ∈ ball (0 : ℂ) r := fun ω hω => by simpa using hω
  have hd : ∀ ω ∈ ball (0 : ℂ) r,
      HasDerivAt (fun ω => conj (ψ (conj ω))) (conj (deriv ψ (conj ω))) ω := fun ω hω => by
    have h1 := (h.hasDerivAt (hb ω hω)).conj_conj
    rw [Complex.conj_conj] at h1
    exact h1
  refine ⟨fun ω hω => (hd ω hω).differentiableAt.differentiableWithinAt, by simp [h.zero], ?_, ?_⟩
  · rw [(hd 0 (mem_ball_self hr0)).deriv, map_zero, h.deriv_zero, map_inv₀]
  · intro ω hω
    have h1 := congrArg conj (h.conj _ (hb ω hω))
    simp only [cub, map_add, map_mul, map_pow] at h1 ⊢
    exact h1

/- The symmetry `lam ↦ -lam`, `z ↦ -z`. -/
theorem IsInvCoord.neg {lam : ℂ} {ψ : ℂ → ℂ} {r : ℝ} (h : IsInvCoord lam r ψ) :
    IsInvCoord (-lam) r fun ω => -ψ ω := by
  refine ⟨h.diff.neg, by simp [h.zero], ?_, fun ω hω => ?_⟩
  · rw [deriv.fun_neg, h.deriv_zero, inv_neg]
  · rw [← h.conj ω hω]; unfold cub; ring

theorem rad_conj {lam : ℂ} (hlam : lam ≠ 0) : rad (conj lam) = rad lam := by
  have key : ∀ μ : ℂ, μ ≠ 0 → rad μ ≤ rad (conj μ) := fun μ hμ =>
    ((isInvCoord_psi hμ).conj_star (rad_pos hμ)).le_rad (by simpa using hμ) (rad_le_one hμ)
  refine le_antisymm ?_ (key lam hlam)
  have := key (conj lam) (by simpa using hlam)
  rwa [Complex.conj_conj] at this

theorem rad_neg {lam : ℂ} (hlam : lam ≠ 0) : rad (-lam) = rad lam := by
  have key : ∀ μ : ℂ, μ ≠ 0 → rad μ ≤ rad (-μ) := fun μ hμ =>
    ((isInvCoord_psi hμ).neg).le_rad (neg_ne_zero.2 hμ) (rad_le_one hμ)
  refine le_antisymm ?_ (key lam hlam)
  have := key (-lam) (neg_ne_zero.2 hlam)
  rwa [neg_neg] at this

theorem psi_conj {lam ω : ℂ} (hlam : lam ≠ 0) (hω : ω ∈ ball (0 : ℂ) (rad lam)) :
    psi (conj lam) ω = conj (psi lam (conj ω)) :=
  ((isInvCoord_psi hlam).conj_star (rad_pos hlam)).eq_rad (by simpa using hlam) (rad_pos hlam)
    (rad_le_one hlam) hω

theorem psi_neg {lam ω : ℂ} (hlam : lam ≠ 0) (hω : ω ∈ ball (0 : ℂ) (rad lam)) :
    psi (-lam) ω = -psi lam ω :=
  ((isInvCoord_psi hlam).neg).eq_rad (neg_ne_zero.2 hlam) (rad_pos hlam)
    (rad_le_one hlam) hω

theorem crit_neg (lam : ℂ) : crit (-lam) = -crit lam := by unfold crit; ring

theorem isCritPt_neg {lam ξ : ℂ} (hlam : lam ≠ 0) (h : IsCritPt lam ξ) : IsCritPt (-lam) ξ := by
  unfold IsCritPt at h ⊢
  rw [rad_neg hlam, crit_neg]
  refine h.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω using (psi_neg hlam hω).symm

theorem neg_ofReal_mem_ball {t r : ℝ} (h0 : 0 ≤ t) (h1 : t < r) : (-(t : ℂ)) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_neg]; simpa using ofReal_mem_ball h0 h1

/- The internal ray of angle one half does not meet the right half-plane. -/
theorem psi_neg_notMem_rhp {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t) (h1 : t < rad lam) :
    psi lam (-(t : ℂ)) ∉ rhp := by
  intro h
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr1 := rad_le_one hne
  have hb := ofReal_mem_ball h0.le h1
  have hb' := neg_ofReal_mem_ball h0.le h1
  have h2 : cub lam (psi lam (-(t : ℂ))) = cub lam (psi lam t) := by
    rw [hψ.conj _ hb, hψ.conj _ hb', neg_sq]
  have h3 : cub lam (psi lam t) ∈ rhp := by
    rw [hψ.conj _ hb]
    have := psi_mem_rhp hlam (t := t ^ 2) (by positivity) (by nlinarith)
    simpa using this
  have h4 := cub_injOn_rhp hlam h (psi_mem_rhp hlam h0 h1) (h2 ▸ h3) h2
  have h5 := hψ.injOn hne hr1 (rad_pos hne) hb' hb h4
  have h6 : (t : ℂ) = 0 := self_eq_neg.1 h5.symm
  exact h0.ne' (by exact_mod_cast h6)

theorem sq_eq_critQ_of_isCritPt {lam ξ : ℂ} (hlam : lam ≠ 0) (hp : lam ∈ paramSet)
    (hξ : ξ ∈ sphere (0 : ℂ) (rad lam)) (h : IsCritPt lam ξ) : ξ ^ 2 = critQ lam := by
  have hr := (rad_lt_one_iff hlam).2 hp
  have h0 := rad_pos hlam
  obtain ⟨w, hw, hwe⟩ := (isInvCoord_psi hlam).exists_limit h0 hr hξ
  have hn : ‖ξ‖ = rad lam := by simpa using hξ
  have hcl : ξ ∈ closure (ball (0 : ℂ) (rad lam)) := by
    rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hξ
  have hne : (𝓝[ball (0 : ℂ) (rad lam)] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [tendsto_nhds_unique hw h] at hwe
  exact (critQ_eq hlam (by
    rw [mem_ball_zero_iff, norm_pow, hn]; nlinarith) hwe.symm).symm

namespace IsParam

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

theorem ne_zero (h : IsParam U Ψ Θ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (h0 : ζ ≠ 0) : Ψ ζ ≠ 0 := by
  intro h1
  have h2 := h.left_inv ζ hζ
  have h3 := h.left_inv 0 (mem_ball_self one_pos)
  rw [h.zero] at h3
  rw [h1, h3] at h2; exact h0 h2.symm

end IsParam

end MathlibExt.Dynamics.CubicParameterJordanBoundary
