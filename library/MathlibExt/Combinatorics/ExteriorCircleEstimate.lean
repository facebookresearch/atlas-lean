/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exterior circle estimate for a torus integral

For a point `p` with `d ≥ 2` nonzero complex coordinates, take a compact subset of the torus
of the first `d - 1` coordinate moduli and a circle of radius `R > ‖p_d‖`. Holomorphy of `F`
on an open neighbourhood of their product gives a uniform bound there. In the scaled integral,
the first `d - 1` radii cancel. The last radius yields exponential decay near any real unit
ℓ¹-direction with positive last coordinate.
-/

open Metric Set
open scoped Real Topology

namespace MultivariateLaurent

/-- Let $d = n+2$ and let $p$ have $d$ nonzero complex coordinates. Take a compact set $E$
in the product of the first $d-1$ circles $|z_j| = |p_j|$, and a radius $R > |p_d|$.
Suppose $F(z,w)$ is holomorphic on an open set $\Omega$ containing $E \times \{w : |w| = R\}$.
For a nonnegative integer multi-index $r$, integrate $F(z,w) w^{-r_d-1}$ around this last
circle, then multiply by $\prod_{j<d} z_j^{-r_j-1}$ and integrate over $E$. Both integrals use
increasing angles. Write $J_r$ for the result divided by $(2\pi i)^d$ and $p^r = \prod_j p_j^{r_j}$.

Fix a real direction $\rho$ of $\ell^1$-norm one with $\rho_d > 0$. There is a constant
$C_0 > 0$ with $|p^r J_r| \le C_0 (|p_d|/R)^{r_d}$ for all $r$, including zero. There are also
a neighbourhood $U$ of $\rho$ in the real $\ell^1$-unit sphere and constants $c,C > 0$ such that
$|p^r J_r| \le C e^{-c |r|_1}$ whenever $r \ne 0$ and $r/|r|_1 \in U$, where $|r|_1 = \sum_j r_j$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(expanded second edition, proof of Lemma 10.57,
printed pp. 345–346) (not read; unverified)][pemantle2024acsv]. -/
public theorem exterior_circle_estimate {n : ℕ} (p : Fin (n + 2) → ℂ) (hp : ∀ j, p j ≠ 0)
    (E : Set (Fin (n + 1) → ℂ)) (hE : IsCompact E)
    (hT : ∀ z ∈ E, ∀ j : Fin (n + 1), ‖z j‖ = ‖p j.castSucc‖)
    (R : ℝ) (hR : ‖p (Fin.last (n + 1))‖ < R)
    (F : (Fin (n + 1) → ℂ) × ℂ → ℂ) (Ω : Set ((Fin (n + 1) → ℂ) × ℂ))
    (hΩ : IsOpen Ω) (hsub : E ×ˢ sphere 0 R ⊆ Ω) (hF : DifferentiableOn ℂ F Ω)
    (ρ : Fin (n + 2) → ℝ) (hρ : ∑ j, |ρ j| = 1) (hpos : 0 < ρ (Fin.last (n + 1))) :
    let d := Fin.last (n + 1)
    let f (r : Fin (n + 2) → ℕ) (z : Fin (n + 1) → ℂ) :=
      (∏ j, (z j ^ (r j.castSucc + 1))⁻¹) * ∮ w in C(0, R), F (z, w) * (w ^ (r d + 1))⁻¹
    let J (r : Fin (n + 2) → ℕ) := ((2 * π * Complex.I) ^ (n + 2))⁻¹ *
      torusIntegral (E.indicator (f r)) 0 (fun j ↦ ‖p j.castSucc‖)
    let size (r : Fin (n + 2) → ℕ) := ∑ j, (r j : ℝ)
    let S := {σ : Fin (n + 2) → ℝ | ∑ j, |σ j| = 1}
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : Fin (n + 2) → ℕ,
      ‖(∏ j, p j ^ r j) * J r‖ ≤ C₀ * (‖p d‖ / R) ^ r d) ∧
    ∃ U ⊆ S, ρ ∈ U ∧ U ∈ 𝓝[S] ρ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r : Fin (n + 2) → ℕ, r ≠ 0 → (fun j ↦ (r j : ℝ) / size r) ∈ U →
        ‖(∏ j, p j ^ r j) * J r‖ ≤ C * Real.exp (-c * size r) := by
  intro d f J size S
  have hR' : 0 < R := (norm_nonneg _).trans_lt hR
  have hcont : ContinuousOn F (E ×ˢ sphere 0 R) := fun _ hx ↦
    (hF.differentiableAt (hΩ.mem_nhds (hsub hx))).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (hE.prod (isCompact_sphere 0 R)).exists_bound_of_continuousOn hcont
  let M := max 1 B
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have bound (r : Fin (n + 2) → ℕ) : ‖(∏ j, p j ^ r j) * J r‖ ≤ M * (‖p d‖ / R) ^ r d := by
    have hf (z : Fin (n + 1) → ℂ) : ‖E.indicator (f r) z‖ ≤
        (∏ j : Fin (n + 1), (‖p j.castSucc‖ ^ (r j.castSucc + 1))⁻¹) *
          (2 * π * R * (M * (R ^ (r d + 1))⁻¹)) := by
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        simp only [f, norm_mul, norm_prod, norm_inv, norm_pow, hT z hz]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply circleIntegral.norm_integral_le_of_norm_le_const hR'.le
        intro w hw
        have hw' : ‖w‖ = R := by simpa only [mem_sphere, dist_zero_right] using hw
        rw [norm_mul, norm_inv, norm_pow, hw']
        exact mul_le_mul_of_nonneg_right ((hB (z, w) ⟨hz, hw⟩).trans (le_max_right _ _))
          (by positivity)
      · rw [indicator_of_notMem hz, norm_zero]
        positivity
    have ht := norm_torusIntegral_le_of_norm_le_const (f := E.indicator (f r))
      (c := 0) (R := fun j ↦ ‖p j.castSucc‖) fun θ ↦ hf _
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_prod]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)).trans ?_
    have hA : 0 < ∏ j : Fin (n + 1), ‖p j.castSucc‖ :=
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hp _)
    have hP : 0 < ∏ j : Fin (n + 1), ‖p j.castSucc‖ ^ r j.castSucc :=
      Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr (hp _)) _
    have hπ : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp
    rw [Fin.prod_univ_castSucc, hπ, div_pow]
    simp only [d, norm_pow, abs_norm, pow_succ, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
    field_simp
    exact le_rfl
  refine ⟨⟨M, hM, bound⟩, ?_⟩
  -- Near ρ the last index accounts for at least a fixed fraction of the total degree.
  let V := {σ : Fin (n + 2) → ℝ | ρ d / 2 < σ d}
  have hV : V ∈ 𝓝 ρ := (isOpen_lt continuous_const (continuous_apply d)).mem_nhds
    (half_lt_self hpos)
  have hq : 0 < ‖p d‖ / R := div_pos (norm_pos_iff.mpr (hp _)) hR'
  have hlog := Real.log_neg hq ((div_lt_one hR').mpr hR)
  refine ⟨S ∩ V, inter_subset_left, ⟨hρ, half_lt_self hpos⟩,
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV),
    -(ρ d / 2 * Real.log (‖p d‖ / R)), M,
    neg_pos.mpr (mul_neg_of_pos_of_neg (half_pos hpos) hlog), hM, ?_⟩
  intro r hr hu
  have hs : 0 < size r := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
    exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨i, Finset.mem_univ i, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)⟩
  have hd : ρ d / 2 * size r < r d := (lt_div_iff₀ hs).mp hu.2
  refine (bound r).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  apply (Real.log_le_iff_le_exp (pow_pos hq _)).mp
  rw [Real.log_pow, neg_neg, mul_right_comm]
  exact mul_le_mul_of_nonpos_right hd.le hlog.le

end MultivariateLaurent
