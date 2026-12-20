/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathlibExt.Analysis.Calculus.ContDiffGermExtension
import MathlibExt.Analysis.Calculus.Hessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Sharp residual bounds for a one-dimensional Dirichlet problem -/

public section

open Set Filter
open scoped Topology

namespace Real

private noncomputable abbrev profile (k r M x : ℝ) := M / k^2 * (1 - cosh (k*x) / cosh (k*r))

private lemma profile_nonneg {k r M x : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hx : x ∈ Icc (-r) r) : 0 ≤ profile k r M x := by
  apply mul_nonneg (div_nonneg hM (sq_nonneg k)); apply sub_nonneg.mpr
  apply (div_le_one₀ (cosh_pos _)).mpr; apply cosh_le_cosh.mpr
  simp only [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _)

private lemma profile_residual {k : ℝ} (hk : 0 < k) (r M x : ℝ) :
    iteratedDeriv 2 (profile k r M) x - k^2 * profile k r M x = -M := by
  have lin (t : ℝ) : HasDerivAt (fun y : ℝ => k*y) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have e : deriv (profile k r M) = fun t => (M / k^2) * (-(sinh (k*t) * k / cosh (k*r))) :=
    funext fun t => (((((lin t).cosh).div_const _).const_sub 1).const_mul _).deriv
  have d := (((((lin x).sinh.mul_const k).div_const (cosh (k*r))).fun_neg).const_mul (M/k^2)).deriv
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, e, d]
  dsimp [profile]; field_simp [hk.ne', (cosh_pos (k*r)).ne']; ring

private lemma minimum_principle {a b : ℝ} {v q : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hs : ContDiffOn ℝ 2 v (Ioo a b)) (ha : 0 ≤ v a) (hb : 0 ≤ v b)
    (hq : ∀ x ∈ Ioo a b, 0 < q x) (hineq : ∀ x ∈ Ioo a b, iteratedDeriv 2 v x ≤ q x * v x)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ v x := by
  by_contra! hneg
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hv
  have hny := (isMinOn_iff.mp hmin x hx).trans_lt hneg
  have hyi : y ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hm := hmin.isLocalMin (Icc_mem_nhds hyi.1 hyi.2)
  obtain ⟨g, hg, he⟩ := hs.exists_contDiff_eventuallyEq (n := 2) isOpen_Ioo hyi
  have h2 : 0 ≤ iteratedDeriv 2 g y := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hm.congr he.symm).deriv_deriv_nonneg hg
  rw [he.iteratedDeriv_eq 2] at h2
  exact (not_lt_of_ge h2) ((hineq y hyi).trans_lt (mul_neg_of_pos_of_neg (hq y hyi) hny))

/-- **Pointwise Dirichlet residual bound for a positive potential.** Let $r,k>0$ and $M\ge0$.
Suppose $u$ is continuous on $[-r,r]$, twice continuously differentiable on $(-r,r)$, and zero
at both endpoints. If $q(x)\ge k^2$ and $|u''(x)-q(x)u(x)|\le M$ throughout the open interval,
then $|u(x)|\le (M/k^2)(1-\cosh(kx)/\cosh(kr))$ for all $x\in[-r,r]$.

Source: proved here. -/
theorem abs_le_cosh_dirichlet_envelope {r k M : ℝ} (hr : 0 < r) (hk : 0 < k) (hM : 0 ≤ M)
    {u q : ℝ → ℝ} (hu : ContinuousOn u (Icc (-r) r)) (hs : ContDiffOn ℝ 2 u (Ioo (-r) r))
    (hl : u (-r) = 0) (hh : u r = 0) (hq : ∀ x ∈ Ioo (-r) r, k ^ 2 ≤ q x)
    (he : ∀ x ∈ Ioo (-r) r, |iteratedDeriv 2 u x - q x * u x| ≤ M) {x : ℝ}
    (hx : x ∈ Icc (-r) r) : |u x| ≤ M / k ^ 2 * (1 - cosh (k * x) / cosh (k * r)) := by
  let B := profile k r M
  have hB : ContDiff ℝ 2 B := by dsimp [B, profile]; fun_prop
  have h₀ : B (-r) = 0 := by simp [B, profile, (cosh_pos (k*r)).ne']
  have h₁ : B r = 0 := by simp [B, profile, (cosh_pos (k*r)).ne']
  have upper (v : ℝ → ℝ) (hv : ContinuousOn v (Icc (-r) r)) (h₂ : ContDiffOn ℝ 2 v (Ioo (-r) r))
      (va : v (-r) = 0) (vb : v r = 0)
      (H : ∀ y ∈ Ioo (-r) r, -M ≤ iteratedDeriv 2 v y - q y * v y) : v x ≤ B x := by
    apply sub_nonneg.mp
    apply minimum_principle (v := fun t => B t - v t) (q := q)
      (hB.continuous.continuousOn.sub hv) (hB.contDiffOn.sub h₂)
      (by simp [h₀, va]) (by simp [h₁, vb]) (fun y hy => (sq_pos_of_pos hk).trans_le (hq y hy)) _ hx
    intro y hy
    rw [iteratedDeriv_fun_sub hB.contDiffAt ((h₂ y hy).contDiffAt (isOpen_Ioo.mem_nhds hy))]
    have hp : iteratedDeriv 2 B y - k^2 * B y = -M := profile_residual hk r M y
    have hb : 0 ≤ B y := profile_nonneg hr hM (Ioo_subset_Icc_self hy)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hq y hy)) hb, H y hy]
  apply abs_le.mpr; constructor
  · have h := upper (fun y => -u y) hu.neg hs.neg (by simp [hl]) (by simp [hh]) (fun y hy => by
      rw [iteratedDeriv_fun_neg]; linarith [(abs_le.mp (he y hy)).2])
    change -B x ≤ u x; linarith
  · exact upper u hu hs hl hh (fun y hy => (abs_le.mp (he y hy)).1)

/-- **Best uniform Dirichlet residual constant over positive potentials.**
Let $r,k>0$ and $C\in\mathbb{R}$. Then $|u(x)|\le C$ for every real potential $q$ with $q\ge k^2$ on
$(-r,r)$, every $u$ that is continuous on $[-r,r]$, twice continuously differentiable on $(-r,r)$,
zero at both endpoints and satisfies $|u''-qu|\le1$ on $(-r,r)$, and every $x\in[-r,r]$, if and only
if $C\ge(1-1/\cosh(kr))/k^2$.

Source: proved here. -/
theorem dirichlet_uniform_bound_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (C : ℝ) :
    (∀ u q : ℝ → ℝ, ContinuousOn u (Icc (-r) r) → ContDiffOn ℝ 2 u (Ioo (-r) r) →
      u (-r) = 0 → u r = 0 → (∀ x ∈ Ioo (-r) r, k ^ 2 ≤ q x) →
      (∀ x ∈ Ioo (-r) r, |iteratedDeriv 2 u x - q x * u x| ≤ 1) →
      ∀ x ∈ Icc (-r) r, |u x| ≤ C) ↔ (1 - 1 / cosh (k * r)) / k ^ 2 ≤ C := by
  let B := profile k r 1
  have e : B 0 = (1 - 1 / cosh (k*r)) / k^2 := by dsimp [B, profile]; simp; ring
  constructor
  · intro H
    have hB : ContDiff ℝ 2 B := by dsimp [B, profile]; fun_prop
    have hz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    have hforce (x : ℝ) : |iteratedDeriv 2 B x - k^2 * B x| ≤ 1 := by
      rw [show iteratedDeriv 2 B x - k^2 * B x = -1 from profile_residual hk r 1 x]; norm_num
    have he := H B (fun _ => k^2) hB.continuous.continuousOn hB.contDiffOn
      (by simp [B, profile, (cosh_pos (k*r)).ne']) (by simp [B, profile, (cosh_pos (k*r)).ne'])
      (fun _ _ => le_rfl) (fun x _ => hforce x) 0 hz
    exact e ▸ (le_abs_self _).trans he
  · intro H u q hu hs ha hb hq he x hx
    apply (abs_le_cosh_dirichlet_envelope hr hk zero_le_one hu hs ha hb hq he hx).trans
    apply le_trans _ H; rw [← e]; change profile k r 1 x ≤ profile k r 1 0
    simp only [profile, mul_zero, cosh_zero]; gcongr; exact one_le_cosh _

end Real
