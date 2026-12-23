/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.PlaneCurves
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! # Centered chords of unit-speed plane curves -/

public section

open Filter Real
open scoped Topology
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace PlaneCurve

private lemma coord_d {G : ℝ → Plane} {t : ℝ} {w : Plane} (h : HasDerivAt G w t) (j : Fin 2) :
    HasDerivAt (fun s => G s j) (w j) t :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) j).hasFDerivAt.comp_hasDerivAt t h

private lemma det_d {F G : ℝ → Plane} {t : ℝ} {v w : Plane}
    (hf : HasDerivAt F v t) (hg : HasDerivAt G w t) :
    HasDerivAt (fun s => det2 (F s) (G s)) (det2 v (G t) + det2 (F t) w) t := by
  apply (((coord_d hf 0).fun_mul (coord_d hg 1)).fun_sub
    ((coord_d hf 1).fun_mul (coord_d hg 0))).congr_deriv
  simp only [det2]; ring

private lemma normal_third {γ : ℝ → Plane} (hg : ContDiff ℝ 3 γ) (t : ℝ)
    (h : ∀ᶠ u in 𝓝 0, det2 (velocity γ t) (γ (t + u) - γ (t - u)) = 0) :
    det2 (velocity γ t) (deriv (deriv (velocity γ)) t) = 0 := by
  let N : Plane →L[ℝ] ℝ := (velocity γ t 0) • EuclideanSpace.proj 1 -
    (velocity γ t 1) • EuclideanSpace.proj 0
  let g := N ∘ γ
  have hc : ContDiff ℝ 3 g := N.contDiff.comp hg
  have he : (fun u => g (t+u) - g (t-u)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h] with u hu
    change N (γ (t+u)) - N (γ (t-u)) = 0; rw [← map_sub]; exact hu
  have H := he.iteratedDeriv_eq 3
  have hplus : ContDiff ℝ 3 (fun u => g (t + u)) := hc.comp (contDiff_const.add contDiff_id)
  have hminus : ContDiff ℝ 3 (fun u => g (t - u)) := hc.comp (contDiff_const.sub contDiff_id)
  rw [iteratedDeriv_fun_sub hplus.contDiffAt hminus.contDiffAt, iteratedDeriv_comp_const_add,
    iteratedDeriv_comp_const_sub] at H
  have e : iteratedDeriv 3 g t = 0 := by
    norm_num [iteratedDeriv_const] at H; linarith
  have d {F : ℝ → Plane} (hd : Differentiable ℝ F) : deriv (N ∘ F) = N ∘ deriv F :=
    funext fun s => (N.hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt).deriv
  rw [iteratedDeriv_eq_iterate] at e
  change deriv (deriv (deriv (N ∘ γ))) t = 0 at e
  rw [d (hg.differentiable (by norm_num)), d (hg.deriv' (n := 2) |>.differentiable (by norm_num)),
    d ((hg.deriv' (n := 2)).deriv' (n := 1) |>.differentiable (by norm_num))] at e
  exact e

/-- **Centered chord for a plane curve with uniformly turning tangent.** Let $\gamma$ be a
differentiable plane curve with velocity $(\cos(kt+b),\sin(kt+b))$ for all real $t$.
Its chord $\gamma(t+h)-\gamma(t-h)$ equals $m\gamma'(t)$, where $m=2h$ if $k=0$ and
$m=2\sin(kh)/k$ otherwise, for all real $t,h$.

Source: proved here. -/
theorem centered_chord_of_uniform_turn {γ : ℝ → Plane} (hg : Differentiable ℝ γ) {k b : ℝ}
    (hv : ∀ t, velocity γ t = !₂[cos (k * t + b), sin (k * t + b)]) (t h : ℝ) :
    γ (t + h) - γ (t - h) = (if k = 0 then 2 * h else 2 * sin (k * h) / k) • velocity γ t := by
  let m (u : ℝ) := if k = 0 then 2*u else 2*sin (k*u)/k
  have dm (u : ℝ) : HasDerivAt m (2*cos (k*u)) u := by
    by_cases hk : k = 0
    · subst k; simpa [m] using (hasDerivAt_id' u).const_mul 2
    · simp only [m, ite_eq_right hk]
      apply (((((hasDerivAt_id' u).const_mul k).sin).const_mul 2).div_const k).congr_deriv
      field_simp
  have sumv (u : ℝ) : velocity γ (t+u) + velocity γ (t-u) = (2*cos (k*u)) • velocity γ t := by
    rw [hv, hv, hv, show k*(t+u)+b = (k*t+b)+k*u by ring, show k*(t-u)+b = (k*t+b)-k*u by ring]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [cos_add, cos_sub, sin_add, sin_sub] <;> ring
  let F (u : ℝ) := γ (t+u) - γ (t-u) - m u • velocity γ t
  have hd (u : ℝ) : HasDerivAt F 0 u := by
    have a := ((hg (t+u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_add t))
    have b' := ((hg (t-u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_sub t))
    have es : deriv γ (t+u) + deriv γ (t-u) = (2*cos (k*u)) • velocity γ t := sumv u
    simpa [F, Function.comp_def, sub_neg_eq_add, es] using
      ((a.fun_sub b').fun_sub ((dm u).smul_const (velocity γ t)))
  have e := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) h 0
  exact sub_eq_zero.mp (by simpa [F, m] using e)

/-- **Local midpoint tangency characterizes uniformly turning unit-speed curves.** Let
$\gamma:\mathbb R\to\mathbb R^2$ be a unit-speed $C^3$ curve. At every $t$, all sufficiently
short centered chords $\gamma(t+h)-\gamma(t-h)$ are parallel to $\gamma'(t)$, allowing a zero
chord, if and only if there are real $k,b$ with $\gamma'(t)=(\cos(kt+b),\sin(kt+b))$ for
all $t$.

Source: proved here. -/
theorem local_midpoint_tangent_iff_uniform_turn {γ : ℝ → Plane} (hg : ContDiff ℝ 3 γ)
    (hu : ∀ t, ‖velocity γ t‖ = 1) :
    (∀ t, ∀ᶠ h in 𝓝 0, det2 (velocity γ t) (γ (t + h) - γ (t - h)) = 0) ↔
    ∃ k b : ℝ, ∀ t, velocity γ t = !₂[cos (k * t + b), sin (k * t + b)] := by
  constructor
  · intro hc
    let v := velocity γ
    let K (t : ℝ) := det2 (v t) (deriv v t)
    have hv : ContDiff ℝ 2 v := hg.deriv'
    have hd (t : ℝ) : HasDerivAt K 0 t := by
      have h₁ := (hv.differentiable (by norm_num) t).hasDerivAt
      have h₂ := (hv.differentiable_deriv_two t).hasDerivAt
      have e : det2 (deriv v t) (deriv v t) = 0 := by simp [det2, mul_comm]
      simpa [K, e, normal_third hg t (hc t), v] using det_d h₁ h₂
    have hK (t : ℝ) := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    have h₂ : ContDiff ℝ 2 γ := hg.of_le (by norm_num)
    obtain ⟨θ,hθ⟩ := exists_isTangentAngleLift h₂ hu
    have dθ (t : ℝ) : HasDerivAt θ (K 0) t := by
      rw [← hK t, show K t = deriv θ t from (signedCurvature_eq_det2 h₂ hθ t).symm]
      exact (hθ.smooth.differentiable (by norm_num) t).hasDerivAt
    have dz (t : ℝ) : HasDerivAt (fun t => θ t - K 0 * t) 0 t := by
      simpa using (dθ t).fun_sub ((hasDerivAt_id' t).const_mul (K 0))
    refine ⟨K 0, θ 0, fun t => ?_⟩
    have e := is_const_of_deriv_eq_zero (fun u => (dz u).differentiableAt)
      (fun u => (dz u).deriv) t 0
    change θ t - K 0 * t = θ 0 - K 0 * 0 at e
    rw [hθ.velocity_eq, show θ t = K 0 * t + θ 0 by linarith]
  · rintro ⟨k,b,hv⟩ t
    apply Eventually.of_forall; intro h
    rw [centered_chord_of_uniform_turn (hg.differentiable (by norm_num)) hv]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

end PlaneCurve
