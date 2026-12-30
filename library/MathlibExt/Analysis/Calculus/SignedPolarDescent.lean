/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Descent from signed polar coordinates

A full turn preserves a polar point, and a half turn compensates for reversing the radius.
Every angular representative of the origin must also have the same value. These conditions
allow a function of signed polar coordinates to define a function of the Cartesian point.
-/

@[expose] public section

open Complex Set Function
open scoped Real ContDiff Topology

namespace SignedPolarDescent

private noncomputable abbrev point (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)

private theorem flip_point (r θ : ℝ) : point (-r) (θ + π) = point r θ := by
  simp [point, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

private theorem turn_point (r θ : ℝ) : point r (θ + 2 * π) = point r θ := by
  simp [point, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

private noncomputable abbrev cartesian {A : Type*} (φ : ℝ × ℝ → A) : ℂ → A :=
  φ ∘ Complex.polarCoord

private theorem cartesian_point {A : Type*} {φ : ℝ × ℝ → A}
    (hz : ∀ θ, φ (0, θ) = φ (0, 0)) (hf : ∀ r θ, φ (-r, θ + π) = φ (r, θ)) (r θ : ℝ) :
    cartesian φ (point r θ) = φ (r, θ) := by
  -- Applying `hf` twice gives `2π`-periodicity in the angle.
  have hp (s : ℝ) : Periodic (fun θ => φ (s, θ)) (2 * π) := fun t => by
    have e : ((s, t + 2 * π) : ℝ × ℝ) = (-(-s), t + π + π) := by
      simp only [Prod.mk.injEq, neg_neg, true_and]; ring
    change φ (s, t + 2 * π) = φ (s, t)
    rw [e, hf (-s) (t + π), hf s t]
  have pos (s t : ℝ) (hs : 0 < s) : cartesian φ (point s t) = φ (s, t) := by
    simp only [cartesian, Function.comp_apply, Complex.polarCoord_apply, point, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hs.le,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.arg_real_mul _ hs, Complex.arg_exp_mul_I]
    exact (hp s).sub_zsmul_eq (x := t) _
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [← flip_point r θ, pos _ _ (neg_pos.mpr hr), hf]
  · simpa [cartesian, Function.comp_apply, Complex.polarCoord_apply, point] using (hz θ).symm
  · exact pos _ _ hr

/-- **Criterion for signed polar data to define a Cartesian function.**
There is a unique $g:\mathbb C\to A$ with $g(r e^{i\theta})=\varphi(r,\theta)$ for all real
$r,\theta$ exactly when the values at radius zero are independent of angle and replacing
$(r,\theta)$ by $(-r,\theta+\pi)$ preserves the value. Applying the second condition twice shows
that each angular slice has period $2\pi$, so that condition need not be assumed.

Source: Sufficiency for real-valued smooth data, assuming $2\pi$-periodicity as well, is posed
as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6,
Exercise 8.6.4, p. 62; it is the special case of the implication from right to left. The
converse, explicit uniqueness, formulation without any smoothness or target structure, and the
redundancy of periodicity are derived here. -/
theorem existsUnique_cartesian_iff {A : Type*} (φ : ℝ × ℝ → A) :
    (∃! g : ℂ → A, ∀ r θ : ℝ, g (r * Complex.exp (θ * I)) = φ (r, θ)) ↔
      (∀ θ, φ (0, θ) = φ (0, 0)) ∧ ∀ r θ, φ (-r, θ + π) = φ (r, θ) := by
  constructor
  · rintro ⟨g, hg, -⟩
    refine ⟨fun θ => ?_, fun r θ => ?_⟩
    · simp only [← hg, Complex.ofReal_zero, zero_mul]
    · exact (hg (-r) (θ + π)).symm.trans ((congrArg g (flip_point r θ)).trans (hg r θ))
  · rintro ⟨hz, hf⟩
    refine ⟨cartesian φ, cartesian_point hz hf, fun g hg => ?_⟩
    funext z
    simpa only [cartesian, Function.comp_apply, Complex.polarCoord_apply,
      norm_mul_exp_arg_mul_I] using hg ‖z‖ z.arg

/-- **Smooth signed polar data descend smoothly away from the origin.**
Suppose $\varphi:\mathbb R^2\to\mathbb R$ is $C^k$ on the open half-plane $\{(r,\theta) : r>0\}$,
constant in angle at radius zero and invariant under $(r,\theta)\mapsto(-r,\theta+\pi)$. Then it
defines a function $g$ on the entire Cartesian plane, satisfying
$g(r e^{i\theta})=\varphi(r,\theta)$ for every signed radius and angle. Its restriction to the
punctured plane is $C^k$; in particular this includes nonzero points on the argument branch cut.
No $2\pi$-periodicity in angle needs to be assumed: it follows from the invariance.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.6, Exercise 8.6.4, p. 62, for $\varphi$ smooth on all of $\mathbb R^2$ and also assumed
$2\pi$-periodic in angle; that exercise is a special case. The complex plane denotes the real
Cartesian plane. The single statement also allowing infinite and analytic orders of smoothness,
with smoothness required only where $r>0$, is derived here. -/
theorem exists_smooth_cartesian {k : ℕ∞ω} {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ k φ {p | 0 < p.1})
    (hz : ∀ θ, φ (0, θ) = φ (0, 0)) (hf : ∀ r θ, φ (-r, θ + π) = φ (r, θ)) :
    ∃ g : ℂ → ℝ, (∀ r θ : ℝ, g (r * Complex.exp (θ * I)) = φ (r, θ)) ∧
      ContDiffOn ℝ k g ({0}ᶜ : Set ℂ) := by
  refine ⟨cartesian φ, cartesian_point hz hf, fun z hzne => ?_⟩
  have hne : z ≠ 0 := hzne
  let angle (w : ℂ) := z.arg + (w / z).arg
  have ident (w : ℂ) : point ‖w‖ (angle w) = w := by
    have hn : ‖w‖ = ‖z‖ * ‖w / z‖ := by rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hne]
    calc point ‖w‖ (angle w) = point ‖z‖ z.arg * point ‖w / z‖ (w / z).arg := by
           simp only [point, angle, hn, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
             Complex.exp_add]; ring
         _ = w := by simp only [point, norm_mul_exp_arg_mul_I]; field_simp
  have hc (w : ℂ) : φ (‖w‖, angle w) = cartesian φ w := by
    simpa only [ident] using (cartesian_point hz hf ‖w‖ (angle w)).symm
  have hlog : ContDiffAt ℝ k Complex.log (z / z) := by
    rw [div_self hne]; exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have ha : ContDiffAt ℝ k angle z := by
    have H := Complex.imCLM.contDiff.contDiffAt.comp z (hlog.comp (f := fun w : ℂ => w / z) z
      (show ContDiffAt ℝ k (fun w : ℂ => w / z) z by fun_prop))
    exact contDiffAt_const.add (by simpa only [Function.comp_def, imCLM_apply, log_im] using H)
  have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (‖z‖, angle z) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (show 0 < ‖z‖ from norm_pos_iff.mpr hne)
  have H := (hφ.contDiffAt hmem).comp z ((contDiffAt_norm ℝ hne).prodMk ha)
  exact (H.congr_of_eventuallyEq (.of_forall fun w => (hc w).symm)).contDiffWithinAt

end SignedPolarDescent
