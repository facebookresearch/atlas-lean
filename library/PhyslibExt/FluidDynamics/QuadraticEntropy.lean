/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.ScalarShockPorts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quadratic entropy across a scalar shock

## i. Overview

We use the time-first coordinates and right-minus-left jumps of `ScalarShock`.
The density `burgersEntropy v = v² / 2` works for a general flux `F` when the paired
flux has derivative `v * F' v`. Tests stay away from time zero, so no initial trace enters.

## ii. Key results

* `quadraticEntropy_classical` gives the second conservation law at a regular point.
* `quadraticEntropyDefect_movingStep` computes the distribution for a straight jump and
  characterises the jumps satisfying the entropy inequality when `F'' > 0`.
-/

@[expose] public section

namespace ScalarShock

open MeasureTheory Set
open scoped ContDiff

/-- At a point with both partials, if `u_t + F(u)_x = 0`, the same identity holds for
`u² / 2` and `q(u)`, provided `F` is differentiable there at the state and `q' = v F'`.
The two derivatives are taken in time and space respectively. -/
lemma quadraticEntropy_classical {F q : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (u t x)) (hq : ∀ v, HasDerivAt q (v * deriv F v) v)
    (ht : DifferentiableAt ℝ (fun τ => u τ x) t) (hx : DifferentiableAt ℝ (u t) x)
    (hpde : deriv (fun τ => u τ x) t + deriv (F ∘ u t) x = 0) :
    deriv (fun τ => burgersEntropy (u τ x)) t + deriv (q ∘ u t) x = 0 := by
  rw [(hF.hasDerivAt.comp x hx.hasDerivAt).deriv] at hpde
  have he := (burgers_entropyPair.2.1 (u t x)).comp t ht.hasDerivAt
  change deriv (burgersEntropy ∘ fun τ => u τ x) t + _ = 0
  rw [he.deriv, ((hq (u t x)).comp x hx.hasDerivAt).deriv]
  linear_combination u t x * hpde

/-- A smooth test with specified time and space partials, supported in a bounded rectangle
strictly inside the positive-time half-plane. -/
def IsPositiveTimeTest (φ φt φx : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) ∧
  (∀ t x, HasDerivAt (fun τ => φ τ x) (φt t x) t) ∧
  (∀ t x, HasDerivAt (φ t) (φx t x) x) ∧
  ∃ T₀ T₁ X₀ X₁ : ℝ, 0 < T₀ ∧
    Function.support (fun p : ℝ × ℝ => φ p.1 p.2) ⊆ Icc T₀ T₁ ×ˢ Icc X₀ X₁

/-- Action of `∂ₜη(u) + ∂ₓq(u)` on a test with partials `φt, φx`: the negative of the
plane integral of `η(u) φt + q(u) φx`, with the Bochner convention of zero if undefined. -/
noncomputable def entropyAction (η q : ℝ → ℝ) (u φt φx : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ p : ℝ × ℝ, η (u p.1 p.2) * φt p.1 p.2 + q (u p.1 p.2) * φx p.1 p.2)

/-- For any density and flux on a moving step, the action on a positive-time test is the
jump in flux minus the speed times the jump in density, times the test integral on the front.
This also covers equal densities on the two sides. -/
lemma entropyAction_movingStep (η q : ℝ → ℝ) (a b s : ℝ) {φ φt φx : ℝ → ℝ → ℝ}
    (h : IsPositiveTimeTest φ φt φx) :
    entropyAction η q (movingStep a b s) φt φx =
      (q b - q a - s * (η b - η a)) * ∫ t in Ioi 0, φ t (s * t) := by
  obtain ⟨hφ, ht, hx, T₀, T₁, X₀, X₁, hT, hs⟩ := h
  have htrace : (∫ t in Ioi 0, φ t (s * t)) = ∫ t, φ t (s * t) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht0
    by_contra hn
    exact ht0 (hT.trans_le (hs (show (t, s * t) ∈ Function.support
      (fun p : ℝ × ℝ => φ p.1 p.2) from hn)).1.1)
  -- Correct just the density of the usual residual, keeping its flux on the original states.
  have hsplit : entropyAction η q (movingStep a b s) φt φx =
      -(weakResidual q (movingStep a b s) φt φx +
        weakResidual (fun _ => 0) (movingStep (η a - a) (η b - b) s) φt φx) := by
    unfold entropyAction weakResidual
    rw [← integral_add
      (integrable_weakResidual_movingStep (f := q) (uL := a) (uR := b) (c := s) hφ ht hx hs).1
      (integrable_weakResidual_movingStep (f := fun _ => 0) (uL := η a - a) (uR := η b - b)
        (c := s) hφ ht hx hs).1]
    congr 2
    funext p
    unfold movingStep
    split_ifs <;> ring
  rw [hsplit, weakResidual_movingStep hφ ht hx hs, weakResidual_movingStep hφ ht hx hs, htrace]
  ring

private lemma defect_pos {F q : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hmono : StrictMono (deriv F)) (hq : ∀ v, HasDerivAt q (v * deriv F v) v)
    {a b : ℝ} (hab : a < b) : 0 < q b - q a - (a + b) / 2 * (F b - F a) := by
  let m := (a + b) / 2
  let K := fun h => q (m + h) - q (m - h) - m * (F (m + h) - F (m - h))
  have hd (h : ℝ) : HasDerivAt K (h * (deriv F (m + h) - deriv F (m - h))) h := by
    have hp := (hasDerivAt_id' h).const_add m
    have hm := (hasDerivAt_id' h).const_sub m
    have hq' := ((hq (m + h)).comp h hp).sub ((hq (m - h)).comp h hm)
    have hF' := ((hF (m + h)).hasDerivAt.comp h hp).sub ((hF (m - h)).hasDerivAt.comp h hm)
    exact (hq'.sub (hF'.const_mul m)).congr_deriv (by ring)
  have hinc : StrictMonoOn K (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun h _ => (hd h).continuousAt.continuousWithinAt) (fun h hh => ?_)
    rw [interior_Ici, mem_Ioi] at hh
    rw [(hd h).deriv]
    exact mul_pos hh (sub_pos.mpr (hmono (by linarith)))
  have hh : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have h := hinc (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh.le) hh
  simpa only [K, add_zero, sub_zero, sub_self, mul_zero,
    show m + (b - a) / 2 = b by unfold m; ring,
    show m - (b - a) / 2 = a by unfold m; ring] using h

/-- For a `C²` flux `F` with `F'' > 0` and `q' v = v F' v`, take distinct states `a, b` and
speed `s = (F b - F a) / (b - a)`. The step from `a` to `b` at `x = s t` solves the weak
law for positive times. Its quadratic entropy derivative `∂ₜ(u²/2) + ∂ₓq(u)` acts by
`K = q b - q a - (a + b) / 2 * (F b - F a)` times the integral of the test along the front
with respect to time. The sign of `K` is that of `b - a`. The derivative is not zero as a
distribution and is nonpositive on all nonnegative tests exactly when `b < a`. The sign
and the distributional assertions are derived here.

Source: [V. Ivrii, *Partial Differential Equations* (§12.1, (12.1.4), (12.1.8)–(12.1.13),
Exercise 12.1.1, pp. 350, 352–354) (not read; unverified)][ivrii2021pde]. -/
theorem quadraticEntropyDefect_movingStep {F q : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ v, 0 < deriv (deriv F) v) (hq : ∀ v, HasDerivAt q (v * deriv F v) v)
    {a b : ℝ} (hab : a ≠ b) :
    let s := (F b - F a) / (b - a)
    let u := movingStep a b s
    let K := q b - q a - (a + b) / 2 * (F b - F a)
    (∀ φ φt φx, IsPositiveTimeTest φ φt φx → weakResidual F u φt φx = 0 ∧
      entropyAction burgersEntropy q u φt φx = K * ∫ t in Ioi 0, φ t (s * t)) ∧
    (b < a → K < 0) ∧ (a < b → 0 < K) ∧
    (∃ φ φt φx, IsPositiveTimeTest φ φt φx ∧ entropyAction burgersEntropy q u φt φx ≠ 0) ∧
    ((∀ φ φt φx, IsPositiveTimeTest φ φt φx → (∀ t x, 0 ≤ φ t x) →
      entropyAction burgersEntropy q u φt φx ≤ 0) ↔ b < a) := by
  intro s u K
  have hs : s * (b - a) = F b - F a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  have hK : q b - q a - s * (burgersEntropy b - burgersEntropy a) = K := by
    unfold burgersEntropy K
    linear_combination -(a + b) / 2 * hs
  have he {φ φt φx} (h : IsPositiveTimeTest φ φt φx) :
      entropyAction burgersEntropy q u φt φx = K * ∫ t in Ioi 0, φ t (s * t) := by
    rw [entropyAction_movingStep _ _ a b s h, hK]
  have hp {x y : ℝ} (h : x < y) :=
    defect_pos (hF.differentiable (by norm_num)) (strictMono_of_deriv_pos hpos) hq h
  have hneg (h : b < a) : K < 0 := by
    unfold K
    linarith [hp h]
  have hposK (h : a < b) : 0 < K := hp h
  let β : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let θ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : IsPositiveTimeTest (interfaceTest β θ s) (interfaceTestDt β θ s)
      (interfaceTestDx β θ s) :=
    ⟨contDiff_interfaceTest β θ s, hasDerivAt_interfaceTest_time β θ s,
      hasDerivAt_interfaceTest_space β θ s, _, _, _, _, by norm_num [β],
      support_interfaceTest_subset β θ s⟩
  have htr : 0 < ∫ t in Ioi 0, interfaceTest β θ s t (s * t) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_interfaceTest_trace_pos β θ s
    intro t ht
    rw [(interfaceTest_trace β θ s).1]
    apply β.zero_of_le_dist
    rw [Real.dist_eq]
    change (1 : ℝ) ≤ |t - 2|
    exact le_trans (by linarith [not_lt.mp (show ¬0 < t from ht)]) (neg_le_abs _)
  refine ⟨?_, hneg, hposK, ⟨_, _, _, hb, ?_⟩, ?_⟩
  · intro φ φt φx h
    refine ⟨?_, he h⟩
    obtain ⟨hφ, ht, hx, _, _, _, _, _, hsup⟩ := h
    exact weakResidual_movingStep_eq_zero_iff.mpr hs _ _ _ _ _ _ _ hφ ht hx hsup
  · rw [he hb]
    exact mul_ne_zero (hab.lt_or_gt.elim (fun h => (hposK h).ne') (fun h => (hneg h).ne)) htr.ne'
  · constructor
    · intro hall
      have hle := hall _ _ _ hb (fun _ _ => mul_nonneg β.nonneg θ.nonneg)
      rw [he hb] at hle
      exact hab.lt_or_gt.resolve_left (fun h => (mul_pos (hposK h) htr).not_ge hle)
    · intro h φ φt φx hφ hn
      rw [he hφ]
      exact mul_nonpos_of_nonpos_of_nonneg (hneg h).le (integral_nonneg fun t => hn t _)

end ScalarShock
