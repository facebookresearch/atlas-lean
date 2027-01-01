/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SubgradientRecovery
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Continuous

open Set Filter Metric MetaMathlibExt MathlibExt.SubgradientRecovery
open scoped Topology InnerProductSpace

namespace SubgradientRecoveryTest

private abbrev Contact (f : ℝ → ℝ) (x p : ℝ) := innerSL ℝ p ∈
  convexSubdifferential (fun z ↦ (f z : EReal)) x

private lemma real_contact {f : ℝ → ℝ} {x p : ℝ} : Contact f x p ↔
    ∀ z, f x + p * (z - x) ≤ f z := by
  simp only [Contact, mem_convexSubdifferential_iff, innerSL_apply_apply, Real.inner_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, h⟩⟩

private lemma modulus_support {p : ℝ} (hp : |p| ≤ 1) : Contact abs 0 p := by
  apply real_contact.mpr; intro z; simp only [abs_zero, zero_add, sub_zero]
  calc p * z ≤ |p*z| := le_abs_self _
       _ = |p| * |z| := abs_mul ..
       _ ≤ |z| := mul_le_of_le_one_left (abs_nonneg _) hp

-- A constant vertical shift, however large it is, has zero transfer cost. The recovered
-- point for any supporting slope of the modulus at zero must still be zero.
example (c p : ℝ) (hp : |p| ≤ 1) : Contact (fun z ↦ |z|+c) 0 p ∧
    ∀ w, Contact (fun z ↦ |z|+c) w (p-w) → w = 0 := by
  have cv : ConvexOn ℝ univ (fun z : ℝ ↦ |z|+c) := (convexOn_norm convex_univ).add_const c
  obtain ⟨w, hw, bd, uq⟩ := pinned_transfer abs _ cv 0 p (modulus_support hp) (R := 1)
    (e := 0) zero_lt_one (by norm_num) (fun z _ ↦ by simp)
  have wz : w = 0 := by simp [Real.norm_eq_abs] at bd; simpa using bd
  subst w; exact ⟨by simpa only [Contact, zero_add, sub_zero] using hw,
    fun z hz ↦ uq z (by simpa only [Contact, zero_add] using hz)⟩

private def hinge (z : ℝ) := max (-z) (-1)
private lemma hinge_convex : ConvexOn ℝ univ hinge :=
  ((LinearMap.id (R := ℝ) (M := ℝ)).concaveOn convex_univ).neg.sup (convexOn_const (-1) convex_univ)

-- The coefficient one in the squared displacement estimate is attained. Against the zero
-- function, this hinge has anchored oscillation one and its only pinned contact is at one.
example : (∃! w : ℝ, Contact hinge w (-w)) ∧ Contact hinge 1 (-1) ∧ ‖(1:ℝ)-0‖^2 = 1 := by
  have old : Contact (fun _ ↦ 0) 0 0 := real_contact.mpr (by simp)
  obtain ⟨w, hw, _, uq⟩ := pinned_transfer _ _ hinge_convex 0 0 old (R := 2) (e := 1)
    (by norm_num) (by norm_num) (fun z _ ↦ by simp [hinge]; grind)
  have one : Contact hinge 1 (-1) := real_contact.mpr fun z ↦ by
    change max (-(1:ℝ)) (-1) + -1 * (z-1) ≤ max (-z) (-1)
    rw [max_self]; linarith [le_max_left (-z) (-1)]
  simp only [zero_add, zero_sub] at hw uq
  exact ⟨⟨w, hw, fun z hz ↦ uq z hz⟩, one, by norm_num⟩

-- On a radius-one ball the relative error of the affine tilt -2z is at most two, but its
-- pinned contact is at two, with squared displacement four. The radius condition matters.
example : (∀ z ∈ closedBall (0:ℝ) 1, (0:ℝ)-(-2*z) ≤ 2) ∧
    ¬ ∃ w : ℝ, Contact (fun z ↦ -2*z) w (-w) ∧ ‖w‖^2 ≤ 2 := by
  constructor
  · intro z hz; have h := mem_closedBall_zero_iff.mp hz; rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).2]
  · rintro ⟨w, hw, bd⟩; rw [real_contact] at hw
    have lo := hw (w+1); have hi := hw (w-1)
    have eq : w = 2 := by nlinarith
    subst w; norm_num at bd

-- The outer limit allows points and slopes to move independently, not just on a pinned
-- diagonal. For any locally uniform approximation of the modulus their limiting slope at
-- zero must be in [-1,1], even if the approximating functions are not convex.
example (g : ℕ → ℝ → ℝ) (lim : TendstoLocallyUniformly g abs atTop) {y q : ℕ → ℝ} {p : ℝ}
    (hy : Tendsto y atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 p))
    (hs : ∀ᶠ n in atTop, Contact (g n) (y n) (q n)) : |p| ≤ 1 := by
  have h := real_contact.mp
    (limit_support g abs lim continuous_abs.continuousAt.lowerSemicontinuousAt hy hq hs)
  have a := h 1; have b := h (-1); norm_num at a b; exact abs_le.mpr ⟨by linarith, a⟩

private noncomputable def rounded (c x : ℝ) := Real.sqrt (x^2+c^2)
private lemma cv_rounded c : ConvexOn ℝ univ (rounded c) := by
  let A : ℝ →ᵃ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.toAffineMap +
    AffineMap.const ℝ ℝ ((c:ℂ)*Complex.I)
  have h := (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℂ))).comp_affineMap A
  unfold rounded; simpa [A, Function.comp_def, Complex.norm_add_mul_I] using h

-- Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.1, p. 243. Smooth roundings converge
-- uniformly to the nondifferentiable modulus. Every supporting slope at the corner,
-- including either endpoint, is recovered by moving the contact point on its own diagonal.
example : ∃ g : ℕ → ℝ → ℝ, (∀ n, Differentiable ℝ (g n)) ∧ TendstoUniformly g abs atTop ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ ∀ p : ℝ, |p| ≤ 1 → ∃ y : ℕ → ℝ,
      Tendsto y atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Contact (g n) (y n) (p - y n) := by
  let c (n : ℕ) : ℝ := 1/(n+1)
  have pos n : 0 < c n := by dsimp [c]; positivity
  have uni : TendstoUniformly (fun n ↦ rounded (c n)) abs atTop := by
    apply Metric.tendstoUniformly_iff.mpr; intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he]
      with n hn; intro z
    have lo : |z| ≤ rounded (c n) z := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c n)])
    have hi : rounded (c n) z ≤ |z| + c n := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [sq_abs z, mul_nonneg (abs_nonneg z) (pos n).le]⟩
    change c n < ε at hn; rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr lo)]; linarith
  refine ⟨fun n ↦ rounded (c n), fun n z ↦ ?_, uni, not_differentiableAt_abs_zero, fun p hp ↦ ?_⟩
  · exact (by fun_prop : DifferentiableAt ℝ (fun z : ℝ ↦ z^2 + (c n)^2) z).sqrt (by positivity)
  · simpa only [Contact, zero_add] using
      (diagonal_limit_iff _ abs (Eventually.of_forall fun n ↦ cv_rounded (c n))
        uni.tendstoLocallyUniformly 0 p).mp
        (modulus_support hp)

end SubgradientRecoveryTest
