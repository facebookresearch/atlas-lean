/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Orientation of a loop followed by a tail

Reversing just the loop preserves the trace and both endpoints, but it need not preserve a
one-form integral even up to sign. Both parametrizations are injective after deleting one
parameter value. The result concerns a self-intersecting trace, not a simple closed curve.
-/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace LoopTailOrientation

private abbrev X (t : ℝ) := t * (1 - t)
private abbrev arc (rev : Bool) (t : ℝ) : ℝ × ℝ :=
  (X t, (if rev then 1 - t else t) * X t)
private abbrev tail (t : ℝ) : ℝ × ℝ := (1 - t, 0)

/-- **Two traversals of a loop followed by the same tail.**
On $[0,1]$, put $X(t)=t(1-t)$ and follow $(X(t),tX(t))$ forward when the flag is false or
backward when it is true. On $[1,2]$, both paths follow $(1-t,0)$. The same piecewise
polynomials extend these functions to all real parameters, switching at $1$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.14, p. 82, poses a claim about orientations of paths injective off finite sets. These
particular parametrizations are constructed here. -/
@[expose]
noncomputable def walk (rev : Bool) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (t * (1 - t), (if rev then 1 - t else t) * (t * (1 - t))) else (1 - t, 0)

private theorem arc_one (r : Bool) : arc r 1 = tail 1 := by cases r <;> norm_num [arc, tail, X]

private theorem on_left (r : Bool) {t : ℝ} (ht : t ≤ 1) : walk r t = arc r t := ite_eq_left ht

private theorem on_right (r : Bool) {t : ℝ} (ht : 1 ≤ t) : walk r t = tail t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact (on_left r le_rfl).trans (arc_one r)
  · exact ite_eq_right ht.not_ge

private abbrev velocity (r : Bool) (t : ℝ) : ℝ × ℝ :=
  (1 - 2*t, (if r then -1 else 1) * X t + (if r then 1-t else t) * (1 - 2*t))

private theorem arc_deriv (r : Bool) (t : ℝ) : HasDerivAt (arc r) (velocity r t) t := by
  have hX : HasDerivAt X (1 - 2*t) t := by
    apply ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv; dsimp; ring
  cases r
  · exact hX.prodMk ((hasDerivAt_id t).mul hX)
  · exact hX.prodMk (((hasDerivAt_id t).const_sub 1).mul hX)

private theorem tail_deriv (t : ℝ) : HasDerivAt tail (-1, 0) t :=
  ((hasDerivAt_id t).const_sub 1).prodMk (hasDerivAt_const t 0)

private theorem arc_inj (r : Bool) : InjOn (arc r) (Ioc 0 1) := by
  intro s hs t ht h
  have hx : X s = X t := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (if r then 1-s else s) * X s = (if r then 1-t else t) * X t at hy
  rw [hx] at hy
  by_cases hzero : X t = 0
  · have H (u : ℝ) (hu : 0 < u) (hz : X u = 0) : u = 1 := by
      have := (mul_eq_zero.mp hz).resolve_left hu.ne'; linarith
    exact (H _ hs.1 (hx.trans hzero)).trans (H _ ht.1 hzero).symm
  · have h := mul_right_cancel₀ hzero hy
    cases r <;> simp_all

/-- **The traversals have the same trace and are regular on two pieces.**
The paths with loop $t\mapsto(X,tX)$, $X=t(1-t)$, traversed in opposite directions on
$[0,1]$ and followed by the segment $t\mapsto(1-t,0)$ on $[1,2]$, have the same image.
Both go from $(0,0)$ to $(-1,0)$, are continuous, and are injective on $(0,2]$. On each
closed piece they agree with a smooth map whose derivative is nowhere zero there.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.14, p. 82, assumes the same image and injectivity after finitely many parameters are
removed. Verification of these hypotheses for this example is derived here. -/
theorem trace_and_regularity : walk false '' Icc 0 2 = walk true '' Icc 0 2 ∧
    ∀ r, Continuous (walk r) ∧ walk r 0 = 0 ∧ walk r 2 = (-1, 0) ∧ InjOn (walk r) (Ioc 0 2) ∧
      ∀ S ∈ ({Icc (0 : ℝ) 1, Icc 1 2} : Set (Set ℝ)), ∃ f : ℝ → ℝ × ℝ,
        ContDiff ℝ ∞ f ∧ EqOn (walk r) f S ∧ ∀ t ∈ S, deriv f t ≠ 0 := by
  have sub (r : Bool) : walk r '' Icc 0 2 ⊆ walk (!r) '' Icc 0 2 := by
    rintro _ ⟨t, ht, rfl⟩; by_cases h : t ≤ 1
    · refine ⟨1-t, ⟨by linarith, by linarith [ht.1]⟩, ?_⟩
      rw [on_left _ (by linarith [ht.1]), on_left _ h]
      cases r <;> apply Prod.ext <;> dsimp [arc, X] <;> ring
    · exact ⟨t, ht, (on_right _ (le_of_not_ge h)).trans (on_right _ (le_of_not_ge h)).symm⟩
  refine ⟨Subset.antisymm (sub false) (sub true), fun r => ?_⟩
  have ha : ContDiff ℝ ∞ (arc r) := by
    cases r
    · change ContDiff ℝ ∞ (fun t : ℝ => (t * (1-t), t * (t * (1-t))))
      fun_prop
    · change ContDiff ℝ ∞ (fun t : ℝ => (t * (1-t), (1-t) * (t * (1-t))))
      fun_prop
  have ht : ContDiff ℝ ∞ tail := by unfold tail; fun_prop
  have hc : Continuous (walk r) := ha.continuous.if_le ht.continuous continuous_id
    (continuous_const (y := (1 : ℝ))) (fun t (h : t = 1) => by subst t; exact arc_one r)
  refine ⟨hc,
    by cases r <;> norm_num [walk, Prod.zero_eq_mk], by norm_num [walk], ?_, ?_⟩
  · intro s hs t ht' h; by_cases hs' : s ≤ 1 <;> by_cases ht'' : t ≤ 1
    · rw [on_left _ hs', on_left _ ht''] at h; exact arc_inj r ⟨hs.1, hs'⟩ ⟨ht'.1, ht''⟩ h
    · rw [on_left _ hs', on_right _ (le_of_not_ge ht'')] at h
      have e := congrArg Prod.fst h
      change s * (1-s) = 1-t at e; linarith [mul_nonneg hs.1.le (sub_nonneg.mpr hs')]
    · rw [on_left _ ht'', on_right _ (le_of_not_ge hs')] at h
      have e := congrArg Prod.fst h.symm
      change t * (1-t) = 1-s at e; linarith [mul_nonneg ht'.1.le (sub_nonneg.mpr ht'')]
    · rw [on_right _ (le_of_not_ge hs'), on_right _ (le_of_not_ge ht'')] at h
      have e := congrArg Prod.fst h; change 1-s = 1-t at e; linarith
  · rintro S (rfl | h)
    · refine ⟨arc r, ha, fun t ht' => on_left _ ht'.2, fun t _ hn => ?_⟩
      rw [(arc_deriv r t).deriv] at hn
      have e := congrArg Prod.fst hn; change 1 - 2*t = 0 at e
      have hh : t = 1/2 := by linarith
      subst t; cases r <;> norm_num [velocity, X, Prod.zero_eq_mk] at hn
    · obtain rfl : S = Icc 1 2 := h
      exact ⟨tail, ht, fun t ht' => on_right _ ht'.1, fun t _ => by
        rw [(tail_deriv t).deriv]; norm_num [Prod.zero_eq_mk]⟩

private abbrev form (a b : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + (60*b*p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem form_apply (a b : ℝ) (p v : ℝ × ℝ) :
    form a b p v = a * v.1 + 60*b*p.1 * v.2 := rfl

private abbrev area (t : ℝ) := 40*t^3 - 75*t^4 + 36*t^5

private theorem loop_value (r : Bool) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, form a b (arc r t) (velocity r t)) = if r then -b else b := by
  let G (t : ℝ) := a * X t + b * (if r then 30 * X t ^ 2 - area t else area t)
  have hg (t : ℝ) : HasDerivAt G (form a b (arc r t) (velocity r t)) t := by
    have hx : HasDerivAt X (1-2*t) t := by
      apply ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv; dsimp; ring
    have h := hasDerivAt_id t
    have hA := (((h.fun_pow 3).const_mul 40).sub ((h.fun_pow 4).const_mul 75)).add
      ((h.fun_pow 5).const_mul 36)
    cases r
    · apply ((hx.const_mul a).add (hA.const_mul b)).congr_deriv
      rw [form_apply]; dsimp [velocity, arc, X]; ring
    · apply ((hx.const_mul a).add ((((hx.fun_pow 2).const_mul 30).sub hA).const_mul b)).congr_deriv
      rw [form_apply]; dsimp [velocity, arc, X]; ring
  have hc : Continuous (fun t => form a b (arc r t) (velocity r t)) := by
    simp only [form_apply]; cases r <;> dsimp [arc, velocity, X] <;> fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hc.intervalIntegrable ..)]
  cases r <;> norm_num [G, X, area]

/-- **Reversing just the loop changes one contribution but not the other.**
Let $X(t)=t(1-t)$. Follow $(X(t),tX(t))$ on $[0,1]$ forward or backward, then follow
$(1-t,0)$ on $[1,2]$. For the one-form $a\,dx+60bx\,dy$, the forward traversal has integral
$-a+b$ and the reversed-loop traversal has integral $-a-b$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.14, p. 82, asks for equality up to a single sign for paths injective off finite sets.
The two computed integrals, which need not agree up to sign, are derived here. -/
theorem integral_walk (r : Bool) (a b : ℝ) :
    (∫ t in (0 : ℝ)..2, (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (60*b*(walk r t).1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv (walk r) t)) =
      -a + (if r then -b else b) := by
  let F (t : ℝ) := form a b (walk r t) (deriv (walk r) t)
  let L (t : ℝ) := form a b (arc r t) (velocity r t)
  have hl : F =ᵐ[volume.restrict (uIoc 0 1)] L := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht
    have hd := (arc_deriv r t).congr_of_eventuallyEq (f₁ := walk r)
      ((gt_mem_nhds ht.2).mono fun _ hs => on_left r hs.le)
    change form a b _ _ = _; rw [hd.deriv, on_left _ ht.2.le]
  have hr : F =ᵐ[volume.restrict (uIoc 1 2)] (fun _ => -a) := by
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))] with t ht
    have hd := (tail_deriv t).congr_of_eventuallyEq (f₁ := walk r)
      ((lt_mem_nhds ht.1).mono fun _ hs => on_right r hs.le)
    change form a b _ _ = _; rw [hd.deriv, form_apply]; simp
  have hc : Continuous L := by
    simp only [L, form_apply]; cases r <;> dsimp [arc, velocity, X] <;> fun_prop
  change (∫ t in (0 : ℝ)..2, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hc.intervalIntegrable ..).congr_ae hl.symm) (intervalIntegrable_const.congr_ae hr.symm),
    intervalIntegral.integral_congr_ae_restrict hl, intervalIntegral.integral_congr_ae_restrict hr,
    loop_value, intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

private noncomputable def unitWalk (r : Bool) : Path (0 : ℝ × ℝ) (-1, 0) where
  toFun s := walk r (2 * (s : ℝ))
  continuous_toFun := (trace_and_regularity.2 r).1.comp (by fun_prop)
  source' := by simpa using (trace_and_regularity.2 r).2.1
  target' := by simpa using (trace_and_regularity.2 r).2.2.1

private theorem unit_value (r : Bool) (a b : ℝ) :
    curveIntegral (form a b) (unitWalk r) = -a + (if r then -b else b) := by
  let f (t : ℝ) := form a b (walk r t) (deriv (walk r) t)
  rw [curveIntegral_eq_intervalIntegral_deriv]
  calc
    _ = ∫ t in (0 : ℝ)..1, 2 * f (2*t) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht
      have he : (unitWalk r).extend =ᶠ[𝓝 t] fun s => walk r (2*s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (unitWalk r).extend_apply ⟨hs.1.le, hs.2.le⟩
      rw [he.eq_of_nhds, he.deriv_eq, deriv_comp_mul_left, map_smul]; rfl
    _ = ∫ t in (0 : ℝ)..2, f t := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f 2
    _ = _ := integral_walk r a b

/-- **Arbitrary pairs of one-form integrals on a single trace.**
There are two paths from $(0,0)$ to $(-1,0)$ with the same image, each injective after deleting
parameter $0$. They follow the polynomial loop $(t(1-t),t^2(1-t))$ in opposite directions
and the same straight tail. For any prescribed real pair $(u,v)$, one smooth real one-form on
the plane has integrals $u$ and $v$ along these two paths, respectively.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.14, p. 82, proposes equality up to sign under finite-exception injectivity. The two paths
and the realization of every pair of integral values are derived here. -/
theorem arbitrary_curve_integrals : ∃ γ : Bool → Path (0 : ℝ × ℝ) (-1, 0),
    (∀ r t, γ r t = walk r (2 * (t : ℝ))) ∧ range (γ false) = range (γ true) ∧
    (∀ r, InjOn (γ r) (Ioi 0)) ∧ ∀ u v : ℝ, ∃ η : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ,
      ContDiff ℝ ∞ η ∧ curveIntegral η (γ false) = u ∧ curveIntegral η (γ true) = v := by
  have hr (r : Bool) : range (unitWalk r) = walk r '' Icc 0 2 := by
    ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨2*t, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; refine ⟨⟨t/2, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
      change walk r (2*(t/2)) = walk r t; congr 1; ring
  refine ⟨unitWalk, fun _ _ => rfl, by rw [hr, hr, trace_and_regularity.1], ?_, ?_⟩
  · intro r s hs t ht h
    have e := (trace_and_regularity.2 r).2.2.2.1 (x₁ := 2 * (s : ℝ)) (x₂ := 2 * (t : ℝ))
      ⟨by linarith [show 0 < (s : ℝ) from hs], by linarith [s.2.2]⟩
      ⟨by linarith [show 0 < (t : ℝ) from ht], by linarith [t.2.2]⟩ h
    exact Subtype.ext (by linarith)
  · intro u v; refine ⟨form (-(u+v)/2) ((u-v)/2), ?_, ?_, ?_⟩
    · unfold form; fun_prop
    · rw [unit_value]; dsimp; ring
    · rw [unit_value]; dsimp; ring

end LoopTailOrientation
