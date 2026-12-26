/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-!
# Exact multiplicity and stability for the periodically forced cubic Duffing equation

The equation is `x'' + c x' + a x - x³ = h(t)`, with positive, continuous, periodic forcing.
Under the coefficient and period hypotheses of `duffing_exact_multiplicity`, there is a unique
periodic solution when the forcing stays strictly above the critical value. When the forcing stays
strictly below that value, there are three periodic solutions and the middle one is
asymptotically stable.

The proof is copied from a prior formalization of Chen and Li's paper,
`FormalizedPapers/Dynamics/ChenLi2007/DuffingExactMultiplicity/Main.lean`.
The legacy Lean producer is unknown.

## Reference

* Hongbin Chen and Yi Li, *Stability and exact multiplicity of periodic solutions of Duffing
  equations with cubic nonlinearities*, Theorem 1.1, arXiv:math/0703818.
-/

@[expose] public section

open Set Filter
open scoped Topology BoundedContinuousFunction NNReal Matrix.Norms.Operator Matrix ENNReal

namespace ODE

/-- The phase-space vector field of `x'' + c x' + a x - x³ = h(t)`, in position–velocity
coordinates. -/
def duffingField (a c : ℝ) (h : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, h t - c * z.2 - a * z.1 + z.1 ^ 3)

/-- A `T`-periodic `C²` solution of the Duffing equation `x'' + c x' + a x - x³ = h(t)`. -/
def DuffingPeriodicSolution (a c T : ℝ) (h x : ℝ → ℝ) : Prop :=
  Function.Periodic x T ∧ ContDiff ℝ 2 x ∧
    ∀ t : ℝ, deriv (deriv x) t + c * deriv x t + a * x t - (x t) ^ 3 = h t

/-- Lyapunov stability of `x` at initial time `0`. For each positive `ε`, one positive radius `δ`
works for every interval `[0, b]` with `b > 0`. Every trajectory on that interval starting within
`δ` of `(x 0, x' 0)` stays within `ε` of `(x t, x' t)` throughout the interval. -/
def DuffingLyapunovStable (a c : ℝ) (h x : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b : ℝ, 0 < b → ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (duffingField a c h) (Icc 0 b) →
      dist (y 0) (x 0, deriv x 0) < δ →
      ∀ t ∈ Icc 0 b, dist (y t) (x t, deriv x t) < ε

/-- Asymptotic stability at initial time `0`. The solution is Lyapunov stable and each
sufficiently close initial state admits a trajectory on `[0, ∞)`. Every trajectory on that
half-line from such an initial state converges in phase-space distance to `(x t, x' t)`. -/
def DuffingAsymptoticallyStable (a c : ℝ) (h x : ℝ → ℝ) : Prop :=
  DuffingLyapunovStable a c h x ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ × ℝ,
      dist z (x 0, deriv x 0) < δ →
      (∃ y : ℝ → ℝ × ℝ,
        y 0 = z ∧ IsIntegralCurveOn y (duffingField a c h) (Ici 0)) ∧
      ∀ y : ℝ → ℝ × ℝ, y 0 = z →
        IsIntegralCurveOn y (duffingField a c h) (Ici 0) →
        Tendsto (fun t : ℝ => y t - (x t, deriv x t)) atTop (𝓝 0)

/-- A periodic Duffing solution has the specified period. -/
theorem DuffingPeriodicSolution.periodic {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) : Function.Periodic x T := hx.1

/-- A periodic Duffing solution is twice continuously differentiable. -/
theorem DuffingPeriodicSolution.contDiff {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) : ContDiff ℝ 2 x := hx.2.1

/-- A periodic Duffing solution satisfies the scalar forced equation at every time. -/
theorem DuffingPeriodicSolution.eq_forcing {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) (t : ℝ) :
    deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h t := hx.2.2 t

/-- For each positive tolerance, Lyapunov stability supplies a single initial radius that
controls all trajectories over every positive finite time horizon. -/
theorem DuffingLyapunovStable.exists_forall_dist_lt {a c : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingLyapunovStable a c h x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ b > (0 : ℝ), ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (duffingField a c h) (Icc 0 b) →
      dist (y 0) (x 0, deriv x 0) < δ →
      ∀ t ∈ Icc 0 b, dist (y t) (x t, deriv x t) < ε := hx ε hε

/-- Asymptotic stability implies Lyapunov stability. -/
theorem DuffingAsymptoticallyStable.lyapunovStable {a c : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingAsymptoticallyStable a c h x) : DuffingLyapunovStable a c h x := hx.1

/-- Near an asymptotically stable solution, each initial state admits a forward integral curve
and every such curve converges in phase-space distance to the solution. -/
theorem DuffingAsymptoticallyStable.exists_forall_tendsto {a c : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingAsymptoticallyStable a c h x) :
    ∃ δ > (0 : ℝ), ∀ z : ℝ × ℝ, dist z (x 0, deriv x 0) < δ →
      (∃ y : ℝ → ℝ × ℝ, y 0 = z ∧ IsIntegralCurveOn y (duffingField a c h) (Ici 0)) ∧
      ∀ y : ℝ → ℝ × ℝ, y 0 = z → IsIntegralCurveOn y (duffingField a c h) (Ici 0) →
        Tendsto (fun t ↦ y t - (x t, deriv x t)) atTop (𝓝 0) := hx.2

private lemma local_max_second_nonpos {f : ℝ → ℝ} {s : ℝ}
    (hm : IsLocalMax f s) (hf : ContinuousAt f s) :
    deriv (deriv f) s ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv f) s := lt_of_not_ge hn
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 s] fun _ => f s := by
    filter_upwards [hm, hl] with t ht ht'
    exact le_antisymm ht ht'
  have hd := he.deriv.deriv_eq
  have hz : deriv (deriv f) s = 0 := by simpa using hd
  exact (ne_of_gt hp) hz

private lemma periodic_extrema {f : ℝ → ℝ} {T : ℝ}
    (hp : Function.Periodic f T) (hT : T ≠ 0) (hf : Continuous f) :
    (∃ s : ℝ, ∀ t : ℝ, f t ≤ f s) ∧ (∃ s : ℝ, ∀ t : ℝ, f s ≤ f t) := by
  have hc := hp.compact_of_continuous hT hf
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hc.exists_isGreatest (range_nonempty f)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hc.exists_isLeast (range_nonempty f)
  exact ⟨⟨s, fun t => hs (mem_range_self t)⟩,
    ⟨r, fun t => hr (mem_range_self t)⟩⟩

private lemma positive_arch_impossible {l r c : ℝ} {q x v : ℝ → ℝ}
    (hlr : l < r)
    (hx : ContDiff ℝ 2 x) (hv : ContDiff ℝ 2 v)
    (hvpos : ∀ t ∈ Icc l r, 0 < v t)
    (hvneg : ∀ t ∈ Ioo l r,
      deriv (deriv v) t + c * deriv v t + q t * v t < 0)
    (hxode : ∀ t ∈ Ioo l r,
      0 ≤ deriv (deriv x) t + c * deriv x t + q t * x t)
    (hxl : x l ≤ 0) (hxr : x r ≤ 0) :
    ∀ t ∈ Icc l r, x t ≤ 0 := by
  let f : ℝ → ℝ := fun t => x t / v t
  have hf : ContinuousOn f (Icc l r) :=
    hx.continuous.continuousOn.div hv.continuous.continuousOn
      (fun t ht => (hvpos t ht).ne')
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le) hf
  intro t ht
  by_contra hxt
  have hxt : 0 < x t := lt_of_not_ge hxt
  have hft : 0 < f t := div_pos hxt (hvpos t ht)
  have hfs : 0 < f s := lt_of_lt_of_le hft (hmax ht)
  have hsne₁ : s ≠ l := by
    intro h
    subst s
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hxl (hvpos l ⟨le_rfl, hlr.le⟩).le)) hfs
  have hsne₂ : s ≠ r := by
    intro h
    subst s
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hxr (hvpos r ⟨hlr.le, le_rfl⟩).le)) hfs
  have hsi : s ∈ Ioo l r := ⟨lt_of_le_of_ne hs.1 hsne₁.symm, lt_of_le_of_ne hs.2 hsne₂⟩
  let w : ℝ → ℝ := fun u => x u - f s * v u
  have hw : ContDiff ℝ 2 w := hx.sub (contDiff_const.mul hv)
  have hws : w s = 0 := by
    dsimp [w, f]
    rw [div_mul_cancel₀ _ (hvpos s hs).ne', sub_self]
  have hwm : IsLocalMax w s := by
    apply IsMaxOn.isLocalMax (s := Icc l r) _ (Icc_mem_nhds hsi.1 hsi.2)
    intro u hu
    rw [hws]
    exact sub_nonpos.mpr ((div_le_iff₀ (hvpos u hu)).mp (hmax hu))
  have hxd : Differentiable ℝ x := hx.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hwd : deriv w = fun u => deriv x u - f s * deriv v u := by
    funext u
    exact ((hxd u).hasDerivAt.sub ((hvd u).hasDerivAt.const_mul (f s))).deriv
  have hxdd : Differentiable ℝ (deriv x) := hx.differentiable_deriv_two
  have hvdd : Differentiable ℝ (deriv v) := hv.differentiable_deriv_two
  have hwdd : deriv (deriv w) s = deriv (deriv x) s - f s * deriv (deriv v) s := by
    rw [hwd]
    exact ((hxdd s).hasDerivAt.sub ((hvdd s).hasDerivAt.const_mul (f s))).deriv
  have hw1 : deriv x s - f s * deriv v s = 0 := by
    simpa only [hwd] using hwm.deriv_eq_zero
  have hw2 : deriv (deriv x) s - f s * deriv (deriv v) s ≤ 0 := by
    rw [← hwdd]
    exact local_max_second_nonpos hwm hw.continuous.continuousAt
  have hw0 : x s = f s * v s := sub_eq_zero.mp hws
  have hvn := mul_neg_of_pos_of_neg hfs (hvneg s hsi)
  have hxo := hxode s hsi
  rw [hw0, sub_eq_zero.mp hw1] at hxo
  nlinarith only [hxo, hvn, hw2]

private lemma barrier_frequency {a c T : ℝ} (hT : 0 < T)
    (ha : a < (Real.pi / T) ^ 2 + c ^ 2 / 4) :
    ∃ w : ℝ, 0 < w ∧ w * T < Real.pi ∧ a < w ^ 2 + c ^ 2 / 4 := by
  have hp : 0 < Real.pi / T := div_pos Real.pi_pos hT
  have hs : Real.sqrt (max (a - c ^ 2 / 4) 0) < Real.pi / T := by
    apply (Real.sqrt_lt (le_max_right _ _) hp.le).mpr
    apply max_lt
    · linarith
    · exact sq_pos_of_pos hp
  let w := (Real.sqrt (max (a - c ^ 2 / 4) 0) + Real.pi / T) / 2
  have hw : Real.sqrt (max (a - c ^ 2 / 4) 0) < w := by dsimp [w]; linarith
  have hw' : w < Real.pi / T := by dsimp [w]; linarith
  have hw0 : 0 < w := lt_of_le_of_lt (Real.sqrt_nonneg _) hw
  refine ⟨w, hw0, (lt_div_iff₀ hT).mp hw', ?_⟩
  have hs2 := Real.sq_sqrt (le_max_right (a - c ^ 2 / 4) 0)
  have hm := le_max_left (a - c ^ 2 / 4) 0
  nlinarith only [hw, hw0, Real.sqrt_nonneg (max (a - c ^ 2 / 4) 0), hs2, hm]

private lemma short_interval_nonpos {a c T l r : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (ha : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hlr : l < r) (hlen : r - l ≤ T)
    (hq : ∀ t, q t ≤ a) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t ∈ Ioo l r, 0 ≤ deriv (deriv x) t + c * deriv x t + q t * x t)
    (hl : x l ≤ 0) (hr : x r ≤ 0) : ∀ t ∈ Icc l r, x t ≤ 0 := by
  obtain ⟨w, hw0, hwT, hwa⟩ := barrier_frequency hT ha
  let d := (l + r) / 2
  let e : ℝ → ℝ := fun t => Real.exp (-c / 2 * (t - d))
  let s : ℝ → ℝ := fun t => Real.sin (w * (t - d))
  let z : ℝ → ℝ := fun t => Real.cos (w * (t - d))
  let v : ℝ → ℝ := fun t => e t * z t
  have ed (t : ℝ) : HasDerivAt e ((-c / 2) * e t) t := by
    convert ((((hasDerivAt_id t).sub_const d).const_mul (-c / 2)).exp) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  have sd (t : ℝ) : HasDerivAt s (w * z t) t := by
    convert ((((hasDerivAt_id t).sub_const d).const_mul w).sin) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  have zd (t : ℝ) : HasDerivAt z (-w * s t) t := by
    convert ((((hasDerivAt_id t).sub_const d).const_mul w).cos) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  have vd : deriv v = fun t => (-c / 2 * e t) * z t + e t * (-w * s t) := by
    funext t
    exact ((ed t).mul (zd t)).deriv
  have vdd (t : ℝ) : deriv (deriv v) t =
      (c ^ 2 / 4 - w ^ 2) * v t + c * w * e t * s t := by
    have H := (((ed t).const_mul (-c / 2)).mul (zd t) |>.add
      ((ed t).mul ((sd t).const_mul (-w)))).deriv
    change deriv (fun u => (-c / 2 * e u) * z u + e u * (-w * s u)) t = _ at H
    rw [vd, H]
    dsimp [v]
    ring
  have vp (t : ℝ) (ht : t ∈ Icc l r) : 0 < v t := by
    have h1 : -(Real.pi / 2) < w * (t - d) := by
      have hm := mul_le_mul_of_nonneg_left hlen hw0.le
      have hm' := mul_le_mul_of_nonneg_left ht.1 hw0.le
      dsimp [d]
      nlinarith only [hm, hm', hwT]
    have h2 : w * (t - d) < Real.pi / 2 := by
      have hm := mul_le_mul_of_nonneg_left hlen hw0.le
      have hm' := mul_le_mul_of_nonneg_left ht.2 hw0.le
      dsimp [d]
      nlinarith only [hm, hm', hwT]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
  apply positive_arch_impossible hlr hx (show ContDiff ℝ 2 v by dsimp [v, e, z]; fun_prop) vp
    (fun t ht => ?_) hode hl hr
  have heq : deriv (deriv v) t + c * deriv v t + q t * v t =
      (q t - c ^ 2 / 4 - w ^ 2) * v t := by
    rw [vdd, vd]
    dsimp [v]
    ring
  rw [heq]
  exact mul_neg_of_neg_of_pos (by linarith [hq t]) (vp t (Ioo_subset_Icc_self ht))

private lemma periodic_nonpos_of_nonpos {a c T : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (ha : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hq : ∀ t, q t ≤ a) (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, 0 ≤ deriv (deriv x) t + c * deriv x t + q t * x t)
    {s : ℝ} (hs : x s ≤ 0) : ∀ t, x t ≤ 0 := by
  have H := short_interval_nonpos hT ha (lt_add_of_pos_right s hT)
    (by linarith : s + T - s ≤ T) hq hx (fun t _ => hode t) hs
    (by simpa only [hp s] using hs)
  intro t
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico hT t s
  rw [he]
  exact H u ⟨hu.1, hu.2.le⟩

private lemma local_min_second_nonneg {f : ℝ → ℝ} {s : ℝ}
    (hm : IsLocalMin f s) (hf : ContinuousAt f s) :
    0 ≤ deriv (deriv f) s := by
  have h := local_max_second_nonpos hm.neg hf.neg
  have he : deriv (fun t => -f t) = fun t => -deriv f t := funext (fun t => deriv.fun_neg)
  rw [he, deriv.fun_neg] at h
  exact neg_nonpos.mp h

private lemma periodic_forced_sign {a c T : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (ha : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hq : ∀ t, q t ≤ a) (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, 0 < deriv (deriv x) t + c * deriv x t + q t * x t) :
    (∀ t, 0 < x t) ∨ (∀ t, x t < 0) := by
  classical
  by_cases hh : ∀ t, 0 < x t
  · exact Or.inl hh
  · push Not at hh
    obtain ⟨s, hs⟩ := hh
    have H := periodic_nonpos_of_nonpos hT ha hq hx hp (fun t => (hode t).le) hs
    right
    intro t
    apply lt_of_le_of_ne (H t)
    intro he
    have hm : IsLocalMax x t := Filter.Eventually.of_forall (fun u => by simpa [he] using H u)
    have h1 := hm.deriv_eq_zero
    have h2 := local_max_second_nonpos hm hx.continuous.continuousAt
    have ht := hode t
    rw [h1, he, mul_zero, mul_zero, add_zero, add_zero] at ht
    exact (not_lt_of_ge h2) ht

private lemma periodic_homogeneous_order {a c T : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (ha : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hq : ∀ t, q t ≤ a) (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, deriv (deriv x) t + c * deriv x t + q t * x t = 0) :
    (∀ t, x t = 0) ∨ (∀ t, 0 < x t) ∨ (∀ t, x t < 0) := by
  classical
  by_cases hz : ∃ s, x s = 0
  · obtain ⟨s, hs⟩ := hz
    left
    have h₁ := periodic_nonpos_of_nonpos hT ha hq hx hp
      (fun t => le_of_eq (hode t).symm) hs.le
    have he : deriv (fun t => -x t) = fun t => -deriv x t := funext (fun t => deriv.fun_neg)
    have h₂ := periodic_nonpos_of_nonpos hT ha hq hx.neg (hp.comp Neg.neg)
      (fun t => by rw [he, deriv.fun_neg]; nlinarith only [hode t])
      (s := s) (by simp [hs])
    intro t
    exact le_antisymm (h₁ t) (neg_nonpos.mp (h₂ t))
  · by_cases hp' : ∀ t, 0 < x t
    · exact Or.inr (Or.inl hp')
    · push Not at hp'
      obtain ⟨s, hs⟩ := hp'
      have h₁ := periodic_nonpos_of_nonpos hT ha hq hx hp
        (fun t => le_of_eq (hode t).symm) hs
      right; right
      intro t
      exact lt_of_le_of_ne (h₁ t) (fun he => hz ⟨t, he⟩)

private lemma periodic_positive_operator {a c T : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T) (ha : 0 < a)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, 0 < deriv (deriv x) t + c * deriv x t + a * x t) :
    ∀ t, 0 < x t := by
  rcases periodic_forced_sign hT hab (q := fun _ => a) (fun _ => le_rfl) hx hp hode with h | h
  · exact h
  · obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).1
    have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
    have h1 := hm.deriv_eq_zero
    have h2 := local_max_second_nonpos hm hx.continuous.continuousAt
    have h3 := mul_neg_of_pos_of_neg ha (h s)
    have h4 := hode s
    rw [h1, mul_zero, add_zero] at h4
    exfalso
    linarith

private lemma periodic_negative_operator {k c T : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T) (hk : k < 0)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, 0 ≤ deriv (deriv x) t + c * deriv x t + k * x t) :
    ∀ t, x t ≤ 0 := by
  obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).1
  have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
  have h1 := hm.deriv_eq_zero
  have h2 := local_max_second_nonpos hm hx.continuous.continuousAt
  have h4 := hode s
  rw [h1, mul_zero, add_zero] at h4
  have hxs : x s ≤ 0 := by
    by_contra h
    have h3 := mul_neg_of_neg_of_pos hk (lt_of_not_ge h)
    linarith
  exact fun t => (hs t).trans hxs

private lemma periodic_positive_homogeneous {a c T : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T) (ha : 0 < a)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, deriv (deriv x) t + c * deriv x t + a * x t = 0) :
    ∀ t, x t = 0 := by
  rcases periodic_homogeneous_order hT hab (q := fun _ => a)
    (fun _ => le_rfl) hx hp hode with h | h | h
  · exact h
  · obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).2
    have hm : IsLocalMin x s := Filter.Eventually.of_forall hs
    have h1 := hm.deriv_eq_zero
    have h2 := local_min_second_nonneg hm hx.continuous.continuousAt
    have h3 := mul_pos ha (h s)
    have h4 := hode s
    rw [h1, mul_zero, add_zero] at h4
    exfalso
    linarith
  · obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).1
    have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
    have h1 := hm.deriv_eq_zero
    have h2 := local_max_second_nonpos hm hx.continuous.continuousAt
    have h3 := mul_neg_of_pos_of_neg ha (h s)
    have h4 := hode s
    rw [h1, mul_zero, add_zero] at h4
    exfalso
    linarith

private lemma periodic_negative_homogeneous {k c T : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T) (hk : k < 0)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, deriv (deriv x) t + c * deriv x t + k * x t = 0) :
    ∀ t, x t = 0 := by
  have h₁ := periodic_negative_operator hT hk hx hp (fun t => (hode t).symm.le)
  have he : deriv (fun t => -x t) = fun t => -deriv x t := funext (fun t => deriv.fun_neg)
  have h₂ := periodic_negative_operator hT hk hx.neg (hp.comp Neg.neg)
    (fun t => by rw [he, deriv.fun_neg]; nlinarith only [hode t])
  exact fun t => le_antisymm (h₁ t) (neg_nonpos.mp (h₂ t))

private noncomputable def linearDuffing (k c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-k) • ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linearDuffing_apply (k c : ℝ) (z : ℝ × ℝ) :
    linearDuffing k c z = (z.2, -k * z.1 - c * z.2) := rfl

private noncomputable def evolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • A)

private lemma evolution_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (t s : ℝ) :
    evolution A (t + s) = evolution A t * evolution A s := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  unfold evolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right s)

private lemma evolution_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : evolution A 0 = 1 := by simp [evolution]

private lemma evolution_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (t : ℝ) : HasDerivAt (evolution A) (A * evolution A t) t :=
  hasDerivAt_exp_smul_const' A t

private lemma evolution_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) : Continuous (evolution A) :=
  continuous_iff_continuousAt.mpr (fun t => (evolution_deriv A t).continuousAt)

private noncomputable def linearForced {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (f : ℝ → E) (z : E) (t : ℝ) : E :=
  evolution A t (z + ∫ s in (0 : ℝ)..t, evolution A (-s) (f s))

private lemma linearForced_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {f : ℝ → E} (hf : Continuous f) (z : E) (t : ℝ) :
    HasDerivAt (linearForced A f z) (A (linearForced A f z t) + f t) t := by
  have hg : Continuous (fun s => evolution A (-s) (f s)) :=
    ((evolution_continuous A).comp continuous_neg).clm_apply hf
  have hd := (evolution_deriv A t).clm_apply
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z)
  have he : evolution A t * evolution A (-t) = 1 := by
    rw [← evolution_add, add_neg_cancel, evolution_zero]
  have he' : evolution A t (evolution A (-t) (f t)) = f t := by
    change (evolution A t * evolution A (-t)) (f t) = f t
    rw [he, one_apply_eq_self]
  convert hd using 1
  · rfl
  · dsimp [linearForced]
    rw [mul_apply_eq_comp, he']

private lemma linearForced_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (f : ℝ → E) (z : E) : linearForced A f z 0 = z := by
  simp [linearForced, evolution_zero]

private lemma pair_deriv_fst {y : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => (y s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy

private lemma pair_deriv_snd {y : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => (y s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy

private lemma scalar_of_system {k c : ℝ} {f : ℝ → ℝ} {y : ℝ → ℝ × ℝ}
    (hf : Continuous f)
    (hy : ∀ t, HasDerivAt y (linearDuffing k c (y t) + (0, f t)) t) :
    ContDiff ℝ 2 (fun t => (y t).1) ∧
    deriv (fun t => (y t).1) = (fun t => (y t).2) ∧
    ∀ t, deriv (deriv (fun t => (y t).1)) t +
      c * deriv (fun t => (y t).1) t + k * (y t).1 = f t := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  have hd (t : ℝ) : HasDerivAt (fun t => (y t).1) (y t).2 t := by
    simpa only [linearDuffing_apply, Prod.fst_add, add_zero] using pair_deriv_fst (hy t)
  have hdd (t : ℝ) : HasDerivAt (fun t => (y t).2) (-k * (y t).1 - c * (y t).2 + f t) t :=
    pair_deriv_snd (hy t)
  have hde : deriv (fun t => (y t).1) = fun t => (y t).2 := funext (fun t => (hd t).deriv)
  refine ⟨?_, hde, ?_⟩
  · change ContDiff ℝ (1 + 1) _
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hde]
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hdd t).differentiableAt, ?_⟩
    have he : deriv (fun t => (y t).2) = fun t => -k * (y t).1 - c * (y t).2 + f t :=
      funext (fun t => (hdd t).deriv)
    rw [he]
    exact ((hc.fst.const_mul _).sub (hc.snd.const_mul _)).add hf
  · intro t
    rw [hde, (hdd t).deriv]
    ring

private lemma linear_periodic_exists {k c T : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f T) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + k * x t = f t := by
  let A := linearDuffing k c
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := 1 - evolution A T
  have hker (z : ℝ × ℝ) (hz : B z = 0) : z = 0 := by
    have he : evolution A T z = z := by
      change z - evolution A T z = 0 at hz
      exact (sub_eq_zero.mp hz).symm
    let y : ℝ → ℝ × ℝ := fun t => evolution A t z
    have hy (t : ℝ) : HasDerivAt y (A (y t)) t := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (evolution_deriv A t).clm_apply (hasDerivAt_const t z)
    have hys : ∀ t, HasDerivAt y (linearDuffing k c (y t) + (0, (0 : ℝ))) t := by
      simpa only [Prod.mk_zero_zero, add_zero] using hy
    obtain ⟨hx, hd, ho⟩ := scalar_of_system continuous_const hys
    have hyp : Function.Periodic y T := by
      intro t
      dsimp [y]
      rw [evolution_add, mul_apply_eq_comp, he]
    have hxp : Function.Periodic (fun t => (y t).1) T := hyp.comp Prod.fst
    have hzero : ∀ t, (y t).1 = 0 := by
      rcases hk with hn | ⟨hp', hb⟩
      · exact periodic_negative_homogeneous hT hn hx hxp ho
      · exact periodic_positive_homogeneous hT hp' hb hx hxp ho
    have heq : (fun t => (y t).1) = fun _ => 0 := funext hzero
    have hsnd : ∀ t, (y t).2 = 0 := by
      intro t
      have H := congrFun hd t
      simpa only [heq, deriv_const] using H.symm
    have hy0 : y 0 = z := by simp [y, evolution_zero]
    rw [← hy0]
    exact Prod.ext (hzero 0) (hsnd 0)
  have hBi : Function.Injective B := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  have hBs := LinearMap.surjective_of_injective (f := B.toLinearMap) hBi
  let g : ℝ → ℝ × ℝ := fun t => (0, f t)
  have hg : Continuous g := continuous_const.prodMk hf
  obtain ⟨z, hz⟩ := hBs (evolution A T (∫ t in (0 : ℝ)..T, evolution A (-t) (g t)))
  let y := linearForced A g z
  have hy (t : ℝ) : HasDerivAt y (A (y t) + g t) t := linearForced_deriv A hg z t
  have hy0 : y 0 = z := linearForced_zero A g z
  have hyT : y T = y 0 := by
    rw [hy0]
    change evolution A T (z + _) = z
    rw [map_add]
    change z - evolution A T z = _ at hz
    rw [← hz]
    abel
  have hgp : Function.Periodic g T := fun t => by simp only [g, hp t]
  have hys (t : ℝ) : HasDerivAt (fun s => y (s + T))
      (A (y (t + T)) + g t) t := by
    simpa only [Function.comp_def, id_eq, one_smul, hgp t] using
      (hy (t + T)).scomp t ((hasDerivAt_id t).add_const T)
  have hper : Function.Periodic y T := by
    have hv : ∀ t, LipschitzOnWith ‖A‖₊ (fun z => A z + g t) univ :=
      fun t => (LipschitzWith.of_dist_le_mul (fun u v => by
        simpa only [dist_add_right] using A.lipschitzWith.dist_le_mul u v)).lipschitzOnWith
    have heq := ODE_solution_unique_univ hv (fun t => ⟨hys t, mem_univ _⟩)
      (fun t => ⟨hy t, mem_univ _⟩) (t₀ := 0) (by simpa only [zero_add] using hyT)
    exact congrFun heq
  obtain ⟨hx, _, ho⟩ := scalar_of_system hf hy
  exact ⟨fun t => (y t).1, hx, hper.comp Prod.fst, ho⟩

private lemma periodic_positive_operator_nonneg {a c T : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T) (ha : 0 < a)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, 0 ≤ deriv (deriv x) t + c * deriv x t + a * x t) :
    ∀ t, 0 ≤ x t := by
  have H (ε : ℝ) (hε : 0 < ε) : ∀ t, 0 < x t + ε := by
    have hd : deriv (fun t => x t + ε) = deriv x := deriv_add_const' ε
    apply periodic_positive_operator hT ha hab (hx.add contDiff_const)
      (fun t => by rw [hp t])
    intro t
    rw [hd]
    nlinarith only [hode t, mul_pos ha hε]
  intro t
  by_contra hn
  have hn : x t < 0 := lt_of_not_ge hn
  have HH := H (-x t / 2) (by linarith) t
  linarith

private lemma periodic_operator_bound {k c T C : ℝ} {x : ℝ → ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (hode : ∀ t, |deriv (deriv x) t + c * deriv x t + k * x t| ≤ |k| * C) :
    ∀ t, |x t| ≤ C := by
  have hdn : deriv (fun t => C - x t) = fun t => -deriv x t :=
    deriv_const_sub' C
  have hdp : deriv (fun t => C + x t) = deriv x := deriv_const_add' C
  have hdn' : deriv (fun t => x t - C) = deriv x := deriv_sub_const_fun C
  have hdp' : deriv (fun t => -x t - C) = fun t => -deriv x t :=
    funext (fun t => by simp only [deriv_sub_const, deriv.fun_neg])
  rcases hk with hk | ⟨hk, hkb⟩
  · have h1 : ∀ t, x t - C ≤ 0 := by
      apply periodic_negative_operator (c := c) hT hk (hx.sub contDiff_const) (fun t => by rw [hp t])
      intro t
      rw [hdn']
      have H := (abs_le.mp (hode t)).1
      rw [abs_of_neg hk] at H
      linarith
    have h2 : ∀ t, -x t - C ≤ 0 := by
      apply periodic_negative_operator (c := c) hT hk (hx.neg.sub contDiff_const) (fun t => by rw [hp t])
      intro t
      rw [hdp', deriv.fun_neg]
      have H := (abs_le.mp (hode t)).2
      rw [abs_of_neg hk] at H
      linarith
    intro t
    exact abs_le.mpr ⟨by linarith [h2 t], by linarith [h1 t]⟩
  · have h1 : ∀ t, 0 ≤ C - x t := by
      apply periodic_positive_operator_nonneg hT hk hkb (contDiff_const.sub hx)
        (fun t => by rw [hp t])
      intro t
      rw [hdn, deriv.fun_neg]
      have H := (abs_le.mp (hode t)).2
      rw [abs_of_pos hk] at H
      linarith
    have h2 : ∀ t, 0 ≤ C + x t := by
      apply periodic_positive_operator_nonneg hT hk hkb (contDiff_const.add hx)
        (fun t => by rw [hp t])
      intro t
      rw [hdp]
      have H := (abs_le.mp (hode t)).1
      rw [abs_of_pos hk] at H
      linarith
    intro t
    exact abs_le.mpr ⟨by linarith [h2 t], by linarith [h1 t]⟩

private abbrev PeriodicBC (T : ℝ) := { f : ℝ →ᵇ ℝ // Function.Periodic f T }

private lemma periodicBC_closed (T : ℝ) :
    IsClosed { f : ℝ →ᵇ ℝ | Function.Periodic f T } := by
  have he : { f : ℝ →ᵇ ℝ | Function.Periodic f T } =
      ⋂ t : ℝ, {f : ℝ →ᵇ ℝ | f (t + T) = f t} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, Function.Periodic]
  rw [he]
  apply isClosed_iInter
  intro t
  exact isClosed_eq (ContinuousEvalConst.continuous_eval_const _)
    (ContinuousEvalConst.continuous_eval_const _)

private noncomputable def linearInverse {k c T : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (f : PeriodicBC T) : PeriodicBC T := by
  let x := Classical.choose (linear_periodic_exists hT hk f.1.continuous f.2)
  have hx := Classical.choose_spec (linear_periodic_exists hT hk f.1.continuous f.2)
  have hk0 : k ≠ 0 := hk.elim ne_of_lt (fun h => ne_of_gt h.1)
  have hC : 0 ≤ ‖f.1‖ / |k| := div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hxb : ∀ t, |x t| ≤ ‖f.1‖ / |k| := by
    apply periodic_operator_bound hT hk hx.1 hx.2.1
    intro t
    rw [hx.2.2 t, mul_div_cancel₀ _ (abs_ne_zero.mpr hk0)]
    exact f.1.norm_coe_le_norm t
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup x hx.1.continuous _
    (fun t => hxb t), hx.2.1⟩

private lemma linearInverse_spec {k c T : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (f : PeriodicBC T) :
    ContDiff ℝ 2 (linearInverse hT hk f).1 ∧
      ∀ t, deriv (deriv (linearInverse hT hk f).1) t +
        c * deriv (linearInverse hT hk f).1 t + k * (linearInverse hT hk f).1 t = f.1 t := by
  have H := Classical.choose_spec (linear_periodic_exists hT hk f.1.continuous f.2)
  exact ⟨H.1, H.2.2⟩

private lemma linearInverse_dist {k c T C : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (f g : PeriodicBC T) (hC : 0 ≤ C)
    (hfg : ∀ t, |f.1 t - g.1 t| ≤ |k| * C) :
    dist (linearInverse hT hk f) (linearInverse hT hk g) ≤ C := by
  obtain ⟨hf, hfo⟩ := linearInverse_spec hT hk f
  obtain ⟨hg, hgo⟩ := linearInverse_spec hT hk g
  let x : ℝ → ℝ := fun t => (linearInverse hT hk f).1 t - (linearInverse hT hk g).1 t
  have hd : deriv x = fun t => deriv (linearInverse hT hk f).1 t -
      deriv (linearInverse hT hk g).1 t := by
    funext t
    exact ((hf.differentiable (by simp) t).hasDerivAt.sub
      (hg.differentiable (by simp) t).hasDerivAt).deriv
  have hdd (t : ℝ) : deriv (deriv x) t = deriv (deriv (linearInverse hT hk f).1) t -
      deriv (deriv (linearInverse hT hk g).1) t := by
    rw [hd]
    exact ((hf.differentiable_deriv_two t).hasDerivAt.sub
      (hg.differentiable_deriv_two t).hasDerivAt).deriv
  have hb : ∀ t, |x t| ≤ C := by
    apply periodic_operator_bound hT hk (hf.sub hg)
      (fun t => by dsimp [x]; rw [(linearInverse hT hk f).2 t, (linearInverse hT hk g).2 t])
    intro t
    have he : deriv (deriv x) t + c * deriv x t + k * x t = f.1 t - g.1 t := by
      rw [hdd, hd]
      dsimp [x]
      linarith only [hfo t, hgo t]
    rw [he]
    exact hfg t
  change dist (linearInverse hT hk f).1 (linearInverse hT hk g).1 ≤ C
  apply (BoundedContinuousFunction.dist_le hC).mpr
  intro t
  exact hb t

private lemma linearInverse_band {k c T l u : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (f : PeriodicBC T)
    (hb : ∀ t, (k < 0 → k * u ≤ f.1 t ∧ f.1 t ≤ k * l) ∧
      (0 < k → k * l ≤ f.1 t ∧ f.1 t ≤ k * u)) :
    ∀ t, (linearInverse hT hk f).1 t ∈ Icc l u := by
  let x := (linearInverse hT hk f).1
  obtain ⟨hx, hxo⟩ := linearInverse_spec hT hk f
  have hd₁ : deriv (fun t => x t - u) = deriv x := deriv_sub_const_fun u
  have hd₂ : deriv (fun t => l - x t) = fun t => -deriv x t := deriv_const_sub' l
  have hd₃ : deriv (fun t => u - x t) = fun t => -deriv x t := deriv_const_sub' u
  have hd₄ : deriv (fun t => x t - l) = deriv x := deriv_sub_const_fun l
  rcases hk with hn | ⟨hp, hab⟩
  · have hu : ∀ t, x t - u ≤ 0 := by
      apply periodic_negative_operator (c := c) hT hn (hx.sub contDiff_const)
        (fun t => by rw [(linearInverse hT (Or.inl hn) f).2 t])
      intro t
      rw [hd₁]
      have H := ((hb t).1 hn).1
      dsimp [x]
      linarith only [hxo t, H]
    have hl : ∀ t, l - x t ≤ 0 := by
      apply periodic_negative_operator (c := c) hT hn (contDiff_const.sub hx)
        (fun t => by rw [(linearInverse hT (Or.inl hn) f).2 t])
      intro t
      rw [hd₂, deriv.fun_neg]
      have H := ((hb t).1 hn).2
      dsimp [x]
      linarith only [hxo t, H]
    exact fun t => ⟨by linarith [hl t], by linarith [hu t]⟩
  · have hu : ∀ t, 0 ≤ u - x t := by
      apply periodic_positive_operator_nonneg (c := c) hT hp hab (contDiff_const.sub hx)
        (fun t => by rw [(linearInverse hT (Or.inr ⟨hp, hab⟩) f).2 t])
      intro t
      rw [hd₃, deriv.fun_neg]
      have H := ((hb t).2 hp).2
      dsimp [x]
      linarith only [hxo t, H]
    have hl : ∀ t, 0 ≤ x t - l := by
      apply periodic_positive_operator_nonneg (c := c) hT hp hab (hx.sub contDiff_const)
        (fun t => by rw [(linearInverse hT (Or.inr ⟨hp, hab⟩) f).2 t])
      intro t
      rw [hd₄]
      have H := ((hb t).2 hp).1
      dsimp [x]
      linarith only [hxo t, H]
    exact fun t => ⟨by linarith [hl t], by linarith [hu t]⟩

private noncomputable def cubicForcing (a k T : ℝ) (h x : PeriodicBC T) : PeriodicBC T :=
  ⟨h.1 + (k - a) • x.1 + x.1 ^ 3, fun t => by
    change h.1 (t + T) + (k - a) * x.1 (t + T) + x.1 (t + T) ^ 3 = _
    rw [h.2 t, x.2 t]
    rfl⟩

private lemma cubicForcing_apply (a k T : ℝ) (h x : PeriodicBC T) (t : ℝ) :
    (cubicForcing a k T h x).1 t = h.1 t + (k - a) * x.1 t + x.1 t ^ 3 := rfl

private lemma cubic_contraction_exists {a k c T l u K : ℝ}
    (hT : 0 < T)
    (hk : k < 0 ∨ (0 < k ∧ k < (Real.pi / T) ^ 2 + c ^ 2 / 4))
    (hlu : l ≤ u) (hK : 0 ≤ K) (hKk : K < |k|) (h : PeriodicBC T)
    (hband : ∀ t z, z ∈ Icc l u →
      (k < 0 → k * u ≤ h.1 t + (k - a) * z + z ^ 3 ∧
        h.1 t + (k - a) * z + z ^ 3 ≤ k * l) ∧
      (0 < k → k * l ≤ h.1 t + (k - a) * z + z ^ 3 ∧
        h.1 t + (k - a) * z + z ^ 3 ≤ k * u))
    (hlip : ∀ z ∈ Icc l u, ∀ w ∈ Icc l u,
      |((k - a) * z + z ^ 3) - ((k - a) * w + w ^ 3)| ≤ K * |z - w|) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, x t ∈ Icc l u) ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h.1 t := by
  let _ : CompleteSpace (PeriodicBC T) := (periodicBC_closed T).completeSpace_coe
  let S : Set (PeriodicBC T) := {x | ∀ t, x.1 t ∈ Icc l u}
  have hS : IsClosed S := by
    have he : S = ⋂ t : ℝ, {x : PeriodicBC T | x.1 t ∈ Icc l u} := by ext x; simp [S]
    rw [he]
    apply isClosed_iInter
    intro t
    exact isClosed_Icc.preimage ((ContinuousEvalConst.continuous_eval_const t).comp continuous_subtype_val)
  let Φ : PeriodicBC T → PeriodicBC T := fun x => linearInverse hT hk (cubicForcing a k T h x)
  have hΦ : MapsTo Φ S S := by
    intro x hx
    apply linearInverse_band hT hk
    intro t
    exact hband t (x.1 t) (hx t)
  have hkabs : 0 < |k| := lt_of_le_of_lt hK hKk
  let R : ℝ≥0 := ⟨K / |k|, div_nonneg hK hkabs.le⟩
  have hcon : ContractingWith R (hΦ.restrict Φ S S) := by
    refine ⟨(div_lt_one hkabs).mpr hKk, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (Φ x.1) (Φ y.1) ≤ K / |k| * dist x y
    apply linearInverse_dist hT hk _ _ (mul_nonneg (div_nonneg hK hkabs.le) dist_nonneg)
    intro t
    rw [cubicForcing_apply, cubicForcing_apply]
    have he : h.1 t + (k - a) * x.1.1 t + x.1.1 t ^ 3 -
        (h.1 t + (k - a) * y.1.1 t + y.1.1 t ^ 3) =
        ((k - a) * x.1.1 t + x.1.1 t ^ 3) - ((k - a) * y.1.1 t + y.1.1 t ^ 3) := by ring
    rw [he, ← mul_assoc, mul_div_cancel₀ K hkabs.ne']
    have H := hlip (x.1.1 t) (x.2 t) (y.1.1 t) (y.2 t)
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ hK
    exact BoundedContinuousFunction.dist_coe_le_dist (f := x.1.1) (g := y.1.1) t
  let x₀ : PeriodicBC T := ⟨BoundedContinuousFunction.const ℝ l, fun _ => rfl⟩
  have hx₀ : x₀ ∈ S := fun _ => ⟨le_rfl, hlu⟩
  obtain ⟨x, hx, he, _⟩ := hcon.exists_fixedPoint' hS.isComplete hΦ hx₀ (edist_ne_top _ _)
  obtain ⟨hxc, hxo⟩ := linearInverse_spec hT hk (cubicForcing a k T h x)
  have he' : linearInverse hT hk (cubicForcing a k T h x) = x := he
  rw [he'] at hxc hxo
  refine ⟨x.1, hxc, x.2, hx, fun t => ?_⟩
  have H := hxo t
  rw [cubicForcing_apply] at H
  linarith only [H]

private lemma cubic_factor (a k z w : ℝ) :
    ((k - a) * z + z ^ 3) - ((k - a) * w + w ^ 3) =
      (z - w) * (k - a + z ^ 2 + z * w + w ^ 2) := by ring

private lemma cubic_positive_secant {l u z w : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hz : z ∈ Icc l u) (hw : w ∈ Icc l u) :
    3 * l ^ 2 ≤ z ^ 2 + z * w + w ^ 2 ∧
      z ^ 2 + z * w + w ^ 2 ≤ 3 * u ^ 2 := by
  have hz0 : 0 ≤ z := hl.trans hz.1
  have hw0 : 0 ≤ w := hl.trans hw.1
  have hu0 : 0 ≤ u := hl.trans hlu
  have hzl := mul_le_mul hz.1 hz.1 hl hz0
  have hwl := mul_le_mul hw.1 hw.1 hl hw0
  have hzwl := mul_le_mul hz.1 hw.1 hl hz0
  have hzu := mul_le_mul hz.2 hz.2 hz0 hu0
  have hwu := mul_le_mul hw.2 hw.2 hw0 hu0
  have hzwu := mul_le_mul hz.2 hw.2 hw0 hu0
  constructor <;> nlinarith only [hzl, hwl, hzwl, hzu, hwu, hzwu]

private lemma cubic_negative_secant {l u z w : ℝ} (hu : u ≤ 0) (hlu : l ≤ u)
    (hz : z ∈ Icc l u) (hw : w ∈ Icc l u) :
    3 * u ^ 2 ≤ z ^ 2 + z * w + w ^ 2 ∧
      z ^ 2 + z * w + w ^ 2 ≤ 3 * l ^ 2 := by
  have H := cubic_positive_secant (l := -u) (u := -l) (z := -z) (w := -w)
    (neg_nonneg.mpr hu) (neg_le_neg hlu) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
    ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩
  simpa only [neg_sq, neg_mul_neg] using H

private lemma cubic_decreasing_exists {a c T l u m M : ℝ}
    (hT : 0 < T) (hlu : l ≤ u) (hm : a < m) (hM : 0 < M)
    (hMm : m ≤ M) (ha : 0 < a) (h : PeriodicBC T)
    (hs : ∀ z ∈ Icc l u, ∀ w ∈ Icc l u,
      m ≤ z ^ 2 + z * w + w ^ 2 ∧ z ^ 2 + z * w + w ^ 2 ≤ M)
    (hl : ∀ t, h.1 t ≤ a * l - l ^ 3)
    (hu : ∀ t, a * u - u ^ 3 ≤ h.1 t) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, x t ∈ Icc l u) ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h.1 t := by
  have hK : 0 ≤ M + a - m := by linarith
  have hKk : M + a - m < |-M| := by rw [abs_neg, abs_of_pos hM]; linarith
  apply cubic_contraction_exists (k := -M) (K := M + a - m)
    hT (Or.inl (neg_neg_of_pos hM)) hlu hK hKk h
  · intro t z hz
    have H₁ := hs l ⟨le_rfl, hlu⟩ z hz
    have H₂ := hs z hz u ⟨hlu, le_rfl⟩
    have A : ((-M - a) * z + z ^ 3) ≤ ((-M - a) * l + l ^ 3) := by
      have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1)
        (show -M - a + z ^ 2 + z * l + l ^ 2 ≤ 0 by nlinarith only [H₁.2, ha])
      rw [← cubic_factor] at H
      exact sub_nonpos.mp H
    have B : ((-M - a) * u + u ^ 3) ≤ ((-M - a) * z + z ^ 3) := by
      have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2)
        (show -M - a + u ^ 2 + u * z + z ^ 2 ≤ 0 by nlinarith only [H₂.2, ha])
      rw [← cubic_factor] at H
      exact sub_nonpos.mp H
    refine ⟨fun _ => ⟨?_, ?_⟩, fun hbad => False.elim ((not_lt_of_ge (neg_nonpos.mpr hM.le)) hbad)⟩
    · linarith only [B, hu t]
    · linarith only [A, hl t]
  · intro z hz w hw
    rw [cubic_factor, abs_mul, mul_comm |z - w|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have H := hs z hz w hw
    apply abs_le.mpr
    constructor <;> linarith only [H.1, H.2, ha, hMm]

private lemma negative_cubic_exists {a c T : ℝ}
    (ha : 0 < a) (hT : 0 < T) (h : PeriodicBC T) (hh : ∀ t, 0 < h.1 t) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, x t ≤ -Real.sqrt a) ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h.1 t := by
  let R := a + ‖h.1‖ + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hs0 := Real.sqrt_nonneg a
  have hs2 := Real.sq_sqrt ha.le
  have hRs : Real.sqrt a ≤ R := by
    have ha' := sq_nonneg (a - 1)
    dsimp [R]
    nlinarith [norm_nonneg h.1]
  have hR2 : a + 1 ≤ R ^ 2 := by
    have ha' := sq_nonneg (a - 1)
    have hRn : 0 ≤ ‖h.1‖ := norm_nonneg _
    have hR' : a + 2 ≤ R := by dsimp [R]; linarith
    nlinarith
  have hpoly : ‖h.1‖ ≤ R ^ 3 - a * R := by
    have H := mul_le_mul_of_nonneg_right hR2 hR.le
    have hR' : ‖h.1‖ ≤ R := by dsimp [R]; linarith
    nlinarith only [H, hR']
  obtain ⟨x, hx, hp, hb, ho⟩ := cubic_decreasing_exists (c := c)
    (l := -R) (u := -Real.sqrt a) (m := 3 * a) (M := 3 * R ^ 2)
    hT (by linarith) (by linarith) (by positivity)
    (by nlinarith) ha h
    (fun z hz w hw => by
      have H := cubic_negative_secant (neg_nonpos.mpr hs0) (by linarith) hz hw
      simpa only [neg_sq, hs2] using H)
    (fun t => by have H := h.1.apply_le_norm t; nlinarith only [H, hpoly])
    (fun t => by
      have H := hh t
      have he := congrArg (fun z : ℝ => z * Real.sqrt a) hs2
      nlinarith only [H, he])
  exact ⟨x, hx, hp, fun t => (hb t).2, ho⟩

private lemma cubic_threshold {a : ℝ} (ha : 0 < a) :
    0 < Real.sqrt (a / 3) ∧
    3 * Real.sqrt (a / 3) ^ 2 = a ∧
    Real.sqrt (4 * a ^ 3 / 27) = 2 * Real.sqrt (a / 3) ^ 3 := by
  have hs0 : 0 < Real.sqrt (a / 3) := Real.sqrt_pos.mpr (by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ a / 3 by positivity)
  refine ⟨hs0, by linarith, ?_⟩
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  calc
    4 * a ^ 3 / 27 = 4 * (Real.sqrt (a / 3) ^ 2) ^ 3 := by rw [hs2]; ring
    _ = (2 * Real.sqrt (a / 3) ^ 3) ^ 2 := by ring

private lemma positive_cubic_barriers {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (h : PeriodicBC T) (hh : ∀ t, 0 < h.1 t ∧ h.1 t < Real.sqrt (4 * a ^ 3 / 27)) :
    ∃ b d : ℝ, 0 < b ∧ b < Real.sqrt (a / 3) ∧
      Real.sqrt (a / 3) < d ∧ d < Real.sqrt a ∧
      (∀ t, h.1 t < a * b - b ^ 3) ∧ (∀ t, h.1 t < a * d - d ^ 3) := by
  let s := Real.sqrt (a / 3)
  obtain ⟨hs, hs2, hs3⟩ := cubic_threshold ha
  have Hs : a * s - s ^ 3 = Real.sqrt (4 * a ^ 3 / 27) := by
    rw [hs3]
    have H := congrArg (fun z : ℝ => z * s) hs2
    dsimp [s] at *
    nlinarith only [H]
  have hsA : s < Real.sqrt a := by
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith
  obtain ⟨t₀, ht₀⟩ := (periodic_extrema h.2 hT.ne' h.1.continuous).1
  have ht₀s : h.1 t₀ < a * s - s ^ 3 := by rw [Hs]; exact (hh t₀).2
  have Hn : ∀ᶠ z : ℝ in 𝓝 s, h.1 t₀ < a * z - z ^ 3 :=
    (show Continuous (fun z : ℝ => a * z - z ^ 3) by fun_prop).continuousAt.eventually
      (lt_mem_nhds ht₀s)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp Hn
  let e := min ε (min s (Real.sqrt a - s)) / 2
  have he0 : 0 < e := by dsimp [e]; exact div_pos (lt_min hε (lt_min hs (sub_pos.mpr hsA))) (by norm_num)
  have heε : e < ε := by
    have H := min_le_left ε (min s (Real.sqrt a - s))
    dsimp [e] at *
    linarith
  have hes : e < s := by
    have H := (min_le_right ε (min s (Real.sqrt a - s))).trans (min_le_left _ _)
    dsimp [e] at *
    linarith
  have heA : e < Real.sqrt a - s := by
    have H := (min_le_right ε (min s (Real.sqrt a - s))).trans (min_le_right _ _)
    dsimp [e] at *
    linarith
  have he₁ := he (s - e) (by rw [Metric.mem_ball, Real.dist_eq]; simpa [abs_of_pos he0] using heε)
  have he₂ := he (s + e) (by rw [Metric.mem_ball, Real.dist_eq]; simpa [abs_of_pos he0] using heε)
  refine ⟨s - e, s + e, by linarith, by dsimp [s] at *; linarith,
    by dsimp [s] at *; linarith, by linarith, ?_, ?_⟩
  · exact fun t => (ht₀ t).trans_lt he₁
  · exact fun t => (ht₀ t).trans_lt he₂

private lemma middle_cubic_exists {a c T b : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hb : 0 < b) (hb' : b < Real.sqrt (a / 3))
    (h : PeriodicBC T) (hh : ∀ t, 0 < h.1 t)
    (hhb : ∀ t, h.1 t < a * b - b ^ 3) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, x t ∈ Icc 0 b) ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h.1 t := by
  have hK : 0 ≤ 3 * b ^ 2 := by positivity
  have hKk : 3 * b ^ 2 < |a| := by
    rw [abs_of_pos ha]
    have H := Real.sq_sqrt (show 0 ≤ a / 3 by positivity)
    nlinarith [Real.sqrt_nonneg (a / 3)]
  apply cubic_contraction_exists (k := a) (K := 3 * b ^ 2)
    hT (Or.inr ⟨ha, hab⟩) hb.le hK hKk h
  · intro t z hz
    refine ⟨fun hn => False.elim ((not_lt_of_ge ha.le) hn), fun _ => ⟨?_, ?_⟩⟩
    · have H := hh t
      have H' : 0 ≤ z ^ 3 := pow_nonneg hz.1 _
      nlinarith only [H, H']
    · have H := hhb t
      have H' := pow_le_pow_left₀ hz.1 hz.2 3
      nlinarith only [H, H']
  · intro z hz w hw
    rw [cubic_factor]
    simp only [sub_self, zero_add, abs_mul]
    rw [mul_comm |z - w|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    obtain ⟨H₁, H₂⟩ := cubic_positive_secant (l := 0) le_rfl hb.le hz hw
    rw [abs_of_nonneg (by nlinarith only [H₁])]
    exact H₂

private lemma upper_cubic_exists {a c T d : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hd : Real.sqrt (a / 3) < d) (hd' : d < Real.sqrt a)
    (h : PeriodicBC T) (hh : ∀ t, 0 < h.1 t)
    (hhd : ∀ t, h.1 t < a * d - d ^ 3) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, x t ∈ Icc d (Real.sqrt a)) ∧
      ∀ t, deriv (deriv x) t + c * deriv x t + a * x t - x t ^ 3 = h.1 t := by
  have hd0 : 0 < d := lt_of_le_of_lt (Real.sqrt_nonneg _) hd
  have hd2 : a < 3 * d ^ 2 := by
    have H := Real.sq_sqrt (show 0 ≤ a / 3 by positivity)
    nlinarith [Real.sqrt_nonneg (a / 3)]
  have hA := Real.sq_sqrt ha.le
  apply cubic_decreasing_exists (c := c) (m := 3 * d ^ 2) (M := 3 * a)
    hT hd'.le hd2 (by positivity) (by nlinarith [Real.sqrt_nonneg a]) ha h
  · intro z hz w hw
    have H := cubic_positive_secant hd0.le hd'.le hz hw
    simpa only [hA] using H
  · exact fun t => (hhd t).le
  · intro t
    have H := hh t
    have he := congrArg (fun z : ℝ => z * Real.sqrt a) hA
    nlinarith only [H, he]

private lemma duffing_difference {a c T : ℝ} {h x y : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) (hy : DuffingPeriodicSolution a c T h y) :
    ∀ t, deriv (deriv (fun t => y t - x t)) t + c * deriv (fun t => y t - x t) t +
      (a - (x t ^ 2 + x t * y t + y t ^ 2)) * (y t - x t) = 0 := by
  have hd : deriv (fun t => y t - x t) = fun t => deriv y t - deriv x t :=
    funext (fun t => ((hy.2.1.differentiable (by simp) t).hasDerivAt.sub
      (hx.2.1.differentiable (by simp) t).hasDerivAt).deriv)
  intro t
  rw [hd, deriv_fun_sub (hy.2.1.differentiable_deriv_two t) (hx.2.1.differentiable_deriv_two t)]
  nlinarith only [hx.2.2 t, hy.2.2 t]

private lemma duffing_order {a c T : ℝ} {h x y : ℝ → ℝ}
    (hT : 0 < T) (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : DuffingPeriodicSolution a c T h x) (hy : DuffingPeriodicSolution a c T h y) :
    x = y ∨ (∀ t, x t < y t) ∨ (∀ t, y t < x t) := by
  have hq (t : ℝ) : a - (x t ^ 2 + x t * y t + y t ^ 2) ≤ a := by
    nlinarith [sq_nonneg (x t + y t), sq_nonneg (x t), sq_nonneg (y t)]
  rcases periodic_homogeneous_order hT hab hq (hy.2.1.sub hx.2.1)
      (fun t => by rw [hx.1 t, hy.1 t]) (duffing_difference hx hy) with H | H | H
  · left
    exact funext (fun t => (sub_eq_zero.mp (H t)).symm)
  · right; left
    exact fun t => sub_pos.mp (H t)
  · right; right
    exact fun t => sub_neg.mp (H t)

private lemma duffing_sign {a c T : ℝ} {h x : ℝ → ℝ}
    (hT : 0 < T) (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hh : ∀ t, 0 < h t) (hx : DuffingPeriodicSolution a c T h x) :
    (∀ t, 0 < x t) ∨ (∀ t, x t < 0) := by
  apply periodic_forced_sign (q := fun t => a - x t ^ 2) hT hab
    (fun t => sub_le_self _ (sq_nonneg _)) hx.2.1 hx.1
  intro t
  have H := hx.2.2 t
  have H' := hh t
  nlinarith only [H, H']

private lemma duffing_negative_bound {a c T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 < T) (hh : ∀ t, 0 < h t)
    (hx : DuffingPeriodicSolution a c T h x) (hn : ∀ t, x t < 0) :
    ∀ t, x t < -Real.sqrt a := by
  obtain ⟨s, hs⟩ := (periodic_extrema hx.1 hT.ne' hx.2.1.continuous).1
  have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
  have hd := hm.deriv_eq_zero
  have hdd := local_max_second_nonpos hm hx.2.1.continuous.continuousAt
  have ho := hx.2.2 s
  rw [hd, mul_zero, add_zero] at ho
  have hp : 0 < a * x s - x s ^ 3 := by linarith [hh s]
  have hsq : a < x s ^ 2 := by
    by_contra H
    have H' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_gt H)) (hn s).le
    nlinarith only [H', hp]
  have hb : x s < -Real.sqrt a := by
    have H := Real.sq_sqrt ha.le
    have H' := Real.sqrt_nonneg a
    have H'' := hn s
    nlinarith only [H, H', H'', hsq]
  exact fun t => (hs t).trans_lt hb

private lemma negative_coefficient_unique {c T : ℝ} {q w : ℝ → ℝ}
    (hT : 0 < T) (hq : ∀ t, q t < 0) (hw : ContDiff ℝ 2 w)
    (hp : Function.Periodic w T)
    (ho : ∀ t, deriv (deriv w) t + c * deriv w t + q t * w t = 0) :
    ∀ t, w t = 0 := by
  have H : ∀ t, w t ≤ 0 := by
    obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hw.continuous).1
    have hm : IsLocalMax w s := Filter.Eventually.of_forall hs
    have hd := hm.deriv_eq_zero
    have hdd := local_max_second_nonpos hm hw.continuous.continuousAt
    have ho' := ho s
    rw [hd, mul_zero, add_zero] at ho'
    have hb : w s ≤ 0 := by
      by_contra hb
      have H' := mul_neg_of_neg_of_pos (hq s) (lt_of_not_ge hb)
      linarith only [hdd, ho', H']
    exact fun t => (hs t).trans hb
  obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hw.continuous).2
  have hm : IsLocalMin w s := Filter.Eventually.of_forall hs
  have hd := hm.deriv_eq_zero
  have hdd := local_min_second_nonneg hm hw.continuous.continuousAt
  have ho' := ho s
  rw [hd, mul_zero, add_zero] at ho'
  have hb : 0 ≤ w s := by
    by_contra hb
    have H' := mul_pos_of_neg_of_neg (hq s) (lt_of_not_ge hb)
    linarith only [hdd, ho', H']
  exact fun t => le_antisymm (H t) (hb.trans (hs t))

private lemma duffing_negative_unique {a c T : ℝ} {h x y : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 < T) (hh : ∀ t, 0 < h t)
    (hx : DuffingPeriodicSolution a c T h x) (hy : DuffingPeriodicSolution a c T h y)
    (hxn : ∀ t, x t < 0) (hyn : ∀ t, y t < 0) : x = y := by
  have hxB := duffing_negative_bound ha hT hh hx hxn
  have hyB := duffing_negative_bound ha hT hh hy hyn
  have hq (t : ℝ) : a - (x t ^ 2 + x t * y t + y t ^ 2) < 0 := by
    have H := Real.sq_sqrt ha.le
    have H' := Real.sqrt_nonneg a
    have H'' := mul_pos_of_neg_of_neg (hxn t) (hyn t)
    nlinarith [hxB t, hyB t, sq_nonneg (y t)]
  have hz := negative_coefficient_unique hT hq (hy.2.1.sub hx.2.1)
    (fun t => by rw [hx.1 t, hy.1 t]) (duffing_difference hx hy)
  exact funext (fun t => (sub_eq_zero.mp (hz t)).symm)

private lemma ordered_coefficients_impossible {c T : ℝ} {q r u v : ℝ → ℝ}
    (hT : 0 < T) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : Function.Periodic u T) (hvp : Function.Periodic v T)
    (hupos : ∀ t, 0 < u t) (hvpos : ∀ t, 0 < v t)
    (hqr : ∀ t, r t < q t)
    (huo : ∀ t, deriv (deriv u) t + c * deriv u t + q t * u t = 0)
    (hvo : ∀ t, deriv (deriv v) t + c * deriv v t + r t * v t = 0) : False := by
  let f : ℝ → ℝ := fun t => u t / v t
  have hf : Continuous f := hu.continuous.div hv.continuous (fun t => (hvpos t).ne')
  have hfp : Function.Periodic f T := fun t => by dsimp [f]; rw [hup t, hvp t]
  obtain ⟨s, hs⟩ := (periodic_extrema hfp hT.ne' hf).2
  let w : ℝ → ℝ := fun t => u t - f s * v t
  have hws : w s = 0 := by dsimp [w, f]; rw [div_mul_cancel₀ _ (hvpos s).ne', sub_self]
  have hwm : IsLocalMin w s := by
    apply Filter.Eventually.of_forall
    intro t
    rw [hws]
    exact sub_nonneg.mpr ((le_div_iff₀ (hvpos t)).mp (hs t))
  have hwd : deriv w = fun t => deriv u t - f s * deriv v t := by
    funext t
    exact ((hu.differentiable (by simp) t).hasDerivAt.sub
      ((hv.differentiable (by simp) t).hasDerivAt.const_mul (f s))).deriv
  have hwdd : deriv (deriv w) s = deriv (deriv u) s - f s * deriv (deriv v) s := by
    rw [hwd]
    exact ((hu.differentiable_deriv_two s).hasDerivAt.sub
      ((hv.differentiable_deriv_two s).hasDerivAt.const_mul (f s))).deriv
  have h1 : deriv u s = f s * deriv v s := by
    have H := hwm.deriv_eq_zero
    rw [hwd] at H
    exact sub_eq_zero.mp H
  have h2 := local_min_second_nonneg hwm (hu.continuous.sub (hv.continuous.const_mul (f s))).continuousAt
  rw [hwdd] at h2
  have h0 : u s = f s * v s := sub_eq_zero.mp hws
  have h3 := huo s
  rw [h1, h0] at h3
  have h4 := congrArg (fun z : ℝ => f s * z) (hvo s)
  have h5 := mul_pos (div_pos (hupos s) (hvpos s)) (mul_pos (sub_pos.mpr (hqr s)) (hvpos s))
  change 0 < f s * ((q s - r s) * v s) at h5
  nlinarith only [h2, h3, h4, h5]

private lemma duffing_not_three_positive {a c T : ℝ} {h x y z : ℝ → ℝ}
    (hT : 0 < T)
    (hx : DuffingPeriodicSolution a c T h x)
    (hy : DuffingPeriodicSolution a c T h y)
    (hz : DuffingPeriodicSolution a c T h z)
    (hp : ∀ t, 0 < x t) (hxy : ∀ t, x t < y t) (hyz : ∀ t, y t < z t) : False := by
  apply ordered_coefficients_impossible hT (hy.2.1.sub hx.2.1) (hz.2.1.sub hy.2.1)
    (fun t => by rw [hx.1 t, hy.1 t]) (fun t => by rw [hy.1 t, hz.1 t])
    (fun t => sub_pos.mpr (hxy t)) (fun t => sub_pos.mpr (hyz t))
    (fun t => ?_) (duffing_difference hx hy) (duffing_difference hy hz)
  have h1 := hp t
  have h2 := hxy t
  have h3 := hyz t
  have h4 := mul_pos (sub_pos.mpr (h2.trans h3)) (show 0 < x t + y t + z t by linarith)
  nlinarith only [h4]

private lemma duffing_large_forcing_negative {a c T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 < T)
    (hh : ∀ t, Real.sqrt (4 * a ^ 3 / 27) < h t)
    (hx : DuffingPeriodicSolution a c T h x) : ∀ t, x t < 0 := by
  obtain ⟨s, hs⟩ := (periodic_extrema hx.1 hT.ne' hx.2.1.continuous).1
  have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
  have hd := hm.deriv_eq_zero
  have hdd := local_max_second_nonpos hm hx.2.1.continuous.continuousAt
  have ho := hx.2.2 s
  rw [hd, mul_zero, add_zero] at ho
  have hp : Real.sqrt (4 * a ^ 3 / 27) < a * x s - x s ^ 3 := by linarith [hh s]
  have hn : x s < 0 := by
    by_contra hn
    have hxs : 0 ≤ x s := le_of_not_gt hn
    obtain ⟨hb, hb2, hb3⟩ := cubic_threshold ha
    rw [hb3] at hp
    have H := mul_nonneg (sq_nonneg (x s - Real.sqrt (a / 3)))
      (show 0 ≤ x s + 2 * Real.sqrt (a / 3) by positivity)
    have H' := congrArg (fun z : ℝ => z * x s) hb2
    nlinarith only [H, H', hp]
  exact fun t => (hs t).trans_lt hn

/-- Global solutions for a uniformly Lipschitz right-hand side that is continuous in time. This is
the canonical `ode_global_exists_of_global_lipschitz`; joint continuity of `Function.uncurry F`
follows from the uniform Lipschitz bound and continuity in `t`. -/
private lemma global_lipschitz_solution_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {K : ℝ≥0}
    (hF : ∀ t, LipschitzWith K (F t)) (hFc : ∀ z, Continuous (fun t => F t z))
    (z : E) : ∃ y : ℝ → E, y 0 = z ∧ ∀ t, HasDerivAt y (F t (y t)) t :=
  (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz F 0 z K
    (continuous_prod_of_continuous_lipschitzWith' (Function.uncurry F) K hF hFc) hF).exists

/-- The forward-time restriction of `global_lipschitz_solution_all`. -/
private lemma global_lipschitz_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {K : ℝ≥0}
    (hF : ∀ t, LipschitzWith K (F t)) (hFc : ∀ z, Continuous (fun t => F t z))
    (z : E) : ∃ y : ℝ → E, y 0 = z ∧ ∀ t ≥ 0, HasDerivAt y (F t (y t)) t := by
  obtain ⟨y, hy0, hy⟩ := global_lipschitz_solution_all hF hFc z
  exact ⟨y, hy0, fun t _ => hy t⟩

private lemma variable_linear_lipschitz {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) :
    ∀ t, LipschitzWith ⟨1 + |c| + Q, by positivity⟩ (linearDuffing (q t) c) := by
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm]
  change ‖linearDuffing (q t) c z - linearDuffing (q t) c w‖ ≤ (1 + |c| + Q) * ‖z - w‖
  rw [← map_sub]
  generalize z - w = v
  rw [linearDuffing_apply, Prod.norm_mk]
  apply max_le
  · have H := norm_snd_le v
    have H' := norm_nonneg v
    have Hc := abs_nonneg c
    nlinarith only [H, H', Hc, hQ]
  · calc
      ‖-q t * v.1 - c * v.2‖ ≤ ‖-q t * v.1‖ + ‖c * v.2‖ := norm_sub_le _ _
      _ = |q t| * ‖v.1‖ + |c| * ‖v.2‖ := by simp [norm_mul]
      _ ≤ Q * ‖v‖ + |c| * ‖v‖ := by
        exact add_le_add (mul_le_mul (hq t) (norm_fst_le v) (norm_nonneg _) hQ)
          (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))
      _ ≤ (1 + |c| + Q) * ‖v‖ := by nlinarith only [norm_nonneg v]

private noncomputable def variableLinearSolution {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q)
    (z : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  Classical.choose (global_lipschitz_solution_all (variable_linear_lipschitz hQ hq)
    (fun z => by change Continuous (fun t => (z.2, -q t * z.1 - c * z.2)); fun_prop) z)

private lemma variableLinearSolution_spec {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q) (z : ℝ × ℝ) :
    variableLinearSolution (c := c) hQ hq hqc z 0 = z ∧
    ∀ t, HasDerivAt (variableLinearSolution (c := c) hQ hq hqc z)
      (linearDuffing (q t) c (variableLinearSolution (c := c) hQ hq hqc z t)) t :=
  Classical.choose_spec (global_lipschitz_solution_all (variable_linear_lipschitz hQ hq)
    (fun z => by change Continuous (fun t => (z.2, -q t * z.1 - c * z.2)); fun_prop) z)

private lemma variable_linear_unique {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) {u v : ℝ → ℝ × ℝ} {s : ℝ}
    (hu : ∀ t, HasDerivAt u (linearDuffing (q t) c (u t)) t)
    (hv : ∀ t, HasDerivAt v (linearDuffing (q t) c (v t)) t)
    (he : u s = v s) : u = v :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun t => (variable_linear_lipschitz hQ hq t).lipschitzOnWith)
    (fun t => ⟨hu t, mem_univ _⟩) (fun t => ⟨hv t, mem_univ _⟩) he

private lemma variable_linear_scalar {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q)
    {y : ℝ → ℝ × ℝ} (hy : ∀ t, HasDerivAt y (linearDuffing (q t) c (y t)) t) :
    ContDiff ℝ 2 (fun t => (y t).1) ∧
    deriv (fun t => (y t).1) = (fun t => (y t).2) ∧
    ∀ t, deriv (deriv (fun t => (y t).1)) t +
      c * deriv (fun t => (y t).1) t + q t * (y t).1 = 0 := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  have hd (t : ℝ) : HasDerivAt (fun t => (y t).1) (y t).2 t := pair_deriv_fst (hy t)
  have hdd (t : ℝ) : HasDerivAt (fun t => (y t).2) (-q t * (y t).1 - c * (y t).2) t :=
    pair_deriv_snd (hy t)
  have hde : deriv (fun t => (y t).1) = fun t => (y t).2 := funext (fun t => (hd t).deriv)
  refine ⟨?_, hde, ?_⟩
  · change ContDiff ℝ (1 + 1) _
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hde]
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hdd t).differentiableAt, ?_⟩
    have he : deriv (fun t => (y t).2) = fun t => -q t * (y t).1 - c * (y t).2 :=
      funext (fun t => (hdd t).deriv)
    rw [he]
    exact (hqc.neg.mul hc.fst).sub (hc.snd.const_mul _)
  · intro t
    rw [hde, (hdd t).deriv]
    ring

/-- The companion matrix `!![0, 1; -q t, -c]` of `x'' + c x' + q x = 0`. -/
private def companion (c : ℝ) (q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -q t, -c]

private lemma companion_continuous {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) :
    Continuous (companion c q) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact hqc.neg
  · exact continuous_const

/-- The principal fundamental matrix of `companion c q` at `t₀ = 0`, from the canonical
`fundamental_matrix_linear_system`. -/
private noncomputable def principalMatrix {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) :
    ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  Classical.choose (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
    (companion c q) 0 (companion_continuous hqc))

private lemma principalMatrix_spec {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) :
    principalMatrix (c := c) hqc 0 = 1 ∧
      ∀ t, HasDerivAt (principalMatrix (c := c) hqc)
        (companion c q t * principalMatrix (c := c) hqc t) t :=
  have h := Classical.choose_spec
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      (companion c q) 0 (companion_continuous hqc))
  ⟨h.1, h.2.1⟩

/-- Column `j` of the principal matrix, as a point of the phase plane `ℝ × ℝ`. -/
private noncomputable def principalColumn {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) (j : Fin 2)
    (t : ℝ) : ℝ × ℝ :=
  (principalMatrix (c := c) hqc t 0 j, principalMatrix (c := c) hqc t 1 j)

private lemma principalColumn_zero {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) (j : Fin 2) :
    principalColumn (c := c) hqc j 0 = ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j) := by
  simp [principalColumn, (principalMatrix_spec (c := c) hqc).1]

private lemma principalColumn_hasDerivAt {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) (j : Fin 2)
    (t : ℝ) : HasDerivAt (principalColumn (c := c) hqc j)
      (linearDuffing (q t) c (principalColumn (c := c) hqc j t)) t := by
  have hΦ := (principalMatrix_spec (c := c) hqc).2 t
  have h₀ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦ 0) j
  have h₁ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦ 1) j
  refine (h₀.prodMk h₁).congr_deriv ?_
  ext
  · simp [companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply, principalColumn]
  · simp [companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply, principalColumn]
    ring

/-- The principal solution operator of `x'' + c x' + q x = 0` on the phase plane: its columns are
those of the canonical principal fundamental matrix (`principalMatrix`). -/
private noncomputable def fundamental {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (_hQ : 0 ≤ Q) (_hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q) (t : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (principalColumn (c := c) hqc 0 t) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (principalColumn (c := c) hqc 1 t)

private lemma fundamental_apply {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q) (t : ℝ) (z : ℝ × ℝ) :
    fundamental (c := c) hQ hq hqc t z =
      variableLinearSolution (c := c) hQ hq hqc z t := by
  have hd (t : ℝ) : HasDerivAt (fun t => fundamental (c := c) hQ hq hqc t z)
      (linearDuffing (q t) c (fundamental (c := c) hQ hq hqc t z)) t := by
    have H₁ := principalColumn_hasDerivAt (c := c) hqc 0 t
    have H₂ := principalColumn_hasDerivAt (c := c) hqc 1 t
    change HasDerivAt (fun t => z.1 • principalColumn (c := c) hqc 0 t +
      z.2 • principalColumn (c := c) hqc 1 t)
      (linearDuffing (q t) c (z.1 • principalColumn (c := c) hqc 0 t +
      z.2 • principalColumn (c := c) hqc 1 t)) t
    convert! (H₁.const_smul z.1).add (H₂.const_smul z.2) using 1
    simp only [map_add, map_smul]
  have h0 : fundamental (c := c) hQ hq hqc 0 z = z := by
    change z.1 • principalColumn (c := c) hqc 0 0 + z.2 • principalColumn (c := c) hqc 1 0 = z
    rw [principalColumn_zero, principalColumn_zero]
    ext <;> simp
  have He := variable_linear_unique hQ hq hd
    (variableLinearSolution_spec (c := c) hQ hq hqc z).2
    (h0.trans (variableLinearSolution_spec (c := c) hQ hq hqc z).1.symm)
  exact congrFun He t

private lemma fundamental_spec {c : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q) :
    fundamental (c := c) hQ hq hqc 0 = 1 ∧
    ∀ z t, HasDerivAt (fun s => fundamental (c := c) hQ hq hqc s z)
      (linearDuffing (q t) c (fundamental (c := c) hQ hq hqc t z)) t := by
  constructor
  · apply ContinuousLinearMap.ext
    intro z
    rw [fundamental_apply, (variableLinearSolution_spec (c := c) hQ hq hqc z).1,
      one_apply_eq_self]
  · intro z t
    simp_rw [fundamental_apply]
    exact (variableLinearSolution_spec (c := c) hQ hq hqc z).2 t

private lemma fundamental_period {c T : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q)
    (hp : Function.Periodic q T) (t : ℝ) :
    fundamental (c := c) hQ hq hqc (t + T) =
      fundamental (c := c) hQ hq hqc t * fundamental (c := c) hQ hq hqc T := by
  let M := fundamental (c := c) hQ hq hqc
  have HM := fundamental_spec (c := c) hQ hq hqc
  apply ContinuousLinearMap.ext
  intro z
  have Hd (s : ℝ) : HasDerivAt (fun t => M (t + T) z)
      (linearDuffing (q s) c (M (s + T) z)) s := by
    simpa only [Function.comp_def, id_eq, one_smul, hp s] using
      (HM.2 z (s + T)).scomp s ((hasDerivAt_id s).add_const T)
  have He := variable_linear_unique hQ hq Hd (HM.2 (M T z))
    (s := 0) (by simp only [zero_add, M, HM.1, one_apply_eq_self])
  exact congrFun He t

private lemma fundamental_nat_period {c T : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ t, |q t| ≤ Q) (hqc : Continuous q)
    (hp : Function.Periodic q T) (n : ℕ) :
    fundamental (c := c) hQ hq hqc (n * T) =
      fundamental (c := c) hQ hq hqc T ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, (fundamental_spec hQ hq hqc).1]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, fundamental_period hQ hq hqc hp, ih, pow_succ]

/-- Abel's formula for `x'' + c x' + q x = 0`: the Wronskian of the principal solutions is
`exp (-c t)`. This is the canonical Liouville formula `fundamental_matrix_liouville_det` for the
companion matrix `!![0, 1; -q t, -c]`, whose trace is `-c`. -/
private lemma wronskian_formula {c : ℝ} {q : ℝ → ℝ} (hqc : Continuous q) {u v : ℝ → ℝ × ℝ}
    (hu : ∀ t, HasDerivAt u (linearDuffing (q t) c (u t)) t)
    (hv : ∀ t, HasDerivAt v (linearDuffing (q t) c (v t)) t)
    (hu0 : u 0 = (1, 0)) (hv0 : v 0 = (0, 1)) (t : ℝ) :
    (u t).1 * (v t).2 - (v t).1 * (u t).2 = Real.exp (-c * t) := by
  let A := companion c q
  have hA : Continuous A := companion_continuous hqc
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s => !![(u s).1, (v s).1; (u s).2, (v s).2]
  have hΦ0 : Φ 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ, hu0, hv0]
  have hΦ (s : ℝ) : HasDerivAt Φ (A s * Φ s) s := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [Φ, A, companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply] using
        pair_deriv_fst (hu s)
    · simpa [Φ, A, companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply] using
        pair_deriv_fst (hv s)
    · refine (pair_deriv_snd (hu s)).congr_deriv ?_
      simp [A, Φ, companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply]
      ring
    · refine (pair_deriv_snd (hv s)).congr_deriv ?_
      simp [A, Φ, companion, Matrix.mul_apply, Fin.sum_univ_two, linearDuffing_apply]
      ring
  have H := MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_liouville_det
    A 0 hA Φ hΦ0 hΦ t
  have htr : ∫ s in (0 : ℝ)..t, (A s).trace = -c * t := by
    simp [A, companion, Matrix.trace_fin_two, mul_comm]
  rw [hΦ0, Matrix.det_one, one_mul, htr] at H
  simpa [Φ, Matrix.det_fin_two_of, mul_comm] using H

private lemma positive_periodic_linear_zero {a c T : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hq : ∀ t, 0 < q t ∧ q t ≤ a)
    (hx : ContDiff ℝ 2 x) (hp : Function.Periodic x T)
    (ho : ∀ t, deriv (deriv x) t + c * deriv x t + q t * x t = 0) :
    ∀ t, x t = 0 := by
  rcases periodic_homogeneous_order hT hab (fun t => (hq t).2) hx hp ho with H | H | H
  · exact H
  · obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).2
    have hm : IsLocalMin x s := Filter.Eventually.of_forall hs
    have hd := hm.deriv_eq_zero
    have hdd := local_min_second_nonneg hm hx.continuous.continuousAt
    have ho' := ho s
    rw [hd, mul_zero, add_zero] at ho'
    have hp' := mul_pos (hq s).1 (H s)
    exfalso
    linarith only [hdd, ho', hp']
  · obtain ⟨s, hs⟩ := (periodic_extrema hp hT.ne' hx.continuous).1
    have hm : IsLocalMax x s := Filter.Eventually.of_forall hs
    have hd := hm.deriv_eq_zero
    have hdd := local_max_second_nonpos hm hx.continuous.continuousAt
    have ho' := ho s
    rw [hd, mul_zero, add_zero] at ho'
    have hp' := mul_neg_of_pos_of_neg (hq s).1 (H s)
    exfalso
    linarith only [hdd, ho', hp']

private lemma weighted_linear_equation {c μ : ℝ} {q x : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (ho : ∀ t, deriv (deriv x) t + c * deriv x t + q t * x t = 0) :
    ∀ t, deriv (deriv (fun t => Real.exp (-μ * t) * x t)) t +
      (c + 2 * μ) * deriv (fun t => Real.exp (-μ * t) * x t) t +
      (q t + μ ^ 2 + c * μ) * (Real.exp (-μ * t) * x t) = 0 := by
  let e : ℝ → ℝ := fun t => Real.exp (-μ * t)
  have he (t : ℝ) : HasDerivAt e (-μ * e t) t := by
    convert ((hasDerivAt_id t).const_mul (-μ)).exp using 1 <;> simp only [id_eq, mul_one] <;> ring
  have hd : deriv (fun t => e t * x t) = fun t => (-μ * e t) * x t + e t * deriv x t :=
    funext (fun t => ((he t).mul (hx.differentiable (by simp) t).hasDerivAt).deriv)
  intro t
  change deriv (deriv (fun t => e t * x t)) t +
    (c + 2 * μ) * deriv (fun t => e t * x t) t +
    (q t + μ ^ 2 + c * μ) * (e t * x t) = 0
  rw [hd]
  have H := (((he t).const_mul (-μ)).mul (hx.differentiable (by simp) t).hasDerivAt).add
    ((he t).mul (hx.differentiable_deriv_two t).hasDerivAt)
  change HasDerivAt (fun s => (-μ * e s) * x s + e s * deriv x s) _ t at H
  rw [H.deriv]
  have H' := congrArg (fun z : ℝ => e t * z) (ho t)
  nlinarith only [H']

private lemma positive_multiplier_small {a c T μ : ℝ} {q x : ℝ → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hμ : 0 ≤ μ)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hq : ∀ t, 0 < q t ∧ q t ≤ a)
    (hx : ContDiff ℝ 2 x)
    (hp : ∀ t, x (t + T) = Real.exp (μ * T) * x t)
    (ho : ∀ t, deriv (deriv x) t + c * deriv x t + q t * x t = 0) : ∀ t, x t = 0 := by
  let p : ℝ → ℝ := fun t => Real.exp (-μ * t) * x t
  have hpc : ContDiff ℝ 2 p := by dsimp [p]; exact ((contDiff_const.mul contDiff_id).exp).mul hx
  have hpp : Function.Periodic p T := by
    intro t
    dsimp [p]
    rw [hp t, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hqb (t : ℝ) : 0 < q t + μ ^ 2 + c * μ ∧ q t + μ ^ 2 + c * μ ≤ a + μ ^ 2 + c * μ :=
    ⟨by nlinarith [(hq t).1, mul_nonneg hc.le hμ, sq_nonneg μ], by linarith [(hq t).2]⟩
  have hab' : a + μ ^ 2 + c * μ < (Real.pi / T) ^ 2 + (c + 2 * μ) ^ 2 / 4 := by nlinarith only [hab]
  have H := positive_periodic_linear_zero hT hab' hqb hpc hpp (weighted_linear_equation hx ho)
  intro t
  exact (mul_eq_zero.mp (H t)).resolve_left (Real.exp_ne_zero _)

private lemma two_zeros_impossible {a c T s : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hT : 0 < T) (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hQ : 0 ≤ Q) (hqB : ∀ t, |q t| ≤ Q) (hqc : Continuous q) (hqa : ∀ t, q t ≤ a)
    {y : ℝ → ℝ × ℝ} (hy : ∀ t, HasDerivAt y (linearDuffing (q t) c (y t)) t)
    (hz : (y s).1 = 0) (hz' : (y (s + T)).1 = 0) : y = fun _ => 0 := by
  obtain ⟨hx, hd, ho⟩ := variable_linear_scalar hqc hy
  have h₁ := short_interval_nonpos hT hab (lt_add_of_pos_right s hT) (by linarith : s + T - s ≤ T)
    hqa hx (fun t _ => (ho t).symm.le) hz.le hz'.le
  have hdn : deriv (fun t => -(y t).1) = fun t => -deriv (fun t => (y t).1) t :=
    funext (fun _ => deriv.fun_neg)
  have h₂ := short_interval_nonpos hT hab (lt_add_of_pos_right s hT) (by linarith : s + T - s ≤ T)
    hqa hx.neg (fun t _ => by rw [hdn, deriv.fun_neg]; nlinarith only [ho t])
    (by simp [hz]) (by simp [hz'])
  let r := s + T / 2
  have hr : r ∈ Ioo s (s + T) := by dsimp [r]; constructor <;> linarith
  have he : (fun t => (y t).1) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht
    exact le_antisymm (h₁ t ht) (neg_nonpos.mp (h₂ t ht))
  have hy0 : y r = 0 := by
    apply Prod.ext
    · exact he.eq_of_nhds
    · have H := he.deriv_eq
      rw [hd, deriv_const] at H
      exact H
  apply variable_linear_unique hQ hqB hy (fun t => by simpa using hasDerivAt_const t (0 : ℝ × ℝ)) hy0

private lemma real_monodromy_eigen_small {a c T lam : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hQ : 0 ≤ Q) (hqB : ∀ t, |q t| ≤ Q) (hqc : Continuous q)
    (hqp : Function.Periodic q T) (hq : ∀ t, 0 < q t ∧ q t ≤ a)
    {z : ℝ × ℝ} (hz : z ≠ 0)
    (he : fundamental (c := c) hQ hqB hqc T z = lam • z) : |lam| < 1 := by
  let M := fundamental (c := c) hQ hqB hqc
  let y : ℝ → ℝ × ℝ := fun t => M t z
  have HM := fundamental_spec (c := c) hQ hqB hqc
  have hy (t : ℝ) : HasDerivAt y (linearDuffing (q t) c (y t)) t := HM.2 z t
  have hp (t : ℝ) : y (t + T) = lam • y t := by
    dsimp [y, M]
    rw [fundamental_period hQ hqB hqc hqp, mul_apply_eq_comp, he, map_smul]
  have hy0 : y 0 = z := by dsimp [y, M]; rw [HM.1, one_apply_eq_self]
  obtain ⟨hx, hd, ho⟩ := variable_linear_scalar hqc hy
  by_contra hn
  have hl : 1 ≤ |lam| := le_of_not_gt hn
  rcases le_total 0 lam with hlm | hlm
  · have hlm1 : 1 ≤ lam := by simpa only [abs_of_nonneg hlm] using hl
    have hlm0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlm1
    let μ := Real.log lam / T
    have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hlm1) hT.le
    have hexp : Real.exp (μ * T) = lam := by
      dsimp [μ]
      rw [div_mul_cancel₀ _ hT.ne', Real.exp_log hlm0]
    have H := positive_multiplier_small hT hc hμ hab hq hx
      (fun t => by rw [hp t, Prod.smul_fst, smul_eq_mul, hexp]) ho
    have Hf : (fun t => (y t).1) = fun _ => 0 := funext H
    have hzd : (y 0).2 = 0 := by
      have Hd := congrFun hd 0
      rw [Hf, deriv_const] at Hd
      exact Hd.symm
    apply hz
    rw [← hy0]
    exact Prod.ext (H 0) hzd
  · have hlmn : lam < 0 := by rw [abs_of_nonpos hlm] at hl; linarith
    have hz0 : ∃ s, (y s).1 = 0 := by
      by_cases H : (y 0).1 = 0
      · exact ⟨0, H⟩
      have hT' : (y T).1 = lam * (y 0).1 := by
        have H' := congrArg Prod.fst (hp 0)
        simpa only [zero_add, Prod.smul_fst, smul_eq_mul] using H'
      rcases lt_or_gt_of_ne H with hs | hs
      · obtain ⟨s, _, h⟩ := intermediate_value_Icc hT.le hx.continuous.continuousOn
          ⟨hs.le, by rw [hT']; exact (mul_pos_of_neg_of_neg hlmn hs).le⟩
        exact ⟨s, h⟩
      · obtain ⟨s, _, h⟩ := intermediate_value_Icc' hT.le hx.continuous.continuousOn
          ⟨by rw [hT']; exact (mul_neg_of_neg_of_pos hlmn hs).le, hs.le⟩
        exact ⟨s, h⟩
    obtain ⟨s, hs⟩ := hz0
    have hs' : (y (s + T)).1 = 0 := by rw [hp s, Prod.smul_fst, smul_eq_mul, hs, mul_zero]
    have H := two_zeros_impossible hT hab hQ hqB hqc (fun t => (hq t).2) hy hs hs'
    apply hz
    rw [← hy0, H]

private noncomputable def pairMatrix (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(A (1, 0)).1, (A (0, 1)).1; (A (1, 0)).2, (A (0, 1)).2]

private lemma pair_linear_apply (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z : ℝ × ℝ) :
    A z = ((A (1, 0)).1 * z.1 + (A (0, 1)).1 * z.2,
      (A (1, 0)).2 * z.1 + (A (0, 1)).2 * z.2) := by
  have he : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  ext <;> simp [mul_comm]

private lemma pairMatrix_mul (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    pairMatrix (A * B) = pairMatrix A * pairMatrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pairMatrix, mul_apply_eq_comp, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals conv_lhs => rw [pair_linear_apply A]

private lemma pairMatrix_one : pairMatrix (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairMatrix]

private lemma pairMatrix_pow (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (n : ℕ) :
    pairMatrix (A ^ n) = pairMatrix A ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pairMatrix_one]
  | succ n ih => rw [pow_succ, pairMatrix_mul, ih, pow_succ]

private lemma vector_pair_norm (z : ℝ × ℝ) : ‖![(z.1 : ℂ), (z.2 : ℂ)]‖ = ‖z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro i
    fin_cases i
    · change ‖(z.1 : ℂ)‖ ≤ ‖z‖
      simpa only [Complex.norm_real] using norm_fst_le z
    · change ‖(z.2 : ℂ)‖ ≤ ‖z‖
      simpa only [Complex.norm_real] using norm_snd_le z
  · apply max_le
    · simpa only [Matrix.cons_val_zero, Complex.norm_real] using
        norm_le_pi_norm (![(z.1 : ℂ), (z.2 : ℂ)]) 0
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.norm_real] using
        norm_le_pi_norm (![(z.1 : ℂ), (z.2 : ℂ)]) 1

private lemma pairMatrix_norm_bound (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    ‖A‖ ≤ ‖(pairMatrix A).map (algebraMap ℝ ℂ)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  let v : Fin 2 → ℂ := ![(z.1 : ℂ), (z.2 : ℂ)]
  have hv : ‖v‖ = ‖z‖ := vector_pair_norm z
  have hm : ((pairMatrix A).map (algebraMap ℝ ℂ)) *ᵥ v = ![((A z).1 : ℂ), ((A z).2 : ℂ)] := by
    rw [pair_linear_apply A z]
    ext i
    fin_cases i <;> simp [pairMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have H := Matrix.linfty_opNorm_mulVec ((pairMatrix A).map (algebraMap ℝ ℂ)) v
  rw [hm, hv, vector_pair_norm] at H
  exact H

private lemma pair_real_root_eigen {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {lam : ℝ}
    (h : lam ^ 2 - ((A (1, 0)).1 + (A (0, 1)).2) * lam +
      ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) = 0) :
    ∃ z : ℝ × ℝ, z ≠ 0 ∧ A z = lam • z := by
  by_cases hq : (A (0, 1)).1 = 0
  · by_cases hs : lam = (A (0, 1)).2
    · refine ⟨(0, 1), by simp, ?_⟩
      rw [pair_linear_apply]
      ext <;> simp [hq, hs]
    · have hp : lam = (A (1, 0)).1 := by
        rw [hq, zero_mul, sub_zero] at h
        have H : (lam - (A (1, 0)).1) * (lam - (A (0, 1)).2) = 0 := by nlinarith only [h]
        exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hs))
      refine ⟨(lam - (A (0, 1)).2, (A (1, 0)).2), ?_, ?_⟩
      · intro H
        have H' := congrArg Prod.fst H
        exact hs (sub_eq_zero.mp H')
      · rw [pair_linear_apply]
        ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> (try rw [hq, hp]) <;> ring
  · refine ⟨((A (0, 1)).1, lam - (A (1, 0)).1), ?_, ?_⟩
    · intro H
      exact hq (congrArg Prod.fst H)
    · rw [pair_linear_apply]
      ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> nlinarith only [h]

private lemma complex_quadratic_roots_small {p d : ℝ}
    (hd : d < 1) (hr : ∀ r : ℝ, r ^ 2 - p * r + d = 0 → |r| < 1)
    {z : ℂ} (hz : z ^ 2 - (p : ℂ) * z + (d : ℂ) = 0) : ‖z‖ < 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [pow_two, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
  by_cases hi : z.im = 0
  · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    apply hr
    nlinarith only [hre, hi]
  · have hp : p = 2 * z.re := by
      have H : z.im * (2 * z.re - p) = 0 := by nlinarith only [him]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hi)).symm
    have hn : ‖z‖ ^ 2 = d := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply]
      rw [hp] at hre
      nlinarith only [hre]
    nlinarith [norm_nonneg z]

private lemma spectral_power_small {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] (M : A)
    (hM : ∀ z ∈ spectrum ℂ M, ‖z‖ < 1) : ∃ n : ℕ, 0 < n ∧ ‖M ^ n‖ < 1 := by
  have hr : spectralRadius ℂ M < (1 : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt M (r := 1) (fun z hz => by
      have h : ENNReal.ofReal ‖z‖ < ENNReal.ofReal 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (hM z hz)
      simpa only [ofReal_norm, ENNReal.ofReal_one, ENNReal.coe_one] using h)
  have H := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M).eventually (gt_mem_nhds hr)
  obtain ⟨n, hn, hN⟩ := (H.and (eventually_gt_atTop (0 : ℕ))).exists
  refine ⟨n, hN, ?_⟩
  have hn' : ‖M ^ n‖ ^ (1 / (n : ℝ)) < 1 := by
    exact (ENNReal.ofReal_lt_one).mp hn
  exact (Real.rpow_lt_one_iff' (norm_nonneg _) (by positivity)).mp hn'

private lemma fundamental_contracting_power {a c T : ℝ} {q : ℝ → ℝ} {Q : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hQ : 0 ≤ Q) (hqB : ∀ t, |q t| ≤ Q) (hqc : Continuous q)
    (hqp : Function.Periodic q T) (hq : ∀ t, 0 < q t ∧ q t ≤ a) :
    ∃ n : ℕ, 0 < n ∧ ‖fundamental (c := c) hQ hqB hqc T ^ n‖ < 1 := by
  let A := fundamental (c := c) hQ hqB hqc T
  let M := (pairMatrix A).map (algebraMap ℝ ℂ)
  have Hspec := fundamental_spec (c := c) hQ hqB hqc
  have hdet : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 = Real.exp (-c * T) :=
    wronskian_formula hqc (Hspec.2 (1, 0)) (Hspec.2 (0, 1))
      (by rw [Hspec.1, one_apply_eq_self]) (by rw [Hspec.1, one_apply_eq_self]) T
  have hs (z : ℂ) (hz : z ∈ spectrum ℂ M) : ‖z‖ < 1 := by
    have H := (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
    rw [Matrix.charpoly_fin_two] at H
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at H
    have ht : M.trace = (((A (1, 0)).1 + (A (0, 1)).2 : ℝ) : ℂ) := by
      simp [M, pairMatrix, Matrix.trace, Fin.sum_univ_two]
    have hdm : M.det = (Real.exp (-c * T) : ℂ) := by
      simp only [M, Matrix.det_fin_two, Matrix.map_apply, pairMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (↑(A (1, 0)).1 : ℂ) * ↑(A (0, 1)).2 - ↑(A (0, 1)).1 * ↑(A (1, 0)).2 = _
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) hdet
    rw [ht, hdm] at H
    apply complex_quadratic_roots_small (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hT))
      (fun r hr => ?_) H
    have Hr : r ^ 2 - ((A (1, 0)).1 + (A (0, 1)).2) * r +
        ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) = 0 := by
      rw [hdet]
      exact hr
    obtain ⟨v, hv, hv'⟩ := pair_real_root_eigen Hr
    exact real_monodromy_eigen_small hT hc hab hQ hqB hqc hqp hq hv hv'
  obtain ⟨n, hn, hMn⟩ := spectral_power_small M hs
  refine ⟨n, hn, lt_of_le_of_lt (pairMatrix_norm_bound (A ^ n)) ?_⟩
  rw [pairMatrix_pow, Matrix.map_pow]
  exact hMn

private noncomputable def unitClip (s : ℝ) : ℝ := max (-1) (min 1 s)

private lemma unitClip_bounds (s : ℝ) : |unitClip s| ≤ 1 ∧ |unitClip s| ≤ |s| := by
  have h1 : -1 ≤ unitClip s := le_max_left _ _
  have h2 : unitClip s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  refine ⟨abs_le.mpr ⟨by linarith, h2⟩, ?_⟩
  by_cases hl : s < -1
  · have he : unitClip s = -1 := by simp [unitClip, hl.le, (show s ≤ 1 by linarith)]
    rw [he, abs_neg, abs_one, abs_of_neg (by linarith)]
    linarith
  · by_cases hr : 1 < s
    · have he : unitClip s = 1 := by simp [unitClip, hr.le]
      rw [he, abs_one, abs_of_pos (by linarith)]
      linarith
    · have he : unitClip s = s := by simp [unitClip, le_of_not_gt hl, le_of_not_gt hr]
      rw [he]

private lemma unitClip_eq {s : ℝ} (hs : |s| ≤ 1) : unitClip s = s := by
  simp [unitClip, (abs_le.mp hs).1, (abs_le.mp hs).2]

private lemma unitClip_lipschitz : LipschitzWith 1 unitClip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

private noncomputable def perturbationField (a c : ℝ) (x : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  linearDuffing (a - 3 * x t ^ 2) c z +
    (0, 3 * x t * unitClip z.1 ^ 2 + unitClip z.1 ^ 3)

private lemma perturbation_remainder_bound {a c B : ℝ} {x : ℝ → ℝ}
    (hB : 0 ≤ B) (hx : ∀ t, |x t| ≤ B) (t : ℝ) (z : ℝ × ℝ) :
    ‖perturbationField a c x t z - linearDuffing (a - 3 * x t ^ 2) c z‖ ≤
      (3 * B + 1) * ‖z‖ ^ 2 := by
  have hp := unitClip_bounds z.1
  have hz : |unitClip z.1| ≤ ‖z‖ := hp.2.trans (norm_fst_le z)
  have hn : 0 ≤ ‖z‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ (abs_nonneg (unitClip z.1)) hz 2
  have hcube : |unitClip z.1| ^ 3 ≤ |unitClip z.1| ^ 2 := by
    have H := mul_le_mul_of_nonneg_left hp.1 (sq_nonneg |unitClip z.1|)
    nlinarith only [H]
  change ‖(linearDuffing _ _ z + _) - linearDuffing _ _ z‖ ≤ _
  rw [add_sub_cancel_left, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  calc
    ‖3 * x t * unitClip z.1 ^ 2 + unitClip z.1 ^ 3‖ ≤
        3 * |x t| * |unitClip z.1| ^ 2 + |unitClip z.1| ^ 3 := by
      have H := abs_add_le (3 * x t * unitClip z.1 ^ 2) (unitClip z.1 ^ 3)
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (show (0 : ℝ) < 3 by norm_num)] at H
      exact H
    _ ≤ (3 * B + 1) * ‖z‖ ^ 2 := by
      have H := mul_le_mul_of_nonneg_right (hx t) (sq_nonneg |unitClip z.1|)
      have H' := mul_le_mul_of_nonneg_left hsq hB
      nlinarith only [H, H', hsq, hcube]

private lemma perturbationField_lipschitz {a c B : ℝ} {x : ℝ → ℝ}
    (hB : 0 ≤ B) (hx : ∀ t, |x t| ≤ B) :
    ∃ L : ℝ≥0, ∀ t, LipschitzWith L (perturbationField a c x t) := by
  have hq : ∀ t, |a - 3 * x t ^ 2| ≤ |a| + 3 * B ^ 2 := by
    intro t
    calc
      _ ≤ |a| + |3 * x t ^ 2| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num), abs_pow]
        have H := pow_le_pow_left₀ (abs_nonneg (x t)) (hx t) 2
        linarith only [H]
  let KA : ℝ≥0 := ⟨1 + |c| + (|a| + 3 * B ^ 2), by positivity⟩
  let KN : ℝ≥0 := ⟨6 * B + 3, by positivity⟩
  refine ⟨KA + KN, fun t => ?_⟩
  have hN : LipschitzWith KN (fun z : ℝ × ℝ => ((0 : ℝ), 3 * x t * unitClip z.1 ^ 2 + unitClip z.1 ^ 3)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    let p := unitClip z.1
    let r := unitClip w.1
    have hp := (unitClip_bounds z.1).1
    have hr := (unitClip_bounds w.1).1
    have hpr : |p - r| ≤ dist z w :=
      (unitClip_lipschitz.dist_le_mul z.1 w.1 |>.trans_eq (one_mul _)).trans
        (show dist z.1 w.1 ≤ dist z w from le_max_left _ _)
    change dist ((0 : ℝ), 3 * x t * p ^ 2 + p ^ 3) (0, 3 * x t * r ^ 2 + r ^ 3) ≤
      (6 * B + 3) * dist z w
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have he : 3 * x t * p ^ 2 + p ^ 3 - (3 * x t * r ^ 2 + r ^ 3) =
        (p - r) * (3 * x t * (p + r) + (p ^ 2 + p * r + r ^ 2)) := by ring
    rw [he, abs_mul]
    have hs : |3 * x t * (p + r) + (p ^ 2 + p * r + r ^ 2)| ≤ 6 * B + 3 := by
      have hp' : |p| ≤ 1 := hp
      have hr' : |r| ≤ 1 := hr
      calc
        _ ≤ |3 * x t * (p + r)| + |p ^ 2 + p * r + r ^ 2| := abs_add_le _ _
        _ ≤ 3 * |x t| * (|p| + |r|) + (|p| ^ 2 + |p| * |r| + |r| ^ 2) := by
          apply add_le_add
          · rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
            exact mul_le_mul_of_nonneg_left (abs_add_le p r) (by positivity)
          · have H := (abs_add_le (p ^ 2 + p * r) (r ^ 2)).trans
              (add_le_add (abs_add_le (p ^ 2) (p * r)) le_rfl)
            simpa only [abs_mul, abs_pow] using H
        _ ≤ 6 * B + 3 := by
          have H1 := pow_le_pow_left₀ (abs_nonneg p) hp' 2
          have H2 := pow_le_pow_left₀ (abs_nonneg r) hr' 2
          have H3 := mul_le_mul hp' hr' (abs_nonneg r) (by norm_num : (0 : ℝ) ≤ 1)
          have H4 := mul_le_mul_of_nonneg_left (add_le_add hp' hr') (abs_nonneg (x t))
          have H5 := hx t
          norm_num only [one_pow, one_mul, mul_one] at H1 H2 H3
          nlinarith only [H1, H2, H3, H4, H5]
    calc
      _ ≤ dist z w * (6 * B + 3) := mul_le_mul hpr hs (abs_nonneg _) dist_nonneg
      _ = _ := mul_comm _ _
  have hA : LipschitzWith KA (linearDuffing (a - 3 * x t ^ 2) c) :=
    variable_linear_lipschitz (by positivity) hq t
  exact hA.add hN

private lemma perturbationField_zero (a c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    perturbationField a c x t 0 = 0 := by
  simp [perturbationField, unitClip]

private lemma perturbationField_continuous {a c : ℝ} {x : ℝ → ℝ} (hx : Continuous x) (z : ℝ × ℝ) :
    Continuous (fun t => perturbationField a c x t z) := by
  change Continuous (fun t => (z.2, -(a - 3 * x t ^ 2) * z.1 - c * z.2) +
    (0, 3 * x t * unitClip z.1 ^ 2 + unitClip z.1 ^ 3))
  fun_prop (disch := exact hx)

private lemma nonlinear_block_estimates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {L K : ℝ≥0} {P D : ℝ}
    (hP : 0 < P) (hD : 0 ≤ D) (hF : ∀ t, LipschitzWith L (F t)) (hF0 : ∀ t, F t 0 = 0)
    (A M : ℝ → E →L[ℝ] E) (hA : ∀ t, LipschitzWith K (A t))
    (hM0 : M 0 = 1) (hM : ∀ z t, HasDerivAt (fun t => M t z) (A t (M t z)) t)
    (hR : ∀ t z, ‖F t z - A t z‖ ≤ D * ‖z‖ ^ 2)
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 P, HasDerivAt w (F t (w t)) t) :
    (∀ t ∈ Icc 0 P, ‖w t‖ ≤ Real.exp (L * P) * ‖w 0‖) ∧
      ‖w P‖ ≤ ‖M P‖ * ‖w 0‖ +
        (D * Real.exp (L * P) ^ 2 / ((K : ℝ) + 1) * (Real.exp (((K : ℝ) + 1) * P) - 1)) * ‖w 0‖ ^ 2 := by
  have hnorm (t : ℝ) (z : E) : ‖F t z‖ ≤ L * ‖z‖ := by
    simpa only [hF0 t, dist_zero_right] using (hF t).dist_le_mul z 0
  have hb (t : ℝ) (ht : t ∈ Icc 0 P) : ‖w t‖ ≤ Real.exp (L * P) * ‖w 0‖ := by
    have H := norm_le_gronwallBound_of_norm_deriv_right_le (K := (L : ℝ)) (ε := 0)
      (HasDerivAt.continuousOn hw)
      (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (le_rfl : ‖w 0‖ ≤ ‖w 0‖) (fun t _ => by simpa using hnorm t (w t)) t ht
    rw [gronwallBound_ε0, sub_zero] at H
    calc
      _ ≤ ‖w 0‖ * Real.exp (L * t) := H
      _ ≤ ‖w 0‖ * Real.exp (L * P) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨hb, ?_⟩
  let R := D * Real.exp (L * P) ^ 2 * ‖w 0‖ ^ 2
  have hr (t : ℝ) (ht : t ∈ Ico 0 P) : dist (F t (w t)) (A t (w t)) ≤ R := by
    rw [dist_eq_norm]
    apply (hR t (w t)).trans
    have H := pow_le_pow_left₀ (norm_nonneg _) (hb t (Ico_subset_Icc_self ht)) 2
    have H' := mul_le_mul_of_nonneg_left H hD
    simpa only [mul_pow, mul_assoc, R] using H'
  have hM0w : M 0 (w 0) = w 0 := by rw [hM0, one_apply_eq_self]
  have hk : ∀ t, LipschitzWith (K + 1) (A t) := fun t => (hA t).weaken (by simp)
  have H := dist_le_of_approx_trajectories_ODE hk (HasDerivAt.continuousOn hw)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hr
    (HasDerivAt.continuousOn (fun t _ => hM (w 0) t))
    (fun t _ => (hM (w 0) t).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _))
    (by rw [hM0w, dist_self] : dist (w 0) (M 0 (w 0)) ≤ 0)
    P ⟨hP.le, le_rfl⟩
  rw [add_zero, gronwallBound_of_K_ne_0 (by positivity : ((K + 1 : ℝ≥0) : ℝ) ≠ 0)] at H
  simp only [zero_mul, zero_add, sub_zero] at H
  have HK : ((K + 1 : ℝ≥0) : ℝ) = (K : ℝ) + 1 := rfl
  rw [HK] at H
  have H' := norm_le_norm_add_const_of_dist_le H
  have HM := (M P).le_opNorm (w 0)
  dsimp [R] at H H'
  calc
    _ ≤ ‖(M P) (w 0)‖ + D * Real.exp (L * P) ^ 2 * ‖w 0‖ ^ 2 /
      ((K : ℝ) + 1) * (Real.exp (((K : ℝ) + 1) * P) - 1) := H'
    _ ≤ ‖M P‖ * ‖w 0‖ + D * Real.exp (L * P) ^ 2 * ‖w 0‖ ^ 2 /
      ((K : ℝ) + 1) * (Real.exp (((K : ℝ) + 1) * P) - 1) := add_le_add HM le_rfl
    _ = _ := by ring

private lemma periodic_nonlinear_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {L K : ℝ≥0} {P D : ℝ}
    (hP : 0 < P) (hD : 0 ≤ D) (hF : ∀ t, LipschitzWith L (F t)) (hF0 : ∀ t, F t 0 = 0)
    (hper : Function.Periodic F P)
    (A M : ℝ → E →L[ℝ] E) (hA : ∀ t, LipschitzWith K (A t))
    (hM0 : M 0 = 1) (hM : ∀ z t, HasDerivAt (fun t => M t z) (A t (M t z)) t)
    (hR : ∀ t z, ‖F t z - A t z‖ ≤ D * ‖z‖ ^ 2) (hMP : ‖M P‖ < 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ w : ℝ → E, (∀ t ≥ 0, HasDerivAt w (F t (w t)) t) → ‖w 0‖ < r →
        (∀ t ≥ 0, ‖w t‖ ≤ C * ‖w 0‖) ∧ Tendsto w atTop (𝓝 0) := by
  let C := Real.exp (L * P)
  let B := D * C ^ 2 / ((K : ℝ) + 1) * (Real.exp (((K : ℝ) + 1) * P) - 1)
  have hC : 0 < C := Real.exp_pos _
  have hB : 0 ≤ B := by
    have H : 1 ≤ Real.exp (((K : ℝ) + 1) * P) := Real.one_le_exp_iff.mpr (by positivity)
    dsimp [B]
    positivity
  let θ := (1 + ‖M P‖) / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  let r := (1 - ‖M P‖) / (2 * (B + 1))
  have hr : 0 < r := div_pos (sub_pos.mpr hMP) (by positivity)
  have hBr : ‖M P‖ + B * r ≤ θ := by
    have H := (div_mul_cancel₀ (1 - ‖M P‖) (show 2 * (B + 1) ≠ 0 by positivity))
    change r * (2 * (B + 1)) = 1 - ‖M P‖ at H
    dsimp [θ]
    nlinarith only [H, hr.le]
  refine ⟨r, C, hr, hC, fun w hw hw0 => ?_⟩
  have hshift (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 P) :
      HasDerivAt (fun s => w (s + n * P)) (F t (w (t + n * P))) t := by
    have hper' : F (t + n * P) = F t := hper.nat_mul n t
    have H := (hw (t + n * P) (add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg n) hP.le))).scomp t
      ((hasDerivAt_id t).add_const (n * P))
    simpa only [Function.comp_def, id_eq, one_smul, hper'] using H
  have hb (n : ℕ) := nonlinear_block_estimates hP hD hF hF0 A M hA hM0 hM hR (hshift n)
  have hend (n : ℕ) : ‖w ((n + 1 : ℕ) * P)‖ ≤ ‖M P‖ * ‖w (n * P)‖ + B * ‖w (n * P)‖ ^ 2 := by
    have H := (hb n).2
    have he : ((n + 1 : ℕ) : ℝ) * P = P + n * P := by push_cast; ring
    rw [he]
    simpa only [zero_add, B, C] using H
  have hsample (n : ℕ) : ‖w (n * P)‖ ≤ θ ^ n * ‖w 0‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : θ ^ n ≤ 1 := pow_le_one₀ hθ hθ1.le
      have hn : ‖w (n * P)‖ ≤ r :=
        (ih.trans (by nlinarith only [hpow, norm_nonneg (w 0)])).trans hw0.le
      calc
        _ ≤ ‖M P‖ * ‖w (n * P)‖ + B * ‖w (n * P)‖ ^ 2 := hend n
        _ ≤ θ * ‖w (n * P)‖ := by
          have H1 := mul_le_mul_of_nonneg_left hn hB
          have H1' : ‖M P‖ + B * ‖w (n * P)‖ ≤ θ := by linarith only [H1, hBr]
          have H2 := mul_le_mul_of_nonneg_right H1' (norm_nonneg (w (n * P)))
          nlinarith only [H2]
        _ ≤ θ * (θ ^ n * ‖w 0‖) := mul_le_mul_of_nonneg_left ih hθ
        _ = θ ^ (n + 1) * ‖w 0‖ := by rw [pow_succ]; ring
  have hglobal (t : ℝ) (ht : 0 ≤ t) :
      ‖w t‖ ≤ C * θ ^ Nat.floor (t / P) * ‖w 0‖ := by
    let n := Nat.floor (t / P)
    have hn₁ : (n : ℝ) * P ≤ t := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht hP.le))
    have hn₂ : t < ((n : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (t / P))
    have ht' : t - n * P ∈ Icc 0 P := ⟨by linarith, by linarith⟩
    have H := (hb n).1 (t - n * P) ht'
    simp only [sub_add_cancel, zero_add] at H
    change ‖w t‖ ≤ C * ‖w (n * P)‖ at H
    exact H.trans (by have H' := mul_le_mul_of_nonneg_left (hsample n) hC.le; simpa [mul_assoc] using H')
  constructor
  · intro t ht
    have H := pow_le_one₀ hθ hθ1.le (n := Nat.floor (t / P))
    have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hC.le) (norm_nonneg (w 0))
    exact (hglobal t ht).trans (by simpa only [mul_one] using H')
  · have Hn : Tendsto (fun t : ℝ => Nat.floor (t / P)) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hP)
    have Hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).comp Hn
    have Hlim : Tendsto (fun t : ℝ => C * θ ^ Nat.floor (t / P) * ‖w 0‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, Function.comp_def] using! (Hp.const_mul C).mul_const ‖w 0‖
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Filter.Eventually.of_forall (fun t => norm_nonneg (w t)))
      ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => hglobal t ht)) Hlim

private lemma duffing_state_deriv {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) (t : ℝ) :
    HasDerivAt (fun t => (x t, deriv x t))
      (deriv x t, h t - c * deriv x t - a * x t + x t ^ 3) t := by
  have H := (hx.2.1.differentiable (by simp) t).hasDerivAt.prodMk
    (hx.2.1.differentiable_deriv_two t).hasDerivAt
  convert H using 1
  congr 1
  linarith only [hx.2.2 t]

private lemma perturbation_to_duffing {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x)
    {w : ℝ → ℝ × ℝ} {t : ℝ}
    (hw : HasDerivAt w (perturbationField a c x t (w t)) t) (hb : ‖w t‖ ≤ 1) :
    HasDerivAt (fun t => w t + (x t, deriv x t))
      ((w t + (x t, deriv x t)).2,
        h t - c * (w t + (x t, deriv x t)).2 - a * (w t + (x t, deriv x t)).1 +
          (w t + (x t, deriv x t)).1 ^ 3) t := by
  have hp : |(w t).1| ≤ 1 := (norm_fst_le (w t)).trans hb
  convert! hw.add (duffing_state_deriv hx t) using 1
  ext <;> simp only [perturbationField, linearDuffing_apply, unitClip_eq hp,
    Prod.mk_add_mk, Prod.fst_add, Prod.snd_add] <;> ring

private lemma duffing_field_lipschitz_on {a c : ℝ} {h : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t, LipschitzOnWith K
      (fun z : ℝ × ℝ => (z.2, h t - c * z.2 - a * z.1 + z.1 ^ 3))
      (Metric.closedBall 0 R) := by
  let K : ℝ≥0 := ⟨1 + |c| + |a| + 3 * R ^ 2, by positivity⟩
  refine ⟨K, fun t => LipschitzOnWith.of_dist_le_mul (fun z hz w hw => ?_)⟩
  have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hwR : ‖w‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hz1 := (norm_fst_le z).trans hzR
  have hw1 := (norm_fst_le w).trans hwR
  have Hpoly : |z.1 ^ 3 - w.1 ^ 3| ≤ 3 * R ^ 2 * dist z w := by
    have he : z.1 ^ 3 - w.1 ^ 3 = (z.1 - w.1) * (z.1 ^ 2 + z.1 * w.1 + w.1 ^ 2) := by ring
    rw [he, abs_mul]
    have H : |z.1 ^ 2 + z.1 * w.1 + w.1 ^ 2| ≤ 3 * R ^ 2 := by
      have H₁ := (abs_add_le (z.1 ^ 2 + z.1 * w.1) (w.1 ^ 2)).trans
        (add_le_add (abs_add_le (z.1 ^ 2) (z.1 * w.1)) le_rfl)
      rw [abs_pow, abs_pow, abs_mul] at H₁
      have H₂ := pow_le_pow_left₀ (norm_nonneg z.1) hz1 2
      have H₃ := pow_le_pow_left₀ (norm_nonneg w.1) hw1 2
      have H₄ := mul_le_mul hz1 hw1 (norm_nonneg w.1) hR
      simp only [Real.norm_eq_abs] at H₂ H₃ H₄
      nlinarith only [H₁, H₂, H₃, H₄]
    have H' : |z.1 - w.1| ≤ dist z w := le_max_left _ _
    have H'' := mul_le_mul H' H (abs_nonneg _) dist_nonneg
    simpa only [mul_comm] using H''
  have h1 : dist z.1 w.1 ≤ dist z w := le_max_left _ _
  have h2 : dist z.2 w.2 ≤ dist z w := le_max_right _ _
  change max (dist z.2 w.2) |h t - c * z.2 - a * z.1 + z.1 ^ 3 -
    (h t - c * w.2 - a * w.1 + w.1 ^ 3)| ≤ (1 + |c| + |a| + 3 * R ^ 2) * dist z w
  apply max_le
  · have H : 0 ≤ |c| + |a| + 3 * R ^ 2 := by positivity
    nlinarith only [h2, H, dist_nonneg (x := z) (y := w)]
  · have he : h t - c * z.2 - a * z.1 + z.1 ^ 3 -
        (h t - c * w.2 - a * w.1 + w.1 ^ 3) =
        -c * (z.2 - w.2) - a * (z.1 - w.1) + (z.1 ^ 3 - w.1 ^ 3) := by ring
    rw [he]
    have H := (abs_add_le (-c * (z.2 - w.2) - a * (z.1 - w.1)) (z.1 ^ 3 - w.1 ^ 3)).trans
      (add_le_add (abs_sub (-c * (z.2 - w.2)) (a * (z.1 - w.1))) le_rfl)
    simp only [abs_mul, abs_neg] at H
    have H1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    have H2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    simp only [Real.dist_eq] at H1 H2
    nlinarith only [H, H1, H2, Hpoly, dist_nonneg (x := z) (y := w)]

private lemma duffing_finite_unique {a c b : ℝ} {h : ℝ → ℝ} {y z : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (duffingField a c h) (Icc 0 b))
    (hz : IsIntegralCurveOn z (duffingField a c h) (Icc 0 b)) (h0 : y 0 = z 0) :
    EqOn y z (Icc 0 b) := by
  have hyc : ContinuousOn y (Icc 0 b) := HasDerivWithinAt.continuousOn hy
  have hzc : ContinuousOn z (Icc 0 b) := HasDerivWithinAt.continuousOn hz
  obtain ⟨Ry, hRy⟩ := (isCompact_Icc.image_of_continuousOn hyc).isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨Rz, hRz⟩ := (isCompact_Icc.image_of_continuousOn hzc).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R := max 0 (max Ry Rz)
  have hR : 0 ≤ R := le_max_left _ _
  obtain ⟨K, hK⟩ := duffing_field_lipschitz_on (a := a) (c := c) (h := h) hR
  have hym (t : ℝ) (ht : t ∈ Icc 0 b) : y t ∈ Metric.closedBall 0 R :=
    (Metric.closedBall_subset_closedBall (le_trans (le_max_left _ _) (le_max_right _ _)))
      (hRy (mem_image_of_mem y ht))
  have hzm (t : ℝ) (ht : t ∈ Icc 0 b) : z t ∈ Metric.closedBall 0 R :=
    (Metric.closedBall_subset_closedBall (le_trans (le_max_right _ _) (le_max_right _ _)))
      (hRz (mem_image_of_mem z ht))
  exact ODE_solution_unique_of_mem_Icc_right (fun t _ => hK t) hyc
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hym t (Ico_subset_Icc_self ht)) hzc
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hzm t (Ico_subset_Icc_self ht)) h0

private lemma duffing_middle_stable {a c T B : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T)
    (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : DuffingPeriodicSolution a c T h x) (hB : 0 ≤ B)
    (hxB : ∀ t, |x t| ≤ B) (hqpos : ∀ t, 0 < a - 3 * x t ^ 2) :
    DuffingAsymptoticallyStable a c h x := by
  let q : ℝ → ℝ := fun t => a - 3 * x t ^ 2
  let Q := a + 3 * B ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hqB : ∀ t, |q t| ≤ Q := by
    intro t
    rw [abs_of_pos (hqpos t)]
    dsimp [q, Q]
    nlinarith [sq_nonneg (x t), sq_nonneg B]
  have hqc : Continuous q := continuous_const.sub (hx.2.1.continuous.pow 2 |>.const_mul 3)
  have hqp : Function.Periodic q T := fun t => by dsimp [q]; rw [hx.1 t]
  have hqa (t : ℝ) : 0 < q t ∧ q t ≤ a := ⟨hqpos t, by dsimp [q]; nlinarith [sq_nonneg (x t)]⟩
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t => linearDuffing (q t) c
  let M := fundamental (c := c) hQ hqB hqc
  obtain ⟨n, hn, hMn⟩ := fundamental_contracting_power hT hc hab hQ hqB hqc hqp hqa
  let P := (n : ℝ) * T
  have hP : 0 < P := mul_pos (Nat.cast_pos.mpr hn) hT
  have hMP : ‖M P‖ < 1 := by
    dsimp [M, P]
    rw [fundamental_nat_period hQ hqB hqc hqp]
    exact hMn
  let F := perturbationField a c x
  obtain ⟨L, hL⟩ := perturbationField_lipschitz hB hxB (a := a) (c := c)
  let K : ℝ≥0 := ⟨1 + |c| + Q, by positivity⟩
  have hA : ∀ t, LipschitzWith K (A t) := variable_linear_lipschitz hQ hqB
  have hFper : Function.Periodic F P := by
    intro t
    funext z
    dsimp [F, perturbationField]
    rw [hx.1.nat_mul n t]
  have hM := fundamental_spec (c := c) hQ hqB hqc
  obtain ⟨r, C, hr, hC, hdecay⟩ := periodic_nonlinear_decay hP
    (show 0 ≤ 3 * B + 1 by positivity) hL (perturbationField_zero a c x) hFper
    A M hA hM.1 hM.2 (perturbation_remainder_bound hB hxB) hMP
  let δ := min r (1 / (2 * C))
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hδC : C * δ ≤ 1 / 2 := by
    have H := mul_le_mul_of_nonneg_left (min_le_right r (1 / (2 * C))) hC.le
    have he : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    exact H.trans_eq he
  have hsol (z : ℝ × ℝ) (hz : dist z (x 0, deriv x 0) < δ) :
      ∃ y : ℝ → ℝ × ℝ, y 0 = z ∧ IsIntegralCurveOn y (duffingField a c h) (Ici 0) ∧
        (∀ t ≥ 0, dist (y t) (x t, deriv x t) ≤ C * dist z (x 0, deriv x 0)) ∧
        Tendsto (fun t => y t - (x t, deriv x t)) atTop (𝓝 0) := by
    let z₀ := z - (x 0, deriv x 0)
    obtain ⟨w, hw0, hw⟩ := global_lipschitz_solution hL
      (perturbationField_continuous hx.2.1.continuous) z₀
    have hwδ : ‖w 0‖ < δ := by rw [hw0]; exact hz
    obtain ⟨hwb, hwt⟩ := hdecay w hw (hwδ.trans_le hδr)
    have hw1 (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ 1 := by
      have H := mul_le_mul_of_nonneg_left hwδ.le hC.le
      exact (hwb t ht).trans ((H.trans hδC).trans (by norm_num))
    let y : ℝ → ℝ × ℝ := fun t => w t + (x t, deriv x t)
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · dsimp [y]
      rw [hw0]
      exact sub_add_cancel _ _
    · intro t ht
      exact (perturbation_to_duffing hx (hw t ht) (hw1 t ht)).hasDerivWithinAt
    · intro t ht
      dsimp [y]
      simpa only [dist_eq_norm, add_sub_cancel_right, hw0, z₀] using hwb t ht
    · simpa only [y, add_sub_cancel_right] using hwt
  constructor
  · intro ε hε
    let δ' := min δ (ε / (2 * C))
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    refine ⟨δ', hδ', fun b hb y hy hy0 => ?_⟩
    obtain ⟨z, hz0, hz, hzb, _⟩ := hsol (y 0) (hy0.trans_le (min_le_left _ _))
    have hzf : IsIntegralCurveOn z (duffingField a c h) (Icc 0 b) :=
      fun t ht => (hz t ht.1).mono (fun _ hs => hs.1)
    have he := duffing_finite_unique hy hzf hz0.symm
    intro t ht
    rw [he ht]
    apply (hzb t ht.1).trans_lt
    have H : dist (y 0) (x 0, deriv x 0) < ε / (2 * C) := hy0.trans_le (min_le_right _ _)
    have H' := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp H
    linarith
  · refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨y, hy0, hy, _, hyt⟩ := hsol z hz
    refine ⟨⟨y, hy0, hy⟩, fun v hv0 hv => ?_⟩
    have he : ∀ t ≥ 0, v t = y t := by
      intro t ht
      have hvf : IsIntegralCurveOn v (duffingField a c h) (Icc 0 (t + 1)) :=
        fun s hs => (hv s hs.1).mono (fun _ hr => hr.1)
      have hyf : IsIntegralCurveOn y (duffingField a c h) (Icc 0 (t + 1)) :=
        fun s hs => (hy s hs.1).mono (fun _ hr => hr.1)
      exact duffing_finite_unique hvf hyf (hv0.trans hy0.symm) ⟨ht, by linarith⟩
    apply hyt.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [he t ht]

private lemma min_at_right_deriv_nonpos {f : ℝ → ℝ} {s d : ℝ}
    (hs : 0 < s) (hf : HasDerivAt f d s) (hmin : ∀ t ∈ Icc 0 s, f s ≤ f t) : d ≤ 0 := by
  have hm : IsMinOn f (Icc 0 s) s := hmin
  have ht : (0 : ℝ) - s ∈ posTangentConeAt (Icc 0 s) s :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hs.le])
  have H := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hf.hasDerivWithinAt ht
  have H' : 0 ≤ (0 - s) * d := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using! H
  nlinarith only [H', hs]

private lemma strict_quadrant_invariant {f g f' g' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc 0 b, HasDerivAt g (g' t) t)
    (hf0 : 0 < f 0) (hg0 : 0 < g 0)
    (hfb : ∀ t ∈ Icc 0 b, f t = 0 → 0 ≤ g t → 0 < f' t)
    (hgb : ∀ t ∈ Icc 0 b, g t = 0 → 0 ≤ f t → 0 < g' t) :
    ∀ t ∈ Icc 0 b, 0 < f t ∧ 0 < g t := by
  have hfc : ContinuousOn f (Icc 0 b) := HasDerivAt.continuousOn hf
  have hgc : ContinuousOn g (Icc 0 b) := HasDerivAt.continuousOn hg
  let S : Set ℝ := {t ∈ Icc 0 b | f t ≤ 0 ∨ g t ≤ 0}
  have hS : IsCompact S := by
    have he : S = ({t ∈ Icc 0 b | f t ≤ 0}) ∪ ({t ∈ Icc 0 b | g t ≤ 0}) := by
      ext t
      simp only [S, mem_ofPred_eq, mem_union]
      tauto
    rw [he]
    exact (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hfc continuousOn_const)
      (fun _ ht => ht.1)).union
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hgc continuousOn_const) (fun _ ht => ht.1))
  intro t ht
  by_contra hn
  have hn' : f t ≤ 0 ∨ g t ≤ 0 := by simpa only [not_and_or, not_lt] using hn
  obtain ⟨s, hs, hsmin⟩ := hS.exists_isLeast ⟨t, ht, hn'⟩
  have hsI : s ∈ Icc 0 b := hs.1
  have hs0 : 0 < s := by
    apply lt_of_le_of_ne hsI.1
    intro H
    have hz : s = 0 := H.symm
    rcases hs.2 with hf' | hg'
    · rw [hz] at hf'
      exact (not_le_of_gt hf0) hf'
    · rw [hz] at hg'
      exact (not_le_of_gt hg0) hg'
  have hbefore (u : ℝ) (hu : u ∈ Ico 0 s) : 0 < f u ∧ 0 < g u := by
    have huI : u ∈ Icc 0 b := ⟨hu.1, hu.2.le.trans hsI.2⟩
    have huS : u ∉ S := fun h => (not_le_of_gt hu.2) (hsmin h)
    have H : ¬ (f u ≤ 0 ∨ g u ≤ 0) := fun h => huS ⟨huI, h⟩
    simpa only [not_or, not_le] using H
  have hsnonneg : 0 ≤ f s ∧ 0 ≤ g s := by
    constructor
    · by_contra H
      have H' : f s < 0 := lt_of_not_ge H
      obtain ⟨u, hu, hfu⟩ := intermediate_value_Ico' hs0.le
        (hfc.mono (Icc_subset_Icc_right hsI.2)) ⟨H', hf0.le⟩
      exact (ne_of_gt (hbefore u hu).1) hfu
    · by_contra H
      have H' : g s < 0 := lt_of_not_ge H
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Ico' hs0.le
        (hgc.mono (Icc_subset_Icc_right hsI.2)) ⟨H', hg0.le⟩
      exact (ne_of_gt (hbefore u hu).2) hgu
  have hall (u : ℝ) (hu : u ∈ Icc 0 s) : 0 ≤ f u ∧ 0 ≤ g u := by
    rcases hu.2.eq_or_lt with h | h
    · simpa only [h] using hsnonneg
    · exact ⟨(hbefore u ⟨hu.1, h⟩).1.le, (hbefore u ⟨hu.1, h⟩).2.le⟩
  rcases hs.2 with hfs | hgs
  · have hfs0 := le_antisymm hfs hsnonneg.1
    have Hd := min_at_right_deriv_nonpos hs0 (hf s hsI)
      (fun u hu => by rw [hfs0]; exact (hall u hu).1)
    exact (not_lt_of_ge Hd) (hfb s hsI hfs0 hsnonneg.2)
  · have hgs0 := le_antisymm hgs hsnonneg.2
    have Hd := min_at_right_deriv_nonpos hs0 (hg s hsI)
      (fun u hu => by rw [hgs0]; exact (hall u hu).2)
    exact (not_lt_of_ge Hd) (hgb s hsI hgs0 hsnonneg.1)

private lemma linear_growth_in_cone {m c r b d : ℝ} {w : ℝ → ℝ × ℝ} {p : ℝ → ℝ}
    (hb : 0 < b) (hr : 0 < r)
    (hrr : r * (c + r) < m) (hd : 0 < d)
    (hw0 : w 0 = (d, 2 * r * d))
    (hw : ∀ t ∈ Icc 0 b, HasDerivAt w ((w t).2, p t * (w t).1 - c * (w t).2) t)
    (hp : ∀ t ∈ Icc 0 b, m ≤ p t) :
    d + r * d * b ≤ (w b).1 := by
  let f : ℝ → ℝ := fun t => (w t).1 - d / 2
  let g : ℝ → ℝ := fun t => (w t).2 - r * (w t).1
  have hf (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt f (w t).2 t :=
    (pair_deriv_fst (hw t ht)).sub_const (d / 2)
  have hg (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt g (p t * (w t).1 - (c + r) * (w t).2) t := by
    convert! (pair_deriv_snd (hw t ht)).sub ((pair_deriv_fst (hw t ht)).const_mul r) using 1
    ring
  have hfg := strict_quadrant_invariant hf hg
    (by dsimp [f]; rw [hw0]; dsimp; linarith)
    (by dsimp [g]; rw [hw0]; dsimp; nlinarith only [mul_pos hr hd])
    (fun t ht ht0 htg => by
      dsimp [f, g] at ht0 htg
      have H := mul_pos hr (show 0 < (w t).1 by linarith)
      linarith only [htg, H])
    (fun t ht ht0 htf => by
      dsimp [f, g] at ht0 htf
      have Hx : 0 < (w t).1 := by linarith
      have Hp : 0 < p t - r * (c + r) := by linarith [hp t ht]
      have H := mul_pos Hp Hx
      have ht' : (w t).2 = r * (w t).1 := sub_eq_zero.mp ht0
      rw [ht']
      nlinarith only [H])
  have hxpos (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < (w t).1 := by
    have H := (hfg t ht).1
    dsimp [f] at H
    linarith
  have hvpos (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < (w t).2 := by
    have H := (hfg t ht).2
    dsimp [g] at H
    have H' := mul_pos hr (hxpos t ht)
    linarith
  have hmono : MonotoneOn (fun t => (w t).1) (Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (HasDerivAt.continuousOn (fun t ht => pair_deriv_fst (hw t ht)))
      (fun t ht => (pair_deriv_fst (hw t (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => (hvpos t (interior_subset ht)).le)
  have hxd (t : ℝ) (ht : t ∈ Icc 0 b) : d ≤ (w t).1 := by
    have H := hmono ⟨le_rfl, hb.le⟩ ht ht.1
    simpa only [hw0] using H
  have hbnd (t : ℝ) (ht : t ∈ Ico 0 b) : r * d ≤ (w t).2 := by
    have H := (hfg t (Ico_subset_Icc_self ht)).2
    dsimp [g] at H
    have H' := mul_le_mul_of_nonneg_left (hxd t (Ico_subset_Icc_self ht)) hr.le
    linarith only [H, H']
  have HF : ∀ t ∈ Ico 0 b, HasDerivWithinAt (fun t => -(w t).1) (-(w t).2) (Ici t) t :=
    fun t ht => (pair_deriv_fst (hw t (Ico_subset_Icc_self ht))).neg.hasDerivWithinAt
  have HB (t : ℝ) : HasDerivAt (fun t => -(d + r * d * t)) (-(r * d)) t := by
    convert! (((hasDerivAt_id t).const_mul (r * d)).const_add d).neg using 1
    simp
  have H := image_le_of_deriv_right_le_deriv_boundary
    (HasDerivAt.continuousOn (fun t ht => (pair_deriv_fst (hw t ht)).neg)) HF
    (B := fun t => -(d + r * d * t)) (B' := fun _ => -(r * d))
    (by simp [hw0]) (by fun_prop)
    (fun t _ => (HB t).hasDerivWithinAt)
    (fun t ht => neg_le_neg (hbnd t ht)) (x := b) ⟨hb.le, le_rfl⟩
  change -(w b).1 ≤ -(d + r * d * b) at H
  exact neg_le_neg_iff.mp H

private lemma duffing_unstable_negative_stiffness {a c T B m : ℝ} {h x : ℝ → ℝ}
    (hc : 0 < c) (hx : DuffingPeriodicSolution a c T h x)
    (hB : 0 ≤ B) (hxB : ∀ t, |x t| ≤ B)
    (hm : 0 < m) (hmx : ∀ t, m ≤ 3 * x t ^ 2 - a) :
    ¬ DuffingLyapunovStable a c h x := by
  intro hstable
  let ε := min 1 (m / (12 * (B + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεm : 3 * B * ε ≤ m / 4 := by
    have H := (le_div_iff₀ (show 0 < 12 * (B + 1) by positivity)).mp
      (min_le_right (1 : ℝ) (m / (12 * (B + 1))))
    dsimp [ε] at *
    nlinarith only [H, hε.le]
  obtain ⟨δ, hδ, hstab⟩ := hstable ε hε
  let r := min 1 ((m / 2) / (2 * (c + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrr : r * (c + r) < m / 2 := by
    have H := (le_div_iff₀ (show 0 < 2 * (c + 1) by positivity)).mp
      (min_le_right (1 : ℝ) ((m / 2) / (2 * (c + 1))))
    have H' := mul_le_mul_of_nonneg_left hr1 hr.le
    nlinarith only [H, H', hm]
  let d := min δ ε / (4 * (r + 1))
  have hd : 0 < d := div_pos (lt_min hδ hε) (by positivity)
  have hdn : ‖(d, 2 * r * d)‖ < δ := by
    have H := div_mul_cancel₀ (min δ ε) (show 4 * (r + 1) ≠ 0 by positivity)
    change d * (4 * (r + 1)) = min δ ε at H
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hd, abs_of_pos (by positivity : 0 < 2 * r * d)]
    apply max_lt
    · nlinarith only [H, min_le_left δ ε, mul_pos hr hd, hd]
    · nlinarith only [H, min_le_left δ ε, hd, mul_pos hr hd]
  let b := 2 * ε / (r * d)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨L, hL⟩ := perturbationField_lipschitz hB hxB (a := a) (c := c)
  obtain ⟨w, hw0, hw⟩ := global_lipschitz_solution hL
    (perturbationField_continuous hx.2.1.continuous) (d, 2 * r * d)
  have hwc : ContinuousOn w (Icc 0 b) := HasDerivAt.continuousOn (fun t ht => hw t ht.1)
  have hwε : ∀ t ∈ Icc 0 b, ‖w t‖ < ε := by
    intro t ht
    by_contra H
    have Ht : ε ≤ ‖w t‖ := le_of_not_gt H
    let S : Set ℝ := {s ∈ Icc 0 t | ε ≤ ‖w s‖}
    have hS : IsCompact S := by
      refine isCompact_Icc.of_isClosed_subset ?_ (Set.sep_subset _ _)
      exact isClosed_Icc.isClosed_le continuousOn_const
        ((hwc.mono (Icc_subset_Icc_right ht.2)).norm)
    obtain ⟨s, hs, hsmin⟩ := hS.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, Ht⟩
    have hw0ε : ‖w 0‖ < ε := by
      rw [hw0]
      have H := div_mul_cancel₀ (min δ ε) (show 4 * (r + 1) ≠ 0 by positivity)
      change d * (4 * (r + 1)) = min δ ε at H
      rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd,
        abs_of_pos (by positivity : 0 < 2 * r * d)]
      apply max_lt <;> nlinarith only [H, min_le_right δ ε, hd, mul_pos hr hd]
    have hs0 : 0 < s := by
      have h0 : s ≠ 0 := by
        intro he
        have H := hs.2
        rw [he] at H
        exact not_le_of_gt hw0ε H
      exact lt_of_le_of_ne hs.1.1 (Ne.symm h0)
    have hbefore (u : ℝ) (hu : u ∈ Ico 0 s) : ‖w u‖ < ε := by
      by_contra H
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hs.1.2⟩, le_of_not_gt H⟩
      exact (not_le_of_gt hu.2) (hsmin huS)
    have hsε : ‖w s‖ = ε := by
      apply le_antisymm _ hs.2
      by_contra H
      have H' : ε < ‖w s‖ := lt_of_not_ge H
      obtain ⟨u, hu, heu⟩ := intermediate_value_Ico hs0.le
        ((hwc.mono (Icc_subset_Icc_right (hs.1.2.trans ht.2))).norm) ⟨hw0ε.le, H'⟩
      exact (ne_of_lt (hbefore u hu)) heu
    have hwb (u : ℝ) (hu : u ∈ Icc 0 s) : ‖w u‖ ≤ 1 := by
      rcases hu.2.eq_or_lt with he | he
      · rw [he, hsε]
        exact hε1
      · exact (hbefore u ⟨hu.1, he⟩).le.trans hε1
    let y : ℝ → ℝ × ℝ := fun t => w t + (x t, deriv x t)
    have hy : IsIntegralCurveOn y (duffingField a c h) (Icc 0 s) :=
      fun u hu => (perturbation_to_duffing hx (hw u hu.1) (hwb u hu)).hasDerivWithinAt
    have hy0 : dist (y 0) (x 0, deriv x 0) < δ := by
      simpa only [y, dist_eq_norm, add_sub_cancel_right, hw0] using hdn
    have Hs := hstab s hs0 y hy hy0 s ⟨hs0.le, le_rfl⟩
    have Hs' : ‖w s‖ < ε := by simpa only [y, dist_eq_norm, add_sub_cancel_right] using Hs
    exact (ne_of_lt Hs') hsε
  let p : ℝ → ℝ := fun t => 3 * x t ^ 2 - a + 3 * x t * (w t).1 + (w t).1 ^ 2
  have hp (t : ℝ) (ht : t ∈ Icc 0 b) : m / 2 ≤ p t := by
    have H := hwε t ht
    have H1 : |(w t).1| ≤ ε := (norm_fst_le (w t)).trans H.le
    have H2 := mul_le_mul (hxB t) H1 (abs_nonneg _) hB
    have H3 : -(B * ε) ≤ x t * (w t).1 := by
      have H' : |x t * (w t).1| ≤ B * ε := by rw [abs_mul]; exact H2
      exact (abs_le.mp H').1
    dsimp [p]
    nlinarith only [H3, hmx t, hεm, sq_nonneg (w t).1, hm]
  have hwo (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt w ((w t).2, p t * (w t).1 - c * (w t).2) t := by
    have H := hw t ht.1
    have H1 : |(w t).1| ≤ 1 := (norm_fst_le (w t)).trans ((hwε t ht).le.trans hε1)
    convert! H using 1
    dsimp [perturbationField, linearDuffing_apply, p]
    rw [unitClip_eq H1]
    ext <;> ring
  have H := linear_growth_in_cone hb hr hrr hd hw0 hwo hp
  have hbval : r * d * b = 2 * ε := by dsimp [b]; rw [mul_div_cancel₀ _ (by positivity : r * d ≠ 0)]
  rw [hbval] at H
  have H' : (w b).1 < ε := lt_of_le_of_lt ((le_abs_self (w b).1).trans (norm_fst_le (w b)))
    (hwε b ⟨hb.le, le_rfl⟩)
  linarith

private lemma periodic_abs_bound {T : ℝ} {x : ℝ → ℝ} (hT : 0 < T)
    (hx : Continuous x) (hp : Function.Periodic x T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |x t| ≤ B := by
  obtain ⟨s, hs⟩ := (periodic_extrema (hp.comp abs) hT.ne' hx.abs).1
  exact ⟨|x s|, abs_nonneg _, hs⟩

private lemma duffing_negative_unstable {a c T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T)
    (hx : DuffingPeriodicSolution a c T h x)
    (hxb : ∀ t, x t ≤ -Real.sqrt a) : ¬ DuffingLyapunovStable a c h x := by
  obtain ⟨B, hB, hxB⟩ := periodic_abs_bound hT hx.2.1.continuous hx.1
  apply duffing_unstable_negative_stiffness (m := 2 * a) hc hx hB hxB (by positivity)
  intro t
  have H := Real.sq_sqrt ha.le
  have H' := Real.sqrt_nonneg a
  have H'' := hxb t
  have hx0 : x t ≤ 0 := H''.trans (neg_nonpos.mpr H')
  nlinarith only [H, H', H'', hx0]

private lemma duffing_positive_classify {a c T : ℝ} {h x y z : ℝ → ℝ}
    (hT : 0 < T) (hab : a < (Real.pi / T) ^ 2 + c ^ 2 / 4)
    (hx : DuffingPeriodicSolution a c T h x)
    (hy : DuffingPeriodicSolution a c T h y)
    (hz : DuffingPeriodicSolution a c T h z)
    (hxp : ∀ t, 0 < x t) (hzp : ∀ t, 0 < z t)
    (hxy : ∀ t, x t < y t) : z = x ∨ z = y := by
  rcases duffing_order hT hab hx hz with H | H | H
  · exact Or.inl H.symm
  · rcases duffing_order hT hab hz hy with H' | H' | H'
    · exact Or.inr H'
    · exact False.elim (duffing_not_three_positive hT hx hz hy hxp H H')
    · exact False.elim (duffing_not_three_positive hT hx hy hz hxp hxy H')
  · exact False.elim (duffing_not_three_positive hT hz hx hy hzp H hxy)

/-- The position and velocity of a periodic Duffing solution form a global integral curve of
the Duffing vector field. -/
theorem DuffingPeriodicSolution.isIntegralCurve {a c T : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingPeriodicSolution a c T h x) :
    IsIntegralCurve (fun t ↦ (x t, deriv x t)) (duffingField a c h) :=
  duffing_state_deriv hx

/-- Exact multiplicity for the cubic Duffing equation with positive coefficients `a` and `c`,
positive period `T`, and continuous, positive, `T`-periodic forcing `h`. Assume
`a < (π / T)² + c² / 4` and put `h₀ = √(4a³ / 27)`.

If `h t > h₀` at every time, there is a unique `T`-periodic solution. It is pointwise negative
and fails Lyapunov stability. If `0 < h t < h₀` at every time, there are exactly three
`T`-periodic solutions `x₁ < x₂ < x₃` pointwise. The first is negative, the other two
are positive, the middle one is asymptotically stable, and both outer solutions fail Lyapunov
stability. The stability statements use initial time `0`. -/
theorem duffing_exact_multiplicity (a c T : ℝ) (h : ℝ → ℝ)
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T)
    (hh : Continuous h) (hper : Function.Periodic h T)
    (hpos : ∀ t : ℝ, 0 < h t)
    (hbound : a < (Real.pi / T) ^ 2 + c ^ 2 / 4) :
    ((∀ t : ℝ, Real.sqrt (4 * a ^ 3 / 27) < h t) →
      ∃ x : ℝ → ℝ, DuffingPeriodicSolution a c T h x ∧
        (∀ y : ℝ → ℝ, DuffingPeriodicSolution a c T h y → y = x) ∧
        (∀ t : ℝ, x t < 0) ∧ ¬ DuffingLyapunovStable a c h x) ∧
    ((∀ t : ℝ, 0 < h t ∧ h t < Real.sqrt (4 * a ^ 3 / 27)) →
      ∃ x₁ x₂ x₃ : ℝ → ℝ,
        DuffingPeriodicSolution a c T h x₁ ∧
        DuffingPeriodicSolution a c T h x₂ ∧
        DuffingPeriodicSolution a c T h x₃ ∧
        (∀ y : ℝ → ℝ, DuffingPeriodicSolution a c T h y →
          y = x₁ ∨ y = x₂ ∨ y = x₃) ∧
        (∀ t : ℝ, x₁ t < x₂ t ∧ x₂ t < x₃ t) ∧
        (∀ t : ℝ, x₁ t < 0 ∧ 0 < x₂ t ∧ 0 < x₃ t) ∧
        DuffingAsymptoticallyStable a c h x₂ ∧
        ¬ DuffingLyapunovStable a c h x₁ ∧
        ¬ DuffingLyapunovStable a c h x₃) := by
  obtain ⟨H, hH, hhb⟩ := periodic_abs_bound hT hh hper
  let hC : PeriodicBC T :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup h hh H hhb, hper⟩
  obtain ⟨x₁, hx₁c, hx₁p, hx₁b, hx₁o⟩ := negative_cubic_exists (c := c) ha hT hC hpos
  have hx₁ : DuffingPeriodicSolution a c T h x₁ := ⟨hx₁p, hx₁c, hx₁o⟩
  have hx₁n : ∀ t, x₁ t < 0 := fun t => (hx₁b t).trans_lt (neg_neg_of_pos (Real.sqrt_pos.mpr ha))
  have hx₁u := duffing_negative_unstable ha hc hT hx₁ hx₁b
  constructor
  · intro hhlarge
    refine ⟨x₁, hx₁, ?_, hx₁n, hx₁u⟩
    intro y hy
    exact duffing_negative_unique ha hT hpos hy hx₁
      (duffing_large_forcing_negative ha hT hhlarge hy) hx₁n
  · intro hhsmall
    obtain ⟨b, d, hb, hb', hd, hd', hhb, hhd⟩ := positive_cubic_barriers ha hT hC hhsmall
    obtain ⟨x₂, hx₂c, hx₂p, hx₂b, hx₂o⟩ := middle_cubic_exists ha hT hbound hb hb' hC hpos hhb
    obtain ⟨x₃, hx₃c, hx₃p, hx₃b, hx₃o⟩ := upper_cubic_exists (c := c) ha hT hd hd' hC hpos hhd
    have hx₂ : DuffingPeriodicSolution a c T h x₂ := ⟨hx₂p, hx₂c, hx₂o⟩
    have hx₃ : DuffingPeriodicSolution a c T h x₃ := ⟨hx₃p, hx₃c, hx₃o⟩
    have hx₂pos : ∀ t, 0 < x₂ t := by
      rcases duffing_sign hT hbound hpos hx₂ with H | H
      · exact H
      · exact False.elim ((not_lt_of_ge (hx₂b 0).1) (H 0))
    have hd0 : 0 < d := (Real.sqrt_nonneg (a / 3)).trans_lt hd
    have hx₃pos : ∀ t, 0 < x₃ t := fun t => hd0.trans_le (hx₃b t).1
    have hx₂₃ : ∀ t, x₂ t < x₃ t :=
      fun t => (hx₂b t).2.trans_lt ((hb'.trans hd).trans_le (hx₃b t).1)
    have hsa := Real.sq_sqrt (show 0 ≤ a / 3 by positivity)
    have hb2 : 3 * b ^ 2 < a := by nlinarith [Real.sqrt_nonneg (a / 3)]
    have hd2 : a < 3 * d ^ 2 := by nlinarith [Real.sqrt_nonneg (a / 3)]
    have hx₂s : DuffingAsymptoticallyStable a c h x₂ := by
      apply duffing_middle_stable ha hc hT hbound hx₂ hb.le
        (fun t => by rw [abs_of_pos (hx₂pos t)]; exact (hx₂b t).2)
      intro t
      have H := pow_le_pow_left₀ (hx₂pos t).le (hx₂b t).2 2
      linarith only [H, hb2]
    have hx₃u : ¬ DuffingLyapunovStable a c h x₃ := by
      apply duffing_unstable_negative_stiffness (B := Real.sqrt a) (m := 3 * d ^ 2 - a)
        hc hx₃ (Real.sqrt_nonneg a)
        (fun t => by rw [abs_of_pos (hx₃pos t)]; exact (hx₃b t).2)
        (sub_pos.mpr hd2)
      intro t
      have H := pow_le_pow_left₀ hd0.le (hx₃b t).1 2
      linarith only [H]
    refine ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, ?_, ?_, ?_, hx₂s, hx₁u, hx₃u⟩
    · intro y hy
      rcases duffing_sign hT hbound hpos hy with hyp | hyn
      · exact Or.inr (duffing_positive_classify hT hbound hx₂ hx₃ hy hx₂pos hyp hx₂₃)
      · exact Or.inl (duffing_negative_unique ha hT hpos hy hx₁ hyn hx₁n)
    · exact fun t => ⟨(hx₁n t).trans (hx₂pos t), hx₂₃ t⟩
    · exact fun t => ⟨hx₁n t, hx₂pos t, hx₃pos t⟩

end ODE
