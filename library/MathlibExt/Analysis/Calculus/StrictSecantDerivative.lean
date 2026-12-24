/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Testing strict derivatives by two-point errors

On an open convex set, a bound on the derivative error off a countable exceptional set gives
the same bound for all secants, even through exceptional points. More generally, it suffices
that every nonconstant chord meets the exception at countably many interior parameters. The
proof integrates a *real* projection along each chord, so the target need not be complete.
-/

public section

open Set Metric Filter Asymptotics MeasureTheory
open scoped Topology NNReal

namespace StrictSecantDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U B : Set E} {f : E → F} {D : E → E →L[ℝ] F} {p : E}

private theorem chord_bound {h : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs : s.Countable) (hM : 0 ≤ M)
    (hc : ContinuousOn h (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1 \ s, DifferentiableAt ℝ h t ∧ ‖deriv h t‖ ≤ M) :
    h 1 - h 0 ≤ M := by
  classical
  let G := Ioo (0 : ℝ) 1 \ s
  let v := G.indicator (deriv h)
  have hv (t : ℝ) : ‖v t‖ ≤ M := by
    by_cases ht : t ∈ G
    · simpa [v, ht] using (hd t ht).2
    · simpa [v, ht] using hM
  have hmeas : Measurable v := (measurable_deriv h).indicator
    (measurableSet_Ioo.diff hs.measurableSet)
  have hI : IntervalIntegrable v volume 0 1 := (intervalIntegrable_const (c := M)).mono_fun
    hmeas.aestronglyMeasurable (.of_forall fun t => (hv t).trans (le_abs_self M))
  have he := integral_eq_of_hasDerivAt_off_countable_of_le h v zero_le_one hs hc (fun t ht => by
    have hh : t ∈ G := ht; simpa [v, hh] using (hd t ht).1.hasDerivAt) hI
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun t _ => hv t)
  rw [he] at hb; exact (le_abs_self _).trans (by simpa using hb)

/-- **One constant controls derivative errors off the exception and secant errors everywhere.**
Let $U$ be open and convex in a real normed space and $f:U\to F$ continuous, with $F$ a real
normed space. Suppose $Df(x)=D_x$ off a set $B$ that meets each nonconstant chord in $U$ at
only countably many interior parameters. For a bounded linear map $A$ and $C\ge0$, the
residual $x\mapsto f(x)-Ax$ is $C$-Lipschitz on $U$ if and only if $\|D_x-A\|\le C$ for
every $x\in U\setminus B$.

Source: proved here. -/
theorem bound_iff (hu : IsOpen U) (hcv : Convex ℝ U) (hc : ContinuousOn f U)
    (hB : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (Ioo (0 : ℝ) 1 ∩ (AffineMap.lineMap x y : ℝ → E) ⁻¹' B).Countable)
    (hd : ∀ x ∈ U \ B, HasFDerivAt f (D x) x) (A : E →L[ℝ] F) (C : ℝ≥0) :
    LipschitzOnWith C (f - ⇑A) U ↔ ∀ x ∈ U \ B, ‖D x - A‖ ≤ C := by
  constructor
  · intro h x hx
    have he := ((hd x hx).sub A.hasFDerivAt).fderiv
    rw [← he]; exact norm_fderiv_le_of_lipschitzOn ℝ (hu.mem_nhds hx.1) h
  · intro h; apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    rcases eq_or_ne y x with rfl | hne
    · simp
    let u := f - ⇑A
    let l := (AffineMap.lineMap y x : ℝ → E)
    have hm : MapsTo l (Icc (0 : ℝ) 1) U := hcv.mapsTo_lineMap hy hx
    obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' ℝ (u x - u y)
    let g := φ ∘ u ∘ l
    have hgc : ContinuousOn g (Icc 0 1) := φ.continuous.comp_continuousOn
      ((hc.sub A.continuous.continuousOn).comp AffineMap.lineMap_continuous.continuousOn hm)
    let bad := Ioo (0 : ℝ) 1 ∩ l ⁻¹' B
    have hb := hB y hy x hx hne
    have hdiff (t : ℝ) (ht : t ∈ Ioo 0 1 \ bad) :
        HasDerivAt g (φ ((D (l t) - A) (x - y))) t := by
      have hout : l t ∈ U \ B := ⟨hm (Ioo_subset_Icc_self ht.1), fun h => ht.2 ⟨ht.1, h⟩⟩
      have hl : HasDerivAt l (x - y) t := AffineMap.hasDerivAt_lineMap
      have hu' : HasFDerivAt u (D (l t) - A) (l t) := (hd _ hout).sub A.hasFDerivAt
      have hul : HasDerivAt (u ∘ l) ((D (l t) - A) (x - y)) t :=
        HasFDerivAt.comp_hasDerivAt t hu' hl
      exact HasFDerivAt.comp_hasDerivAt t φ.hasFDerivAt hul
    have H := chord_bound hb (mul_nonneg C.coe_nonneg (norm_nonneg (x - y))) hgc (fun t ht => by
      have hout : l t ∈ U \ B := ⟨hm (Ioo_subset_Icc_self ht.1), fun h => ht.2 ⟨ht.1, h⟩⟩
      refine ⟨(hdiff t ht).differentiableAt, ?_⟩
      rw [(hdiff t ht).deriv]
      exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans
        ((D (l t) - A).le_of_opNorm_le (h _ hout) _)))
    change ‖u x - u y‖ ≤ ↑C * ‖x - y‖
    calc ‖u x - u y‖ = φ (u x - u y) := he.symm
      _ = g 1 - g 0 := by simp [g, l, map_sub]
      _ ≤ _ := H

/-- **Strict differentiability detected by derivative values off a chordwise countable set.**
Let $U$ be a neighborhood of $p$ in a real normed space and let $f:U\to F$ be continuous,
with $F$ a real normed space. Suppose every nonconstant segment contained in $U$ meets $B$ at
only countably many interior parameters, and $Df(x)=D_x$ on $U\setminus B$. Then $f$ has
strict derivative $A$ at $p$ if and only if $D_x\to A$ in operator norm as $x\to p$ outside
$B$. No derivative at points of $B$, including $p$ if it belongs to $B$, is assumed.

Source: proved here. -/
theorem strict_iff (hU : U ∈ 𝓝 p) (hc : ContinuousOn f U)
    (hB : ∀ x y : E, x ≠ y → segment ℝ x y ⊆ U →
      (Ioo (0 : ℝ) 1 ∩ (AffineMap.lineMap x y : ℝ → E) ⁻¹' B).Countable)
    (hd : ∀ x ∈ U \ B, HasFDerivAt f (D x) x) (A : E →L[ℝ] F) :
    HasStrictFDerivAt f A p ↔ Tendsto D (𝓝[Bᶜ] p) (𝓝 A) := by
  constructor
  · intro h; apply Metric.tendsto_nhdsWithin_nhds.mpr; intro ε hε
    let C : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have h0 : HasStrictFDerivAt (f - ⇑A) (0 : E →L[ℝ] F) p := by
      simpa using h.sub A.hasStrictFDerivAt
    have hC : 0 < C := (half_pos hε : 0 < ε / 2)
    obtain ⟨s, hs, hL⟩ := h0.exists_lipschitzOnWith_of_nnNorm_lt C (by simpa using hC)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hU)
    refine ⟨r, hr, fun x hx hxp => ?_⟩
    have hx' : x ∈ ball p r := hxp
    have he := ((hd x ⟨(hb hx').2, hx⟩).sub A.hasFDerivAt).fderiv
    have hh := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx')
      (hL.mono (hb.trans inter_subset_left))
    rw [he] at hh; rw [dist_eq_norm]; exact hh.trans_lt (half_lt_self hε)
  · intro h; rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨r, hr, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hU
    let δ := min r s
    have hsub : ball p δ ⊆ U := (ball_subset_ball (min_le_right r s)).trans hball
    let C : ℝ≥0 := ⟨ε, hε.le⟩
    have hL := (bound_iff (U := ball p δ) isOpen_ball (convex_ball p δ) (hc.mono hsub)
      (fun x hx y hy hxy => hB x y hxy (((convex_ball p δ).segment_subset hx hy).trans hsub))
      (fun x hx => hd x ⟨hsub hx.1, hx.2⟩) A C).mpr (fun x hx => by
        rw [← dist_eq_norm]; exact (hclose hx.2 ((mem_ball.mp hx.1).trans_le (min_le_left r s))).le)
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨δ, lt_min hr hs, ?_⟩; rintro ⟨x, y⟩ hxy
    rw [← ball_prod_same, prodMk_mem_set_prod_eq] at hxy
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hL hxy.1 hxy.2
    change ‖f x - f y - A (x - y)‖ ≤ ε * ‖x - y‖
    rw [map_sub, show f x - f y - (A x - A y) = (f - ⇑A) x - (f - ⇑A) y by
      simp only [Pi.sub_apply]; abel]; exact hh

end StrictSecantDerivative
