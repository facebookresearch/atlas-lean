/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact approximation of weighted composition on real continuous functions

Let $X$ be compact, $Y$ compact Hausdorff, and $p:X\to Y$ and $w:X\to\mathbb R$ continuous.
For $Tf(x)=w(x)f(p(x))$ from $C(Y,\mathbb R)$ to $C(X,\mathbb R)$ with the uniform norms,
the distance to the compact linear maps is the supremum of $|w(x)|$ over points where $p$
is not locally constant, with zero included. A compact linear map attains this distance.
-/

public section

open Set Filter Metric
open scoped Topology

namespace MathlibExt.WeightedComposition

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- **Weighted composition on real continuous functions.**
For compact spaces $X,Y$, a continuous symbol $p:X\to Y$ and a continuous real weight $w$ on
$X$, this bounded linear operator sends $f\in C(Y,\mathbb R)$ to $x\mapsto w(x)f(p(x))$ in
$C(X,\mathbb R)$. Both function spaces carry the uniform norm.

Source: defined here. -/
@[expose] noncomputable def op (p : C(X, Y)) (w : C(X, ℝ)) : C(Y, ℝ) →L[ℝ] C(X, ℝ) :=
  (ContinuousLinearMap.mul ℝ C(X, ℝ) w).comp (ContinuousMap.compCLM ℝ ℝ p)

private lemma compact_of_local (p : C(X, Y)) (w : C(X, ℝ))
    (locality : ∀ x, w x ≠ 0 → ∀ᶠ y in 𝓝 x, p y = p x) : IsCompactOperator (op p w) := by
  let Z := Y → Icc (-1 : ℝ) 1
  let F (s : Z × X) : ℝ := w s.2 * (s.1 (p s.2) : ℝ)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr; intro x
    by_cases hz : w x.2 = 0
    · apply Metric.tendsto_nhds.mpr; intro ε hε
      have lim : Tendsto (fun s : Z × X ↦ w s.2) (𝓝 x) (𝓝 (w x.2)) :=
        (w.continuous.comp continuous_snd).tendsto x
      rw [hz] at lim
      filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with s hs
      change |w s.2 * (s.1 (p s.2) : ℝ) - w x.2 * (x.1 (p x.2) : ℝ)| < ε
      rw [hz, zero_mul, sub_zero, abs_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (s.1 (p s.2)).2))
      simpa only [Function.comp_apply, Real.dist_eq, sub_zero] using hs
    · let G (s : Z × X) := w s.2 * (s.1 (p x.2) : ℝ)
      have cG : Continuous G := (w.continuous.comp continuous_snd).mul
        (continuous_subtype_val.comp ((continuous_apply (p x.2)).comp continuous_fst))
      apply cG.continuousAt.congr_of_eventuallyEq
      filter_upwards [(continuous_snd.tendsto x).eventually (locality x.2 hz)] with s hs
      change w s.2 * (s.1 (p s.2) : ℝ) = w s.2 * (s.1 (p x.2) : ℝ); rw [hs]
  let c := (⟨F, hc⟩ : C(Z × X, ℝ)).curry
  apply (isCompactOperator_iff_image_closedBall_subset_compact (op p w).toLinearMap zero_lt_one).mpr
  refine ⟨range c, isCompact_range c.continuous, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have bound : ‖f‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hf
  let s : Z := fun y ↦ ⟨f y, abs_le.mp ((f.norm_coe_le_norm y).trans bound)⟩
  exact ⟨s, by ext; rfl⟩

private lemma uniform_at (A : C(Y, ℝ) →L[ℝ] C(X, ℝ)) (hA : IsCompactOperator A)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : C(Y, ℝ), ‖f‖ ≤ 1 → dist (A f y) (A f x) < ε := by
  obtain ⟨K, hK, hin⟩ := hA.image_closedBall_subset_compact (f := A.toLinearMap) 1
  obtain ⟨s, hs, cover⟩ := totallyBounded_iff.mp hK.totallyBounded (ε / 4) (by positivity)
  have hc := hs.eventually_all.mpr fun c _ ↦ Metric.tendsto_nhds.mp
    (c.continuous.tendsto x) (ε / 4) (by positivity)
  filter_upwards [hc] with y near f hf
  have hball : f ∈ closedBall 0 1 := by simpa only [mem_closedBall, dist_zero_right] using hf
  obtain ⟨c, hcs, hfc⟩ := mem_iUnion₂.mp (cover (hin ⟨f, hball, rfl⟩))
  have d : dist (A f) c < ε / 4 := hfc
  have ey := ContinuousMap.dist_apply_le_dist (f := A f) (g := c) y
  have ex := ContinuousMap.dist_apply_le_dist (f := c) (g := A f) x
  rw [dist_comm c (A f)] at ex
  linarith [dist_triangle (A f y) (c y) (A f x), dist_triangle (c y) (c x) (A f x), near c hcs]

private lemma separate [T2Space Y] {a b : Y} (h : a ≠ b) :
    ∃ f : C(Y, ℝ), ‖f‖ ≤ 1 ∧ f a = -1 ∧ f b = 1 := by
  obtain ⟨g, g0, g1, gv⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.mpr h)
  have at0 : g a = 0 := g0 (mem_singleton a)
  have at1 : g b = 1 := g1 (mem_singleton b)
  let f : C(Y, ℝ) := ⟨fun t ↦ 2 * g t - 1, by fun_prop⟩
  refine ⟨f, (f.norm_le zero_le_one).mpr fun t ↦ ?_, ?_, ?_⟩
  · change |2 * g t - 1| ≤ 1; exact abs_le.mpr ⟨by linarith [(gv t).1], by linarith [(gv t).2]⟩
  · simp [f, at0]
  · norm_num [f, at1]

private lemma local_of_approx [T2Space Y] (p : C(X, Y)) (w : C(X, ℝ))
    (A : C(Y, ℝ) →L[ℝ] C(X, ℝ)) (hA : IsCompactOperator A) {r : ℝ} (bd : ‖op p w - A‖ ≤ r)
    (x : X) (hx : r < |w x|) : ∀ᶠ y in 𝓝 x, p y = p x := by
  let ε := (|w x| - r) / 2
  have pos : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [uniform_at A hA x pos, Metric.tendsto_nhds.mp (w.continuous.tendsto x) ε pos]
    with y near wy
  by_contra h
  obtain ⟨f, hf, fx, fy⟩ := separate (Ne.symm h)
  have err (t : X) : |w t * f (p t) - A f t| ≤ r := by
    calc _ ≤ ‖(op p w - A) f‖ := ((op p w - A) f).norm_coe_le_norm t
         _ ≤ ‖op p w - A‖ * ‖f‖ := (op p w - A).le_opNorm f
         _ ≤ ‖op p w - A‖ := mul_le_of_le_one_right (op p w - A).opNorm_nonneg hf
         _ ≤ r := bd
  have e1 := abs_le.mp (err x); have e2 := abs_le.mp (err y)
  rw [fx, mul_neg_one] at e1; rw [fy, mul_one] at e2
  have hnear := abs_lt.mp (show |A f y - A f x| < ε from near f hf)
  have hwt := abs_lt.mp (show |w y - w x| < ε from wy)
  dsimp [ε] at hnear hwt
  rcases abs_cases (w x) with ⟨eq, _⟩ | ⟨eq, _⟩ <;>
    rw [eq] at hnear hwt hx <;> linarith [e1.1, e1.2, e2.1, e2.2, hnear.1, hnear.2, hwt.1, hwt.2]

/-- **Compact approximation within a fixed error is decided at large weights.**
For a compact space $X$, a compact Hausdorff space $Y$, and continuous $w:X\to\mathbb R$ and
$p:X\to Y$, there exists a compact linear map from $C(Y,\mathbb R)$ to $C(X,\mathbb R)$ within
operator-norm distance $r\ge0$ of weighted composition if and only if $p$ is constant on some
neighborhood of each $x$ with $|w(x)|>r$. The distance bound is non-strict.

Source: proved here. -/
theorem approximation_iff [T2Space Y] (p : C(X, Y)) (w : C(X, ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (∃ A : C(Y, ℝ) →L[ℝ] C(X, ℝ), IsCompactOperator A ∧ ‖op p w - A‖ ≤ r) ↔
      ∀ x, r < |w x| → ∀ᶠ y in 𝓝 x, p y = p x := by
  constructor
  · rintro ⟨A, hA, bd⟩; exact local_of_approx p w A hA bd
  · intro H
    let clip : C(X, ℝ) := ⟨fun x ↦ max (-r) (min r (w x)), by fun_prop⟩
    have clip_bd (x : X) : |clip x| ≤ r := abs_le.mpr
      ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
    refine ⟨op p (w - clip), compact_of_local _ _ (fun x hx ↦ H x ?_), ?_⟩
    · by_contra! h; have a := abs_le.mp h; apply hx
      change w x - max (-r) (min r (w x)) = 0
      rw [min_eq_right a.2, max_eq_right a.1, sub_self]
    · apply ContinuousLinearMap.opNorm_le_bound _ hr; intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg hr (norm_nonneg _))).mpr; intro x
      change |w x * f (p x) - (w x - clip x) * f (p x)| ≤ _
      rw [show w x * f (p x) - (w x - clip x) * f (p x) = clip x * f (p x) by ring, abs_mul]
      exact mul_le_mul (clip_bd x) (f.norm_coe_le_norm _) (abs_nonneg _) hr

/-- **Compact weighted composition requires local constancy only off the zero set.**
Between real continuous-function spaces on compact $X$ and compact Hausdorff $Y$, the operator
with continuous weight $w:X\to\mathbb R$ and continuous symbol $p:X\to Y$ is compact exactly
when $p$ agrees locally with its value at every point where $w$ is nonzero. The symbol may
vary at zeros of the weight.

Source: proved here. -/
theorem compact_iff [T2Space Y] (p : C(X, Y)) (w : C(X, ℝ)) : IsCompactOperator (op p w) ↔
    ∀ x, w x ≠ 0 → ∀ᶠ y in 𝓝 x, p y = p x := by
  refine ⟨fun h x hx ↦ ?_, compact_of_local p w⟩
  exact local_of_approx p w _ h (r := 0) (by rw [sub_self, ContinuousLinearMap.opNorm_zero]) x
    (abs_pos.mpr hx)

/-- **The essential norm of weighted composition is attained by a compact approximant.**
For compact $X$, compact Hausdorff $Y$, a continuous symbol $p:X\to Y$ and a continuous real
weight $w$ on $X$, the least operator-norm distance from weighted composition to a compact
linear map is the supremum of $|w(x)|$ at points where $p$ is not constant on any neighborhood.
Zero is included in the supremum, so a locally constant symbol gives distance zero.

Source: proved here. -/
theorem least_compact_error [T2Space Y] (p : C(X, Y)) (w : C(X, ℝ)) :
    IsLeast {r : ℝ | ∃ A : C(Y, ℝ) →L[ℝ] C(X, ℝ), IsCompactOperator A ∧ ‖op p w - A‖ = r}
      (sSup (insert 0 ((fun x ↦ |w x|) '' {x | ¬ ∀ᶠ y in 𝓝 x, p y = p x}))) := by
  let D := insert 0 ((fun x ↦ |w x|) '' {x | ¬ ∀ᶠ y in 𝓝 x, p y = p x})
  have z : (0 : ℝ) ∈ D := mem_insert ..
  have bounded : BddAbove D := ⟨‖w‖, fun d hd ↦ by
    rcases hd with rfl | ⟨x, _, rfl⟩
    · exact norm_nonneg _
    · exact w.norm_coe_le_norm x⟩
  have lower (A : C(Y, ℝ) →L[ℝ] C(X, ℝ)) (ha : IsCompactOperator A) : sSup D ≤ ‖op p w - A‖ := by
    apply csSup_le ⟨0, z⟩; rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact (op p w - A).opNorm_nonneg
    · exact le_of_not_gt fun h ↦ hx (local_of_approx p w A ha le_rfl x h)
  have nonneg : 0 ≤ sSup D := le_csSup bounded z
  obtain ⟨A, ha, hb⟩ := (approximation_iff p w nonneg).mpr (by
    intro x hx; by_contra h; apply hx.not_ge; apply le_csSup bounded
    exact Or.inr ⟨x, h, rfl⟩)
  exact ⟨⟨A, ha, le_antisymm hb (lower A ha)⟩, fun _ ⟨L, hL, eq⟩ ↦ eq ▸ lower L hL⟩

end MathlibExt.WeightedComposition
