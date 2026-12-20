/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Which directions detect continuity of an angular profile?

For functions constant on each punctured line through zero, differentiability along a line
means that its value agrees with the value at zero. If the function is continuous away from
zero, the good directions therefore form a closed cone invariant under both signs. Conversely,
distance to such a cone divided by the norm realizes the cone as the exact set of good
directions. This gives a sharp density test for a family of probes.
-/

public section

open Metric Filter Set
open scoped Topology

namespace DirectionalTestCones

section Lines

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

private theorem value_of_continuous_line [TopologicalSpace F] [T2Space F] {f : E → F}
    (hf : ∀ t : 𝕜, t ≠ 0 → ∀ x, f (t • x) = f x)
    (v : E) (hc : ContinuousAt (fun t : 𝕜 => f (t • v)) 0) : f v = f 0 := by
  have he : (fun t : 𝕜 => f (t • v)) =ᶠ[𝓝[≠] 0] fun _ => f v := by
    filter_upwards [self_mem_nhdsWithin] with t ht using hf t ht v
  simpa only [zero_smul] using tendsto_nhds_unique he.tendsto hc.continuousWithinAt.tendsto

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Line derivatives at the vertex of a degree-zero homogeneous function.**
Let $E$ be a vector space and $F$ a normed space over a nontrivially normed field $K$.
Suppose $f:E\to F$ satisfies $f(tx)=f(x)$ for every nonzero scalar $t$. At zero, $f$ has
line derivative $b$ in direction $v$ exactly when $f(v)=f(0)$ and $b=0$.

Source: proved here. -/
theorem line_iff {f : E → F} (hf : ∀ t : 𝕜, t ≠ 0 → ∀ x, f (t • x) = f x) (v : E) (b : F) :
    HasLineDerivAt 𝕜 f b 0 v ↔ f v = f 0 ∧ b = 0 := by
  change HasDerivAt (fun t : 𝕜 => f (0 + t • v)) b 0 ↔ _
  simp only [zero_add]
  have const (h : f v = f 0) : (fun t : 𝕜 => f (t • v)) = fun _ => f 0 := by
    funext t; by_cases ht : t = 0
    · simp [ht]
    · exact (hf _ ht _).trans h
  constructor
  · intro h
    have h0 := value_of_continuous_line hf v h.continuousAt
    rw [const h0] at h; exact ⟨h0, h.unique (hasDerivAt_const ..)⟩
  · rintro ⟨h, rfl⟩; rw [const h]; exact hasDerivAt_const ..

private theorem diff_iff {f : E → F} (hf : ∀ t : 𝕜, t ≠ 0 → ∀ x, f (t • x) = f x) (v : E) :
    LineDifferentiableAt 𝕜 f 0 v ↔ f v = f 0 := by
  constructor
  · intro h; exact ((line_iff hf v _).mp h.hasLineDerivAt).1
  · intro h; exact ((line_iff hf v 0).mpr ⟨h, rfl⟩).lineDifferentiableAt

end Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Realizing a closed cone as the exact set of differentiable directions.**
Let $C$ be a closed subset of a real normed space containing zero and invariant under all
real scalar multiplications. Set $f(0)=0$ and $f(x)=\operatorname{dist}(x,C)/\|x\|$ for
$x\ne0$. Then $0\le f\le1$, $f$ is continuous off zero and constant on punctured lines, and
its line derivative at zero exists in direction $v$ if and only if $v\in C$.

Source: proved here. -/
theorem distance_profile {C : Set E} (hc : IsClosed C) (h0 : (0 : E) ∈ C)
    (hm : ∀ (t : ℝ) (x : E), x ∈ C → t • x ∈ C) :
    let f (x : E) := infDist x C / ‖x‖
    (∀ x, f x ∈ Icc 0 1) ∧ ContinuousOn f {0}ᶜ ∧
      (∀ t : ℝ, t ≠ 0 → ∀ x, f (t • x) = f x) ∧
      (∀ v, LineDifferentiableAt ℝ f 0 v ↔ v ∈ C) := by
  intro f
  have bound (x : E) : infDist x C ≤ ‖x‖ := by simpa only [dist_zero_right] using
    (infDist_le_dist_of_mem (x := x) h0)
  have hs (t : ℝ) (ht : t ≠ 0) (x : E) : f (t • x) = f x := by
    open scoped Pointwise in
    have he : t • C = C := Subset.antisymm (smul_set_subset_iff.mpr (fun _ hx => hm t _ hx))
      (fun y hy => ⟨t⁻¹ • y, hm _ _ hy, smul_inv_smul₀ ht y⟩)
    have hd := infDist_smul₀ t C x
    rw [he] at hd; exact (congrArg₂ (· / ·) hd (norm_smul t x)).trans
      (mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht))
  refine ⟨fun x => ⟨div_nonneg infDist_nonneg (norm_nonneg _), ?_⟩,
    (continuous_infDist_pt C).continuousOn.div continuous_norm.continuousOn
      (fun x hx => norm_ne_zero_iff.mpr hx), hs, fun v => ?_⟩
  · by_cases hx : x = 0
    · simp [f, hx]
    · exact (div_le_one (norm_pos_iff.mpr hx)).mpr (bound x)
  · rw [diff_iff hs]; by_cases hv : v = 0
    · simp [hv, h0]
    · simp [f, div_eq_zero_iff, hv, ← hc.mem_iff_infDist_zero ⟨0, h0⟩]

/-- **A family of line tests determines continuity exactly when its lines are dense.**
Let $S$ be any set of vectors in a real normed space $E$. The following are equivalent:
every function $f : E \to \mathbb{R}$ that is continuous on $E \setminus \{0\}$, satisfies
$f(tx) = f(x)$ for all real $t \ne 0$ and all $x$, and has a line derivative at zero in every
direction from $S$ is continuous at zero; and the set consisting of zero and all real multiples
$tv$ with $v \in S$ is dense in $E$.

Source: proved here. -/
theorem determining_iff (S : Set E) :
    (∀ f : E → ℝ, ContinuousOn f {0}ᶜ → (∀ t : ℝ, t ≠ 0 → ∀ x, f (t • x) = f x) →
      (∀ v ∈ S, LineDifferentiableAt ℝ f 0 v) → ContinuousAt f 0) ↔
    Dense (insert 0 {x : E | ∃ (v : E) (_ : v ∈ S) (t : ℝ), t • v = x}) := by
  let D := insert (0 : E) {x : E | ∃ (v : E) (_ : v ∈ S) (t : ℝ), t • v = x}
  have h0 : (0 : E) ∈ D := mem_insert ..
  have hin (v : E) (hv : v ∈ S) : v ∈ D := Or.inr ⟨v, hv, 1, one_smul _ _⟩
  constructor
  · intro test
    have hmap (t : ℝ) : MapsTo (t • ·) D D := by
      rintro _ (rfl | ⟨v, hv, a, rfl⟩)
      · simpa only [smul_zero] using h0
      · exact Or.inr ⟨v, hv, t * a, mul_smul ..⟩
    obtain ⟨_, hc, hs, hd⟩ := distance_profile (C := closure D) isClosed_closure (subset_closure h0)
      (fun t => (hmap t).closure (continuous_const.smul continuous_id))
    have ht := test _ hc hs (fun v hv => (hd v).mpr (subset_closure (hin v hv)))
    intro x; apply (hd x).mp; apply (diff_iff hs x).mpr
    apply value_of_continuous_line hs x
    apply ContinuousAt.comp_of_eq ht (continuous_id.smul continuous_const).continuousAt
    simp
  · intro dense f hc hs hd
    let C := {x | f x = f 0}
    have hC : IsClosed C := by
      rw [← isOpen_compl_iff]
      have he : Cᶜ = ({0} : Set E)ᶜ ∩ f ⁻¹' ({f 0} : Set ℝ)ᶜ := by
        ext x; simp [C]
      rw [he]; exact hc.isOpen_inter_preimage isClosed_singleton.isOpen_compl
        isClosed_singleton.isOpen_compl
    have hsub : D ⊆ C := by
      rintro _ (rfl | ⟨v, hv, t, rfl⟩)
      · rfl
      · by_cases ht : t = 0
        · simp [ht, C]
        · exact (hs _ ht _).trans ((diff_iff hs v).mp (hd v hv))
    have hconst : f = fun _ => f 0 := funext fun x => closure_minimal hsub hC (dense x)
    exact hconst ▸ continuousAt_const

end DirectionalTestCones
