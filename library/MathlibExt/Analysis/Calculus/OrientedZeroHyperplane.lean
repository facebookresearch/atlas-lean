/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# The signs on the two sides of a zero hyperplane

One positive transverse derivative provides sample values on opposite sides. Continuity off the
hyperplane and the absence of other zeros then propagate the two signs over the entire open
half-spaces.
-/

public section

open Set Filter
open scoped Topology Gradient

namespace OrientedZeroHyperplane

/-- **A transverse derivative orients the zero hyperplane of a function continuous off it.**
Suppose $f:E\to\mathbb R$ is a function on a real topological vector space that is continuous
off the kernel of a continuous linear functional $L$, vanishes at $0$, and has all its zeros in
$\ker L$. If for some $v$ with $L(v)>0$ the restriction $t\mapsto f(tv)$ has strictly positive
derivative at zero, then $f$ is positive throughout $L>0$ and negative throughout $L<0$. No norm
on $E$, no continuity of $f$ on $\ker L$, and no differentiability of $f$ beyond the one line
derivative is required. The case of a continuous $f$ on a normed space whose zero set is exactly
$\ker L$ is the special case where $f$ is continuous and $f(z)=0\iff L(z)=0$.

Source: The Euclidean plane case with prescribed gradient is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.8, p. 45. The
functional formulation for real topological vector spaces using a single line derivative is
derived here. -/
theorem signs_on_half_spaces {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f : E → ℝ} (L : E →L[ℝ] ℝ) (hf : ContinuousOn f {z | L z ≠ 0})
    (hzero : ∀ z, f z = 0 → L z = 0) (h0 : f 0 = 0)
    {v : E} {d : ℝ} (hv : 0 < L v) (hD : HasDerivAt (fun t : ℝ => f (t • v)) d 0)
    (hd : 0 < d) : (∀ z, 0 < L z → 0 < f z) ∧ ∀ z, L z < 0 → f z < 0 := by
  have H := MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hD hd
  simp only [zero_smul, h0] at H
  obtain ⟨hp, hn⟩ := H
  have hP : IsPreconnected {z | 0 < L z} :=
    (convex_halfSpace_gt L.toLinearMap.isLinear 0).isPreconnected
  have hN : IsPreconnected {z | L z < 0} :=
    (convex_halfSpace_lt L.toLinearMap.isLinear 0).isPreconnected
  constructor
  · intro z hzpos
    have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hft⟩ := (hside.and hp).exists
    have hlt : 0 < L (t • v) := by rw [map_smul, smul_eq_mul]; exact mul_pos ht hv
    by_contra! hle
    obtain ⟨w, hw, hw₀⟩ := hP.intermediate_value hzpos hlt
      (hf.mono fun w (hw : 0 < L w) => hw.ne')
      (show (0 : ℝ) ∈ Icc (f z) (f (t • v)) from ⟨hle, hft.le⟩)
    exact (show 0 < L w from hw).ne' (hzero w hw₀)
  · intro z hzneg
    have hside : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hft⟩ := (hside.and hn).exists
    have hlt : L (t • v) < 0 := by rw [map_smul, smul_eq_mul]; exact mul_neg_of_neg_of_pos ht hv
    by_contra! hle
    obtain ⟨w, hw, hw₀⟩ := hN.intermediate_value hlt hzneg
      (hf.mono fun w (hw : L w < 0) => hw.ne)
      (show (0 : ℝ) ∈ Icc (f (t • v)) (f z) from ⟨hft.le, hle⟩)
    exact (show L w < 0 from hw).ne (hzero w hw₀)

/-- **Positive above and negative below the horizontal zero line.**
Suppose $f:\mathbb R^2\to\mathbb R$ is continuous off the line $y=0$, $f(x,y)=0$ exactly when
$y=0$, and $\nabla f(0,0)=(0,1)$. Then $f(x,y)>0$ whenever $y>0$, and $f(x,y)<0$ whenever
$y<0$. Differentiability is needed only at the origin, and it follows from the gradient
hypothesis (a function that is not differentiable at a point has gradient $0$ there in Mathlib).
The exercise's setting, $f$ differentiable everywhere, is the special case.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.8, p. 45. -/
theorem signs_of_vertical_gradient {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f {p | p 1 ≠ 0})
    (hz : ∀ p, f p = 0 ↔ p 1 = 0) (hg : ∇ f 0 = EuclideanSpace.single 1 1) :
    (∀ p, 0 < p 1 → 0 < f p) ∧ ∀ p, p 1 < 0 → f p < 0 := by
  have hf0 : DifferentiableAt ℝ f 0 := by
    by_contra h
    have h' := gradient_eq_zero_of_not_differentiableAt h
    rw [hg] at h'
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h'
    simp at this
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv : v 1 = 1 := by simp [v]
  have hder : fderiv ℝ f 0 v = 1 := by
    rw [← inner_gradient_left, hg, EuclideanSpace.inner_single_left]; simp [hv]
  have hD := hf0.hasFDerivAt.hasLineDerivAt v
  rw [hder] at hD
  apply signs_on_half_spaces (EuclideanSpace.proj 1) hf (fun p => (hz p).mp)
    ((hz 0).mpr rfl) (v := v) (d := 1)
  · change 0 < v 1; rw [hv]; exact zero_lt_one
  · simpa only [HasLineDerivAt, zero_add] using hD
  · exact zero_lt_one

end OrientedZeroHyperplane
