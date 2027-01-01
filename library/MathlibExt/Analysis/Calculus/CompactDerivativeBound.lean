/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# A derivative bound on a compact subset of an open domain

When the segment between two distant points leaves the domain, the mean value inequality need
not apply to that pair. For nearby pairs in a compact subset, the radius of a ball inside the
domain can be chosen uniformly. The image diameter controls all other pairs.
-/

public section

open Set Metric Bornology

namespace CompactDerivativeBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} {f : E → F} {M r : ℝ}

private theorem bound_near (ht : cthickening r K ⊆ U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) (hM : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M)
    {x y : E} (hx : x ∈ K) (hd : dist y x ≤ r) : dist (f y) (f x) ≤ M * dist y x := by
  have hs : closedBall x r ⊆ U := fun z hz => ht (mem_cthickening_of_dist_le z x r K hx hz)
  simpa only [dist_eq_norm] using (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf z (hs hz)) (fun z hz => hM z (hs hz))
    (mem_closedBall_self (dist_nonneg.trans hd)) hd

/-- **Uniform radius for the original mean value bound near a compact set.**
Let $K$ be a compact subset of an open set $U$ in a real normed space. Let $f$ map into a real
normed space and be differentiable at every point of $U$, with $\|Df\|\le M$ there. There is
$r>0$ such that $\|f(y)-f(x)\|\le M\|y-x\|$ whenever $x\in K$ and $\|y-x\|\le r$. The point
$y$ need not be in $K$.

Source: The compact-set Lipschitz problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise 8.4.10, p. 50. This
uniform-radius estimate with the original bound for nearby pairs in normed spaces is derived
here. -/
theorem exists_uniform_radius (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) (hM : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y x ≤ r → dist (f y) (f x) ≤ M * dist y x := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨r, hr, fun _ hx _ hxy => bound_near hsub hf hM hx hxy⟩

/-- **An explicit Lipschitz bound on a set with a uniform neighbourhood.**
Suppose $K$ lies in a real normed space and its closed $r$-neighbourhood is contained in $U$
for $r>0$. Let $f$ be differentiable at each point of $U$ with $\|Df\|\le M$ there. Suppose
$f(K)$ is bounded in its real normed target, and write $D$ for its diameter. For every
$x,y\in K$ one has $\|f(y)-f(x)\|\le\max(M,D/r)\|y-x\|$.

Source: The existence of a Lipschitz bound on a compact subset of a Euclidean open domain is
posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.10, p. 50. The explicit constant and the uniform-neighbourhood version
without compactness in real normed spaces are derived here. -/
theorem dist_le_max_derivative_or_diameter (hr : 0 < r) (ht : cthickening r K ⊆ U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) (hM : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M)
    (hb : IsBounded (f '' K)) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    dist (f y) (f x) ≤ max M (diam (f '' K) / r) * dist y x := by
  rcases le_or_gt (dist y x) r with hd | hd
  · exact (bound_near ht hf hM hx hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · calc
      _ ≤ diam (f '' K) := dist_le_diam_of_mem hb (mem_image_of_mem f hy) (mem_image_of_mem f hx)
      _ = (diam (f '' K) / r) * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (diam (f '' K) / r) * dist y x := mul_le_mul_of_nonneg_left hd.le
        (div_nonneg diam_nonneg hr.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

/-- **Lipschitz continuity on compact subsets from a bound on the derivative.**
Let $U$ be an open set in a real normed space and $K\subseteq U$ compact. If $f$ with values in
a real normed space is differentiable on $U$ and $\|Df(z)\|\le M$ for every $z\in U$, there is
a real $M'\ge M$ such that $\|f(x)-f(y)\|\le M'\|x-y\|$ for every $x,y\in K$. Neither $U$ nor
$K$ must be convex or connected, and continuity of the derivative is not assumed.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.10, p. 50, for Euclidean domain and target. The real normed-space statement
is derived here. -/
theorem exists_lipschitz_bound_on_compact (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    (hM : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M' : ℝ, M ≤ M' ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ M' * ‖x - y‖ := by
  obtain ⟨r, hr, ht⟩ := hK.exists_cthickening_subset_open hU hKU
  have hb := (hK.image_of_continuousOn (hf.continuousOn.mono hKU)).isBounded
  refine ⟨max M (diam (f '' K) / r), le_max_left .., fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using dist_le_max_derivative_or_diameter hr ht
    (fun z hz => (hf z hz).differentiableAt (hU.mem_nhds hz)) hM hb hy hx

end CompactDerivativeBound
