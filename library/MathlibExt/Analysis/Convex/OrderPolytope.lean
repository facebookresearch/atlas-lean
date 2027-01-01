/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Threshold vectors and vertices of order polytopes

The three corners of the planar order triangle correspond to the three upper sets of a
two-element chain. The same description works for finite preorders.
-/

public section

open Set MeasureTheory

namespace OrderPolytope

variable {ι : Type*} [Finite ι]

/-- **A vector in the unit cube belongs to the convex hull of its own threshold vectors.**
Let $x$ have finitely many coordinates, all in $[0,1]$. For $0<t\le1$, form the vector whose
$i$th entry is one when $x_i\ge t$ and zero otherwise. Then $x$ is in the convex hull of these
vectors. Only the threshold vectors of this particular $x$ are used.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.14, p. 19, asks for the convex hull of three points in the plane. The finite-coordinate
threshold representation is derived here. -/
theorem mem_convexHull_thresholds {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    x ∈ convexHull ℝ ((fun t i => if t ≤ x i then (1 : ℝ) else 0) '' Ioc (0 : ℝ) 1) := by
  classical
  let _ := Fintype.ofFinite ι
  let F := fun (t : ℝ) (i : ι) => if t ≤ x i then (1 : ℝ) else 0
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have coord (i : ι) : (fun t => F t i) = (Iic (x i)).indicator (fun _ => (1 : ℝ)) := by
    funext t; by_cases h : t ≤ x i <;> simp [F, indicator, h, mem_Iic]
  have hint (i : ι) : Integrable (fun t => F t i) μ :=
    (coord i) ▸ (integrable_const (μ := μ) (1 : ℝ)).indicator measurableSet_Iic
  have he : (∫ t, F t ∂μ) = x := by
    funext i; rw [eval_integral hint, coord]
    change (∫ t in Ioc (0 : ℝ) 1, (Iic (x i)).indicator (fun _ => (1 : ℝ)) t) = x i
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr (hx i).2,
      setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (hx i).1]; simp
  have hfin : (F '' Ioc 0 1).Finite :=
    (Finite.pi (fun _ : ι => (show ({0, 1} : Set ℝ).Finite by simp))).subset (by
      rintro _ ⟨t, -, rfl⟩; apply mem_univ_pi.mpr; intro i
      by_cases h : t ≤ x i <;> simp [F, h])
  change x ∈ convexHull ℝ (F '' Ioc 0 1)
  rw [← he]
  apply (convex_convexHull ℝ _).integral_mem (hfin.isClosed_convexHull ℝ) _
    (Integrable.of_eval hint)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
    subset_convexHull ℝ _ (mem_image_of_mem F ht)

variable [Preorder ι]

private abbrev feasible := {x : ι → ℝ | Monotone x ∧ ∀ i, x i ∈ Icc (0 : ℝ) 1}
private abbrev binary := {x : ι → ℝ | Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1}

omit [Finite ι] in
private theorem binary_subset : binary (ι := ι) ⊆ feasible := by
  rintro x ⟨hm, h⟩; exact ⟨hm, fun i => by rcases h i with h | h <;> rw [h] <;> norm_num⟩

/-- **The order polytope is the convex hull of upper-set indicators.**
For a finite preordered set, the monotone functions into $[0,1]$, viewed as real-valued vectors,
form the convex hull of all monotone functions with coordinates in $\{0,1\}$. The latter are
exactly the indicators of upper sets.

Source: the two-coordinate chain case is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise 8.1.14, p. 19. The
inequality description of the triangle and the extension to finite preorders are derived here. -/
theorem convexHull_binary_eq :
    convexHull ℝ {x : ι → ℝ | Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1} =
      {x : ι → ℝ | Monotone x ∧ ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  change convexHull ℝ binary = feasible
  have hconv : Convex ℝ (feasible (ι := ι)) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.1 hij) hb), fun i => ?_⟩
    exact (convex_Icc (0 : ℝ) 1) (hx.2 i) (hy.2 i) ha hb hab
  refine Subset.antisymm (convexHull_min binary_subset hconv) ?_
  rintro x ⟨hm, hx⟩
  apply convexHull_mono _ (mem_convexHull_thresholds hx)
  rintro _ ⟨t, -, rfl⟩; constructor
  · intro i j hij; by_cases h : t ≤ x i
    · simp [h, h.trans (hm hij)]
    · by_cases h' : t ≤ x j <;> simp [h, h']
  · intro i; by_cases h : t ≤ x i <;> simp [h]

/-- **Extreme points of the order polytope.**
For a finite preordered set, a point of the polytope of monotone real functions with values in
$[0,1]$ is extreme if and only if it is the indicator of an upper set: each coordinate is
zero or one and the values are monotone.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.14, p. 19, poses the planar convex-hull problem. The classification of extreme points for
finite preorders is derived here. -/
theorem extremePoints_eq_binary :
    ({x : ι → ℝ | Monotone x ∧ ∀ i, x i ∈ Icc (0 : ℝ) 1}).extremePoints ℝ =
      {x : ι → ℝ | Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1} := by
  change (feasible (ι := ι)).extremePoints ℝ = binary
  apply Subset.antisymm
  · have he : convexHull ℝ binary = feasible (ι := ι) := convexHull_binary_eq
    rw [← he]; exact extremePoints_convexHull_subset
  · intro x hx
    have hsub : feasible (ι := ι) ⊆ univ.pi (fun _ : ι => Icc (0 : ℝ) 1) :=
      fun _ h => mem_univ_pi.mpr h.2
    apply inter_extremePoints_subset_extremePoints_of_subset hsub ⟨binary_subset hx, ?_⟩
    rw [extremePoints_pi]; apply mem_univ_pi.mpr; intro i
    rw [extremePoints_Icc zero_le_one]; exact hx.2 i

end OrderPolytope
