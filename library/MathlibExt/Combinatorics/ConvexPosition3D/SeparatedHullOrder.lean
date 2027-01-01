/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Basic.Real.Basic

/-!
# The order determined by a separated convex hull

In the hull of a point and a set lying strictly below it, the point uniquely maximizes
the separating functional. This gives antisymmetry after an injective projection.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem functional_lt_of_mem_insert_hull (f : E →ᵃ[ℝ] ℝ) {P : Set E} {x y : E}
    (hP : ∀ p ∈ P, f p < f x) (hy : y ∈ convexHull ℝ (insert x P)) (hne : y ≠ x) :
    f y < f x := by
  rcases P.eq_empty_or_nonempty with rfl | hneP
  · simp_all
  rw [convexHull_insert hneP, convexJoin_singleton_left] at hy
  obtain ⟨p, hp, a, b, ha, hb, hab, hxy⟩ := mem_iUnion₂.mp hy
  have hfp : f p < f x := convexHull_min (fun a ha ↦ hP a ha)
    ((convex_Iio (𝕜 := ℝ) (f x)).affine_preimage f) hp
  obtain rfl | hb := hb.eq_or_lt
  · simp_all
  rw [← hxy, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  calc
    a * f x + b * f p < a * f x + b * f x := by gcongr
    _ = f x := by rw [← add_mul, hab, one_mul]

/-- **Convex-hull order across a separating hyperplane.** Let $p:A\to E$ be injective, where
$E$ is a real vector space. Suppose an affine functional is less than $b$ on $P\subseteq E$
and at least $b$ on $p(A)$. On $A$, the relation $u\le v$ defined by
$p(u)\in\operatorname{conv}(P\cup\{p(v)\})$ is a partial order. -/
@[expose, instance_reducible] public def separatedHullOrder {A : Type*} (p : A → E) (P : Set E)
    (hp : Function.Injective p) (f : E →ᵃ[ℝ] ℝ) (b : ℝ) (hP : ∀ z ∈ P, f z < b)
    (hb : ∀ x, b ≤ f (p x)) : PartialOrder A where
  le x y := p x ∈ convexHull ℝ (insert (p y) P)
  le_refl x := subset_convexHull ℝ _ (mem_insert _ _)
  le_trans x y z hxy hyz := convexHull_min
    (insert_subset hyz fun _ hw ↦ subset_convexHull ℝ _ (mem_insert_of_mem _ hw))
    (convex_convexHull ℝ _) hxy
  le_antisymm x y hxy hyx := by
    by_contra hne
    have hlt {i j : A} (h : p i ∈ convexHull ℝ (insert (p j) P)) (hne' : i ≠ j) :=
      functional_lt_of_mem_insert_hull f (fun a ha ↦ (hP a ha).trans_le (hb j)) h (hp.ne hne')
    exact (hlt hxy hne).asymm (hlt hyx (Ne.symm hne))

end MathlibExt.Combinatorics.ConvexPosition3D
