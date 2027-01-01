/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Angle bound of a Euclidean point set

Taking the infimum of the admissible bounds avoids assuming that some triple realizes the
largest angle. The set of bounds always contains `π`, even when there are no triples.
-/

@[expose] public section

namespace WantedExt.Geometry.AngleBoundWanted

/-- **Angle bound of a Euclidean point set.** For any $A \subseteq \mathbb{R}^d$, finite or
infinite, $\angle A$ is the least $\theta \in [0,\pi]$ bounding $\angle xyz$ from above for
all ordered triples of distinct points $x,y,z \in A$. The angle at $y$ between the rays to
$x$ and $z$ is unoriented. If $A$ has fewer than three points, its angle bound is zero.

Source: [T. Lim and R. J. McCann, *On the Cardinality of Sets in $\mathbb{R}^d$ Obeying a
Slightly Obtuse Angle Bound* (Definition 1.1, p. 1)][limMcCann2022angle] (not read; unverified). -/
noncomputable def angleBound {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    {θ : ℝ // 0 ≤ θ ∧ θ ≤ Real.pi ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
        EuclideanGeometry.angle x y z ≤ θ) ∧
      (∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
          EuclideanGeometry.angle x y z ≤ φ) → θ ≤ φ)} := by
  let bounds := {θ : ℝ | 0 ≤ θ ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
    EuclideanGeometry.angle x y z ≤ θ}
  have hπ : Real.pi ∈ bounds :=
    ⟨Real.pi_pos.le, fun x _ y _ z _ _ _ _ => EuclideanGeometry.angle_le_pi x y z⟩
  have hb : BddBelow bounds := ⟨0, fun _ h => h.1⟩
  refine ⟨sInf bounds, le_csInf ⟨_, hπ⟩ (fun _ h => h.1), csInf_le hb hπ, ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    exact le_csInf ⟨_, hπ⟩ fun _ h => h.2 x hx y hy z hz hxy hyz hxz
  · intro φ hφ _ h
    exact csInf_le hb ⟨hφ, h⟩

end WantedExt.Geometry.AngleBoundWanted
