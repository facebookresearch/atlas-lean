/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Data.Set.Card

/-!
# Boundary lattice points under dilation

For a convex lattice polygon $P$ with nonempty interior, the boundary of the dilate $nP$ contains
$n$ times as many lattice points as the boundary of $P$.

As in `MetaMathlibExt.pick_convex_lattice_polygon`, the polygon is spanned, as a convex hull, by a
finite set of points of $\mathbb{Z}^2$, and lattice points are counted with `Set.ncard`.
-/

namespace WantedExt.Geometry.BoundaryCountUnderDilationWanted

open scoped Pointwise

/-- **Boundary lattice points under dilation.** Let $V \subset \mathbb{Z}^2$ be a finite set of
lattice points whose convex hull $P \subset \mathbb{R}^2$ has nonempty interior, so that $P$ is a
closed convex polygon with vertices in $\mathbb{Z}^2$, and let $B$ count the lattice points lying on
$\partial P$. Then for each integer $n \ge 1$, the boundary of the dilate
$nP = \{nx : x \in P\}$ contains exactly $nB$ lattice points.

Source: [M. Beck and S. Robins, *Computing the Continuous Discretely* (§2.6, Theorem 2.9 and its
proof, pp. 42–43; Chapter 2, Exercise 2.26, p. 56)][beck2020ccd]. -/
public theorem_wanted ncard_lattice_frontier_smul (vertices : Finset (Fin 2 → ℤ)) :
    let P : Set (Fin 2 → ℝ) :=
      convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ)))
    (interior P).Nonempty → ∀ n : ℕ, 0 < n →
      Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ frontier ((n : ℝ) • P)} =
        n * Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ frontier P}

/-! ### Examples -/

-- The hypotheses can be met: the four corners of the unit square span a convex hull with
-- nonempty interior.
example :
    (interior (convexHull ℝ ((fun z i => (z i : ℝ)) ''
      (({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) :
        Set (Fin 2 → ℤ))))).Nonempty := by
  set s : Set (Fin 2 → ℝ) := (fun z i => (z i : ℝ)) ''
    (({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))
  have h0 : (0 : Fin 2 → ℝ) ∈ s :=
    ⟨![0, 0], by simp, by ext i; fin_cases i <;> simp⟩
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ s :=
    ⟨![1, 0], by simp, by ext i; fin_cases i <;> simp⟩
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ s :=
    ⟨![0, 1], by simp, by ext i; fin_cases i <;> simp⟩
  rw [(convex_convexHull ℝ s).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
      ⟨0, h0⟩]
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x = x 0 • ((![1, 0] : Fin 2 → ℝ) -ᵥ 0) + x 1 • ((![0, 1] : Fin 2 → ℝ) -ᵥ 0) := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h1 h0))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h2 h0))

-- At `n = 1` the conclusion holds for every finite set of lattice points.
example (vertices : Finset (Fin 2 → ℤ)) :
    Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ frontier (((1 : ℕ) : ℝ) •
      convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ))))} =
      1 * Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈
        frontier (convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ))))} := by
  simp

-- The hypothesis `0 < n` is needed: for a nonempty set of lattice points and `n = 0`, the dilate
-- is the origin, one lattice point, while `n * B = 0`.
example (vertices : Finset (Fin 2 → ℤ)) (hV : vertices.Nonempty) :
    Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ frontier (((0 : ℕ) : ℝ) •
      convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ))))} ≠
      0 * Set.ncard {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈
        frontier (convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ))))} := by
  have hne : (convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ)))).Nonempty :=
    ((Finset.coe_nonempty.2 hV).image _).convexHull
  have hset : {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ frontier (((0 : ℕ) : ℝ) •
      convexHull ℝ ((fun z i => (z i : ℝ)) '' (vertices : Set (Fin 2 → ℤ))))} = {0} := by
    rw [Nat.cast_zero, Set.zero_smul_set hne, ← Set.singleton_zero, frontier, closure_singleton,
      interior_singleton, Set.sdiff_empty]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simpa using congrFun h i
    · rintro rfl
      funext i
      simp
  rw [hset, Set.ncard_singleton, zero_mul]
  exact one_ne_zero

end WantedExt.Geometry.BoundaryCountUnderDilationWanted
