/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.ConvexPosition3D.CupSupport

/-!
# Lifting the interior vertices of a planar cup

If the protecting set is strictly above each projected edge, each interior vertex has an
affine functional strictly smaller there than on the protecting set and the other vertices.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Protected interior vertices of a cup.** Let $v_0,\ldots,v_{n+1}$ be points with real affine
coordinates $x,y$, with strictly increasing $x$-coordinates and strictly increasing successive
edge slopes $s_j$. If every point of $P$ lies strictly above each of these edge lines in the
projection, the interior $n$ vertices are distinct and none belongs to the convex hull of $P$
together with the remaining interior vertices. -/
public theorem protected_interior_of_cup {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : ℕ → E) (X Y : E →ᵃ[ℝ] ℝ) (P : Set E) (s : ℕ → ℝ)
    (hx : ∀ j ≤ n, X (v j) < X (v (j + 1))) (hs : ∀ j < n, s j < s (j + 1))
    (he : ∀ j ≤ n, Y (v (j + 1)) - Y (v j) = s j * (X (v (j + 1)) - X (v j)))
    (hP : ∀ j ≤ n, ∀ z ∈ P, Y (v j) - s j * X (v j) < Y z - s j * X z) :
    ∃ S : Finset E, S.card = n ∧ (∀ z ∈ S, ∃ j < n, z = v (j + 1)) ∧
      ∀ z ∈ S, z ∉ convexHull ℝ (P ∪ ((S : Set E) \ {z})) := by
  classical
  have support (i : ℕ) (hi : i < n) : ∃ f : E →ᵃ[ℝ] ℝ,
      (∀ j ≤ n + 1, j ≠ i + 1 → f (v (i + 1)) < f (v j)) ∧ ∀ z ∈ P, f (v (i + 1)) < f z := by
    let u := (s i + s (i + 1)) / 2
    refine ⟨Y - u • X, ?_, ?_⟩
    · exact cup_strict_min (X ∘ v) (Y ∘ v) s hx hs he hi
        (by dsimp [u]; linarith [hs i hi]) (by dsimp [u]; linarith [hs i hi])
    · intro z hz
      change Y (v (i + 1)) - u * X (v (i + 1)) < Y z - u * X z
      dsimp [u]
      linarith only [he i hi.le, hP i hi.le z hz, hP (i + 1) hi z hz]
  let S := (Finset.range n).image (fun j ↦ v (j + 1))
  have mem {z} (hz : z ∈ S) : ∃ j < n, z = v (j + 1) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  refine ⟨S, ?_, fun _ ↦ mem, ?_⟩
  · rw [show S.card = (Finset.range n).card from Finset.card_image_of_injOn ?_, Finset.card_range]
    intro i hi j hj heq
    by_contra hne
    obtain ⟨f, hf, _⟩ := support i (Finset.mem_range.mp hi)
    have hlt := hf (j + 1) (by have hj' := Finset.mem_range.mp hj; omega) (by omega)
    exact hlt.ne (congrArg f heq)
  · intro z hz hbad
    obtain ⟨i, hi, rfl⟩ := mem hz
    obtain ⟨f, hf, hP'⟩ := support i hi
    refine (lt_irrefl (f (v (i + 1)))) (convexHull_min ?_
      ((convex_Ioi (𝕜 := ℝ) (f (v (i + 1)))).affine_preimage f) hbad)
    rintro w (hw | ⟨hw, hne⟩)
    · exact hP' w hw
    · obtain ⟨j, hj, rfl⟩ := mem hw
      exact hf (j + 1) (by omega) (fun heq ↦ hne (congrArg v heq))

end MathlibExt.Combinatorics.ConvexPosition3D
