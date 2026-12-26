/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MathlibExt.Geometry.Euclidean.RadicalAxis

/-!
# The radical center of three circles

Any point on two axes has equal power for all three circles. The directions of the axes
are orthogonal to the lines of centers. We derive the exact classification by collinearity
from these facts. Noncollinear centers give complementary directions in the plane.
For collinear centers the directions agree, so a common point forces the axes to coincide.

## References

* [K. S. Kedlaya, *Geometry Unbound* (2006, §6.2, pp. 48–49, Theorem 6.2.1)][kedlaya2006geometry]
* [Y. Zhao, *Power of a point* (Trinity Training 2011, Theorem 3)][zhao2011power]

Both references give the equal-power argument. The verification notes in the original
theorem docstring are retained from the target statement.
-/

open scoped InnerProductSpace

namespace EuclideanGeometry.Sphere

/-- **Radical center theorem.** Let three circles in a two-dimensional real inner product space
have pairwise distinct centers and positive radii. For each pair, the radical axis is the set of
points of equal power, where power is squared distance to the center minus squared radius.
If the centers are not collinear, exactly one point belongs to all three axes. If the centers
are collinear, the axes are either pairwise disjoint or all equal. Positivity restricts the
statement to ordinary circles even though the power formula allows signed radii.

Source: [K. S. Kedlaya, *Geometry Unbound* (17 January 2006, Theorem 6.2.1 and Corollary
6.2.2)][kedlaya2006geometry] (not read; unverified);
[R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and
the Circle* (1929, §46, pp. 32–33)][johnson1929modern] (not read; unverified);
[Y. Zhao, *Power of a point* (Trinity Training 2011, Theorem 3)][zhao2011power]
(not read; unverified); [*Radical axis*](https://en.wikipedia.org/wiki/Radical_axis), Wikipedia,
section Radical center of three circles (not read; unverified). -/
public theorem radicalCenter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (_hdim : Module.finrank ℝ E = 2) (s t u : Sphere E)
    (_hst : s.center ≠ t.center) (_htu : t.center ≠ u.center) (_hus : u.center ≠ s.center)
    (_hs : 0 < s.radius) (_ht : 0 < t.radius) (_hu : 0 < u.radius) :
    let L₁₂ : Set E := radicalAxis s t
    let L₂₃ : Set E := radicalAxis t u
    let L₃₁ : Set E := radicalAxis u s
    (¬ Collinear ℝ {s.center, t.center, u.center} →
      ∃! x : E, x ∈ L₁₂ ∧ x ∈ L₂₃ ∧ x ∈ L₃₁) ∧
    (Collinear ℝ {s.center, t.center, u.center} →
      (Disjoint L₁₂ L₂₃ ∧ Disjoint L₂₃ L₃₁ ∧ Disjoint L₃₁ L₁₂) ∨
      (L₁₂ = L₂₃ ∧ L₂₃ = L₃₁)) := by
  intro L₁₂ L₂₃ L₃₁
  have third {a b c : Sphere E} (hab : a.center ≠ b.center) (hbc : b.center ≠ c.center)
      (hca : c.center ≠ a.center) {x : E} (hx : x ∈ radicalAxis a b)
      (hy : x ∈ radicalAxis b c) : x ∈ radicalAxis c a :=
    (mem_radicalAxis_iff hca x).mpr
      (((mem_radicalAxis_iff hab x).mp hx).trans ((mem_radicalAxis_iff hbc x).mp hy)).symm
  have dir (a b : Sphere E) :
      (radicalAxis a b).direction = (vectorSpan ℝ ({a.center, b.center} : Set E))ᗮ := by
    rw [direction_radicalAxis, vectorSpan_pair_rev]
    rfl
  constructor
  · intro hc
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ _hdim
    have htop : vectorSpan ℝ ({s.center, t.center, u.center} : Set E) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      refine (Submodule.finrank_le _).antisymm ?_
      rw [_hdim]
      exact Nat.lt_of_not_ge (mt collinear_iff_finrank_le_one.mpr hc)
    have hd : Disjoint (radicalAxis s t).direction (radicalAxis t u).direction := by
      have hu : ({s.center, t.center} ∪ {t.center, u.center} : Set E) =
          {s.center, t.center, u.center} := by
        ext x
        simp
        tauto
      rw [disjoint_iff, dir, dir, Submodule.inf_orthogonal,
        ← AffineSubspace.vectorSpan_union_of_mem_of_mem ℝ
          (show t.center ∈ ({s.center, t.center} : Set E) by simp) (by simp),
        hu, htop, Submodule.top_orthogonal_eq_bot]
    have hcomp : IsCompl (radicalAxis s t).direction (radicalAxis t u).direction := by
      refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩
      rw [_hdim, finrank_direction_radicalAxis _hdim _hst, finrank_direction_radicalAxis _hdim _htu]
    have hne (a b : Sphere E) : (radicalAxis a b : Set E).Nonempty := by
      rw [radicalAxis_eq_mk']
      exact ⟨radicalAxisPoint a b, AffineSubspace.self_mem_mk' _ _⟩
    obtain ⟨x, hx⟩ : ∃ x : E, L₁₂ ∩ L₂₃ = {x} :=
      AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl (hne s t) (hne t u) hcomp
    have hmem : x ∈ L₁₂ ∩ L₂₃ := hx.symm ▸ Set.mem_singleton x
    refine ⟨x, ⟨hmem.1, hmem.2, third _hst _htu _hus hmem.1 hmem.2⟩, ?_⟩
    rintro y ⟨hy, hy', _⟩
    exact Set.mem_singleton_iff.mp (hx ▸ (show y ∈ L₁₂ ∩ L₂₃ from ⟨hy, hy'⟩))
  · intro hc
    by_cases h : Disjoint L₁₂ L₂₃
    · left
      refine ⟨h, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
      · intro x hx hy
        exact Set.disjoint_left.mp h (third _htu _hus _hst hx hy) hx
      · intro x hx hy
        exact Set.disjoint_left.mp h hy (third _hus _hst _htu hx hy)
    · right
      obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
      have hz := third _hst _htu _hus hx hy
      have hdir {a b : Sphere E} (ha : a.center ∈ ({s.center, t.center, u.center} : Set E))
          (hb : b.center ∈ ({s.center, t.center, u.center} : Set E)) (hab : a.center ≠ b.center) :
          (radicalAxis a b).direction =
            (vectorSpan ℝ ({s.center, t.center, u.center} : Set E))ᗮ := by
        rw [dir, ← direction_affineSpan, hc.affineSpan_eq_of_ne ha hb hab, direction_affineSpan]
      have h₁ := hdir (by simp) (by simp) _hst
      have h₂ := hdir (by simp) (by simp) _htu
      have h₃ := hdir (by simp) (by simp) _hus
      have e₁ := AffineSubspace.ext_of_direction_eq (h₁.trans h₂.symm) ⟨x, hx, hy⟩
      have e₂ := AffineSubspace.ext_of_direction_eq (h₂.trans h₃.symm) ⟨x, hy, hz⟩
      exact ⟨congrArg SetLike.coe e₁, congrArg SetLike.coe e₂⟩

end EuclideanGeometry.Sphere
