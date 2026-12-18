/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Centres of star-shaped complements of cones

A segment from a point to its negative passes through the cone vertex. This forces the
negative of any star centre of the complement into the cone. Conversely, the cone operations
show this necessary condition suffices for a point outside the cone.
-/

public section

open Set Complex

namespace ConeComplementCenters

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Star centres of the complement of a cone.**
Let $C$ be a subset of a real vector space containing $0$ and closed under addition and
nonnegative real scaling, with nonempty complement. The complement is star-shaped at $c$ if
and only if $c\notin C$ and $-c\in C$. The cone need not be closed in any topology.

Source: The case of a slit plane is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.5, p. 89. The
criterion for arbitrary cones containing their vertex is derived here. -/
theorem starConvex_compl_cone_iff (C : PointedCone ℝ E) (hC : (C : Set E)ᶜ.Nonempty) (c : E) :
    StarConvex ℝ c (C : Set E)ᶜ ↔ c ∉ C ∧ -c ∈ C := by
  constructor
  · intro h
    refine ⟨h.mem hC, ?_⟩
    by_contra hn
    have bad := h (y := -c) hn (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num)
      (by norm_num)
    exact bad (by simp)
  · rintro ⟨hc, hn⟩ y hy a b ha hb hab
    by_cases h : b = 0
    · subst b; simpa [show a = 1 by simpa using hab] using hc
    · intro hxy
      have hneg := PointedCone.smul_mem C ha hn
      have hin : b • y ∈ C := by
        have H := C.add_mem hxy hneg
        have he : a • c + b • y + a • (-c) = b • y := by rw [smul_neg]; abel
        simpa only [he] using H
      have H := PointedCone.smul_mem C (inv_nonneg.mpr hb) hin
      exact hy (by simpa [smul_smul, h] using H)

/-- **Star centres after deleting a ray from a vector space.**
Fix a nonzero vector $u$ in a real vector space and remove all nonnegative multiples of $-u$.
The star centres of what remains are exactly the strictly positive multiples of $u$.

Source: The planar negative horizontal ray is the cut in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.5, p. 89. The
classification for an arbitrary nonzero ray and arbitrary real vector space is derived here. -/
theorem starConvex_compl_ray_iff {u : E} (hu : u ≠ 0) (c : E) :
    StarConvex ℝ c ((ℝ ∙₊ (-u) : PointedCone ℝ E) : Set E)ᶜ ↔ ∃ r : ℝ, 0 < r ∧ c = r • u := by
  let C := (ℝ ∙₊ (-u) : PointedCone ℝ E)
  have hout {r : ℝ} (hr : 0 < r) : r • u ∉ C := by
    rintro hy
    obtain ⟨s, hs, heq⟩ := PointedCone.mem_hull_singleton.mp hy
    have hsum : (s + r) • u = 0 := by rw [add_smul, ← heq, smul_neg, add_neg_cancel]
    exact (smul_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos hs hr)) hu) hsum
  have hC : (C : Set E)ᶜ.Nonempty := ⟨(1 : ℝ) • u, hout zero_lt_one⟩
  rw [starConvex_compl_cone_iff C hC]
  constructor
  · rintro ⟨hc, hy⟩
    obtain ⟨r, hr, heq⟩ := PointedCone.mem_hull_singleton.mp hy
    have eq : c = r • u := by simpa only [smul_neg, neg_inj] using heq.symm
    refine ⟨r, lt_of_le_of_ne hr ?_, eq⟩
    rintro rfl; exact hc (by simp [eq])
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hout hr, PointedCone.mem_hull_singleton.mpr ⟨r, hr.le, smul_neg ..⟩⟩

/-- **All star centres of the slit plane.**
The Cartesian plane minus its nonpositive real ray is a nonempty, connected open set and is
star-shaped. A point $z$ is a star centre exactly when its imaginary part is zero and its real
part is positive.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.3, Exercise 9.3.5, p. 89. The complex plane represents the real Cartesian plane. The exercise
asks for star-shapedness and all centres: Mathlib proves sufficiency for positive real points,
while necessity and hence the classification are proved here. -/
theorem slitPlane_star_centers : IsOpen slitPlane ∧ IsConnected slitPlane ∧
    (∃ z : ℂ, StarConvex ℝ z slitPlane) ∧
    ∀ z : ℂ, StarConvex ℝ z slitPlane ↔ z.im = 0 ∧ 0 < z.re := by
  have hc := starConvex_one_slitPlane.isPathConnected one_mem_slitPlane
  refine ⟨isOpen_slitPlane, hc.isConnected, ⟨1, starConvex_one_slitPlane⟩, fun z => ?_⟩
  constructor
  · intro h
    have hz := Complex.mem_slitPlane_iff.mp (h.mem ⟨1, one_mem_slitPlane⟩)
    have hIm : z.im = 0 := by
      by_contra hn
      have hneg : -z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hn))
      have bad := h hneg (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
      exact slitPlane_ne_zero bad (by simp)
    exact ⟨hIm, hz.resolve_right (not_not.mpr hIm)⟩
  · rintro ⟨hIm, hRe⟩
    have hreal : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hIm])
    exact hreal ▸ starConvex_ofReal_slitPlane hRe

end ConeComplementCenters
