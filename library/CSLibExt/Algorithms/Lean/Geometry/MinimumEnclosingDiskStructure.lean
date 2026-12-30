/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ConstrainedMinimumDisk
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Structure of the minimum enclosing disk

Let `S` be a finite set of at least two points of the Euclidean plane and `B` a closed disk of
minimum radius containing `S`, that is, of radius at most that of every closed disk containing `S`
(`EnclosingDisk.IsMinimum S ∅`). Every closed half-plane bounded by a line through the centre of
`B` contains a point of `S` on the boundary circle of `B`: otherwise moving the centre a little
away from that half-plane would leave every point of `S` strictly inside a disk of the same radius,
which could then shrink. Conversely, a closed disk containing a nonempty finite set `S` with this
property is of minimum radius.

Hence either exactly two points of `S` lie on the boundary circle, diametrically opposite, or at
least three do, and they divide the circle into arcs of angle at most `π`. The angle of the arc
from a boundary point to the next one counterclockwise is measured at the centre, in `[0, 2π)`,
from the arguments (`Complex.arg`) of the two points relative to the centre, a vector of the plane
being read as the complex number with the same two coordinates.

The source assumes that no four points of `S` lie on a common circle; the proof of the dichotomy
does not use this hypothesis. With it, at most three points of `S` lie on any circle, so the
boundary circle of `B` carries exactly two points of `S` (the first case) or exactly three (the
second case).

## Main results

* `EnclosingDisk.isMinimum_iff_halfplanes`: a closed disk containing a nonempty finite set `S` is of
  minimum radius exactly when every closed half-plane bounded by a line through its centre contains
  a point of `S` on its boundary circle.
* `EnclosingDisk.IsMinimum.boundary_structure`: the claim of the source.
* `EnclosingDisk.IsMinimum.card_boundary_eq_two_or_three`: if moreover no four points of `S` lie on
  a common circle, exactly two or exactly three of them lie on the boundary circle of `B`.

## References

* David M. Mount, [*CMSC 754: Computational Geometry*][mount2020], University of Maryland,
  Spring 2020, Lecture 21, p. 136, the claim on the points of `S` on the boundary of the minimum
  enclosing disk.

[mount2020]: https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open Finset Filter Topology Real EuclideanGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

namespace EnclosingDisk

variable {S : Finset Plane} {B : EnclosingDisk}

-- When every point of `S` on the boundary circle lies in the open half-plane
-- `0 < ⟪x - B.center, u⟫`, moving the centre by `ε • u` leaves each point of `S` strictly
-- inside the disk for all small `ε > 0`.
private theorem eventually_dist_lt (hB : B.Feasible S ∅) {u : Plane}
    (hu : ∀ t ∈ S, dist t B.center = B.radius → 0 < ⟪t - B.center, u⟫) {s : Plane}
    (hs : s ∈ S) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist s (B.center + ε • u) < B.radius := by
  rcases (hB.1 s hs).lt_or_eq with hlt | heq
  · have hc : Continuous fun ε : ℝ => dist s (B.center + ε • u) := by fun_prop
    have h0 : dist s (B.center + (0 : ℝ) • u) < B.radius := by simpa using hlt
    exact (hc.continuousAt.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds
  · have ha := hu s hs heq
    have hpos : 0 < 2 * ⟪s - B.center, u⟫ / (‖u‖ ^ 2 + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε ⟨hε0, hε⟩
    have hsq : dist s (B.center + ε • u) ^ 2 =
        B.radius ^ 2 - ε * (2 * ⟪s - B.center, u⟫ - ε * ‖u‖ ^ 2) := by
      rw [dist_eq_norm, show s - (B.center + ε • u) = (s - B.center) - ε • u by abel,
        norm_sub_sq_real, ← dist_eq_norm, heq, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hε0]
      ring
    have hlt : ε * ‖u‖ ^ 2 < 2 * ⟪s - B.center, u⟫ := by
      have := (lt_div_iff₀ (by positivity)).mp hε
      nlinarith
    have hsq_lt : dist s (B.center + ε • u) ^ 2 < B.radius ^ 2 := by
      rw [hsq]
      nlinarith [mul_pos hε0 (sub_pos.mpr hlt)]
    exact lt_of_pow_lt_pow_left₀ 2 B.radius_nonneg hsq_lt

private theorem IsMinimum.exists_boundary_inner_nonpos (hB : B.IsMinimum S ∅) (hS : S.Nonempty)
    (u : Plane) : ∃ t ∈ S, dist t B.center = B.radius ∧ ⟪t - B.center, u⟫ ≤ 0 := by
  by_contra! h
  obtain ⟨ε, hε⟩ :=
    ((eventually_all_finset S).2 fun s hs => eventually_dist_lt hB.1 h hs).exists
  obtain ⟨a, ha⟩ := hS
  let e : EnclosingDisk :=
    ⟨B.center + ε • u, S.sup' ⟨a, ha⟩ (dist · (B.center + ε • u)),
      dist_nonneg.trans (le_sup' (dist · (B.center + ε • u)) ha)⟩
  have he : e.Feasible S ∅ :=
    ⟨fun x hx => le_sup' (dist · (B.center + ε • u)) hx, by simp⟩
  have hlt : e.radius < B.radius := (sup'_lt_iff ⟨a, ha⟩).2 hε
  exact (hB.2 e he).not_gt hlt

private theorem isMinimum_of_forall_exists_boundary_inner_nonpos (hB : B.Feasible S ∅)
    (h : ∀ u : Plane, ∃ t ∈ S, dist t B.center = B.radius ∧ ⟪t - B.center, u⟫ ≤ 0) :
    B.IsMinimum S ∅ := by
  refine ⟨hB, fun e he => ?_⟩
  obtain ⟨t, ht, htr, hin⟩ := h (e.center - B.center)
  have hsq : B.radius ^ 2 ≤ dist t e.center ^ 2 := by
    rw [dist_eq_norm, show t - e.center = (t - B.center) - (e.center - B.center) by abel,
      norm_sub_sq_real, ← dist_eq_norm, htr]
    nlinarith [sq_nonneg ‖e.center - B.center‖]
  exact ((pow_le_pow_iff_left₀ B.radius_nonneg dist_nonneg two_ne_zero).mp hsq).trans
    (he.1 t ht)

-- A closed disk is of minimum radius among those containing a nonempty finite set `S` exactly when
-- it contains `S` and every closed half-plane `⟪x - B.center, u⟫ ≤ 0` holds a point of `S` on its
-- boundary circle.
theorem isMinimum_iff_halfplanes (hS : S.Nonempty) :
    B.IsMinimum S ∅ ↔ B.Feasible S ∅ ∧
      ∀ u : Plane, ∃ t ∈ S, dist t B.center = B.radius ∧ ⟪t - B.center, u⟫ ≤ 0 :=
  ⟨fun hB => ⟨hB.1, hB.exists_boundary_inner_nonpos hS⟩,
    fun h => isMinimum_of_forall_exists_boundary_inner_nonpos h.1 h.2⟩

private theorem IsMinimum.radius_pos (hB : B.IsMinimum S ∅) (hS : 2 ≤ S.card) : 0 < B.radius := by
  refine B.radius_nonneg.lt_of_ne fun h0 => ?_
  have hc (x : Plane) (hx : x ∈ S) : x = B.center :=
    dist_le_zero.mp ((hB.1.1 x hx).trans h0.symm.le)
  have : S.card ≤ 1 := card_le_one.mpr fun a ha b hb => (hc a ha).trans (hc b hb).symm
  omega

private theorem two_le_card_boundary (hB : B.IsMinimum S ∅) (hS : 2 ≤ S.card) :
    2 ≤ #{x ∈ S | dist x B.center = B.radius} := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  by_contra! hlt
  have hle := card_le_one.mp (Nat.lt_succ_iff.mp hlt)
  obtain ⟨t, ht, htr, -⟩ := hB.exists_boundary_inner_nonpos hne 0
  obtain ⟨t', ht', ht'r, hin⟩ := hB.exists_boundary_inner_nonpos hne (t - B.center)
  have htt : t' = t := hle t' (mem_filter.mpr ⟨ht', ht'r⟩) t (mem_filter.mpr ⟨ht, htr⟩)
  rw [htt, real_inner_self_eq_norm_sq, ← dist_eq_norm, htr] at hin
  nlinarith [hB.radius_pos hS]

private theorem midpoint_eq_center (hB : B.IsMinimum S ∅) (hS : S.Nonempty) {p q : Plane}
    (hT : {x ∈ S | dist x B.center = B.radius} = {p, q}) : midpoint ℝ p q = B.center := by
  have hp : p ∈ {x ∈ S | dist x B.center = B.radius} := hT ▸ mem_insert_self p {q}
  have hq : q ∈ {x ∈ S | dist x B.center = B.radius} :=
    hT ▸ mem_insert_of_mem (mem_singleton_self q)
  rw [mem_filter] at hp hq
  by_contra hmid
  set u := (p - B.center) + (q - B.center) with hu_def
  have hu : u ≠ 0 := by
    intro hu0
    apply hmid
    rw [← vsub_eq_zero_iff_eq, midpoint_vsub, vsub_eq_sub, vsub_eq_sub, ← smul_add, ← hu_def,
      hu0, smul_zero]
  have hnorm : ‖u‖ ^ 2 = 2 * B.radius ^ 2 + 2 * ⟪p - B.center, q - B.center⟫ := by
    rw [hu_def, norm_add_sq_real, ← dist_eq_norm, ← dist_eq_norm, hp.2, hq.2]
    ring
  have hupos : 0 < ‖u‖ ^ 2 := by positivity
  obtain ⟨t, ht, htr, hin⟩ := hB.exists_boundary_inner_nonpos hS u
  have htT : t ∈ ({p, q} : Finset Plane) := hT ▸ mem_filter.mpr ⟨ht, htr⟩
  rcases mem_insert.mp htT with rfl | htq
  · rw [hu_def, inner_add_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hp.2] at hin
    nlinarith
  · rw [mem_singleton.mp htq, hu_def, inner_add_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, hq.2, real_inner_comm] at hin
    nlinarith

-- A vector of the plane and the complex number with its coordinates have the same norm.
private theorem norm_toComplex (v : Plane) : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

-- If the arc from `p` to the next point `q` of `S` on the boundary circle had angle `α > π`, every
-- such point would lie within an angle less than `π / 2` of the direction `φ` that bisects the
-- complementary arc from `q` to `p`, hence in the open half-plane that `φ` points into.
private theorem arc_le_pi (hB : B.IsMinimum S ∅) (hS : 2 ≤ S.card) {p q : Plane}
    (hnext : ∀ t ∈ S, dist t B.center = B.radius → t ≠ p →
      toIcoMod two_pi_pos 0 (Complex.arg ⟨(q - B.center) 0, (q - B.center) 1⟩ -
          Complex.arg ⟨(p - B.center) 0, (p - B.center) 1⟩) ≤
        toIcoMod two_pi_pos 0 (Complex.arg ⟨(t - B.center) 0, (t - B.center) 1⟩ -
          Complex.arg ⟨(p - B.center) 0, (p - B.center) 1⟩)) :
    toIcoMod two_pi_pos 0 (Complex.arg ⟨(q - B.center) 0, (q - B.center) 1⟩ -
      Complex.arg ⟨(p - B.center) 0, (p - B.center) 1⟩) ≤ π := by
  set θp := Complex.arg ⟨(p - B.center) 0, (p - B.center) 1⟩
  set α := toIcoMod two_pi_pos 0 (Complex.arg ⟨(q - B.center) 0, (q - B.center) 1⟩ - θp)
  by_contra! hα
  have hα2 : α < 2 * π := by simpa using (toIcoMod_mem_Ico' two_pi_pos _).2
  set φ := θp + (α / 2 + π)
  obtain ⟨t, ht, htr, hin⟩ := hB.exists_boundary_inner_nonpos (card_pos.mp (by omega))
    (WithLp.toLp 2 ![Real.cos φ, Real.sin φ])
  set θt := Complex.arg ⟨(t - B.center) 0, (t - B.center) 1⟩
  have hinner : ⟪t - B.center, WithLp.toLp 2 ![Real.cos φ, Real.sin φ]⟫ =
      B.radius * Real.cos (θt - φ) := by
    have h1 : B.radius * Real.cos θt = t 0 - B.center 0 := by
      have h := Complex.norm_mul_cos_arg ⟨(t - B.center) 0, (t - B.center) 1⟩
      rw [norm_toComplex, ← dist_eq_norm, htr] at h
      exact h.trans (by simp)
    have h2 : B.radius * Real.sin θt = t 1 - B.center 1 := by
      have h := Complex.norm_mul_sin_arg ⟨(t - B.center) 0, (t - B.center) 1⟩
      rw [norm_toComplex, ← dist_eq_norm, htr] at h
      exact h.trans (by simp)
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Real.cos_sub]
    linear_combination (-Real.cos φ) * h1 - Real.sin φ * h2
  have hcos : 0 < Real.cos (θt - φ) := by
    by_cases htp : t = p
    · have : θt - φ = (π - α / 2) - (1 : ℤ) * (2 * π) := by
        simp only [θt, htp, φ]
        push_cast
        ring
      rw [this, Real.cos_sub_int_mul_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · have hle := hnext t ht htr htp
      have hβ := toIcoMod_mem_Ico' two_pi_pos (θt - θp)
      have hk := self_sub_toIcoDiv_zsmul two_pi_pos 0 (θt - θp)
      rw [zsmul_eq_mul] at hk
      have : θt - φ = (toIcoMod two_pi_pos 0 (θt - θp) - (α / 2 + π)) +
          (toIcoDiv two_pi_pos 0 (θt - θp) : ℤ) * (2 * π) := by
        simp only [φ]
        linarith
      rw [this, Real.cos_add_int_mul_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hβ.2]⟩
  rw [hinner] at hin
  nlinarith [mul_pos (hB.radius_pos hS) hcos]

/-- **Structure of the minimum enclosing disk.** Let `S` be a finite set of at least two points in
the Euclidean plane, no four of them on a common circle, and let `B` be a closed disk of minimum
radius containing `S`, that is, of radius at most that of every closed disk containing `S`. Then
either exactly two points of `S` lie on the boundary circle of `B` and they are diametrically
opposite, the centre of `B` being their midpoint, or at least three points of `S` lie on it and they
divide the circle into arcs of angle at most `π`.

The arcs are measured counterclockwise at the centre `c` of `B`: for points `p` and `q` of `S` on
the boundary circle, the arc from `p` to `q` has angle
`toIcoMod two_pi_pos 0 (arg (q - c) - arg (p - c))`, in `[0, 2π)`, where `arg v` is the argument of
the complex number with the coordinates of the vector `v`. The arcs that these points cut the
circle into run from each of them, `p`, to the next one, `q ≠ p`: no point of `S` on the circle
other than `p` has a smaller angle from `p`.

Mount's Lecture 21 assumes general position (no four points on a common circle); the boundary
structure statement without that general-position assumption is proved here.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
Spring 2020, Lecture 21, p. 136, the claim on the points of `S` on the boundary of the minimum
enclosing disk. -/
theorem IsMinimum.boundary_structure (hS : 2 ≤ S.card) (hB : B.IsMinimum S ∅) :
    let T := {x ∈ S | dist x B.center = B.radius}
    let arc (p q : Plane) : ℝ := toIcoMod two_pi_pos 0
      (Complex.arg ⟨(q - B.center) 0, (q - B.center) 1⟩ -
        Complex.arg ⟨(p - B.center) 0, (p - B.center) 1⟩)
    (∃ p q, p ≠ q ∧ T = {p, q} ∧ midpoint ℝ p q = B.center) ∨
      (3 ≤ #T ∧ ∀ p ∈ T, ∀ q ∈ T, q ≠ p → (∀ t ∈ T, t ≠ p → arc p q ≤ arc p t) →
        arc p q ≤ π) := by
  intro T arc
  rcases (two_le_card_boundary hB hS).eq_or_lt with h | h
  · obtain ⟨p, q, hpq, hT⟩ := card_eq_two.mp h.symm
    exact Or.inl ⟨p, q, hpq, hT, midpoint_eq_center hB (card_pos.mp (by omega)) hT⟩
  · exact Or.inr ⟨h, fun p _ q _ _ hnext =>
      arc_le_pi hB hS fun t ht htr htp => hnext t (mem_filter.mpr ⟨ht, htr⟩) htp⟩

-- No four points of `S` on a common circle: at most three lie on any circle.
private theorem card_filter_dist_eq_le_three
    (hS4 : ∀ s ⊆ S, s.card = 4 → ¬ Concyclic (s : Set Plane)) (c : Plane) (r : ℝ) :
    #{x ∈ S | dist x c = r} ≤ 3 := by
  by_contra! h
  obtain ⟨s, hsT, hs⟩ := exists_subset_card_eq (show 4 ≤ #{x ∈ S | dist x c = r} by omega)
  exact hS4 s (hsT.trans (filter_subset _ _)) hs
    ⟨⟨c, r, fun x hx => (mem_filter.mp (hsT hx)).2⟩,
      coplanar_of_finrank_eq_two _ finrank_euclideanSpace_fin⟩

-- With the general-position hypothesis, the boundary circle carries exactly two points of `S`,
-- as in the first case of `boundary_structure`, or exactly three, as in its second case.
theorem IsMinimum.card_boundary_eq_two_or_three (hS : 2 ≤ S.card)
    (hS4 : ∀ s ⊆ S, s.card = 4 → ¬ Concyclic (s : Set Plane)) (hB : B.IsMinimum S ∅) :
    #{x ∈ S | dist x B.center = B.radius} = 2 ∨ #{x ∈ S | dist x B.center = B.radius} = 3 := by
  have h3 := card_filter_dist_eq_le_three hS4 B.center B.radius
  rcases hB.boundary_structure hS with ⟨p, q, hpq, hT, -⟩ | ⟨h, -⟩
  · exact Or.inl (hT ▸ card_pair hpq)
  · exact Or.inr (by omega)

end EnclosingDisk

end Cslib.Algorithms.Lean.Geometry
