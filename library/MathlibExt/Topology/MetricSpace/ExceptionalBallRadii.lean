/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Radii at which closing an open ball misses part of the closed ball

At a fixed center the missing points are exactly local minima of the distance at the specified
level. A countable topological basis can record only countably many different such levels.
Conversely, an ultrametric with a distinguished origin realizes any countable positive list.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Metric

/-- **Missing boundary points of open balls are local minima of the distance.**
In a pseudometric space, $y$ belongs to the closed $r$-ball about $c$ but not to the closure
of the open $r$-ball exactly when $d(y,c)=r$ and $z\mapsto d(z,c)$ has a local minimum at $y$.
The minimum need not be strict.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.13(a,b), p. 272,
https://www.jirka.org/ra/, compares open and closed balls. The local minimum criterion is a
refinement. -/
theorem mem_closedBall_sdiff_closure_ball_iff {X : Type*} [PseudoMetricSpace X] (c y : X) (r : ℝ) :
    y ∈ closedBall c r \ closure (ball c r) ↔ dist y c = r ∧ IsLocalMin (dist · c) y := by
  constructor
  · rintro ⟨hc, ho⟩
    have he := (mem_closedBall.mp hc).antisymm (not_lt.mp (fun h ↦ ho (subset_closure h)))
    have hnear : ∀ᶠ z in 𝓝 y, z ∉ ball c r := not_frequently.mp (fun h ↦
      ho (mem_closure_iff_frequently.mpr h))
    exact ⟨he, hnear.mono (fun z hz ↦ he.trans_le (not_lt.mp hz))⟩
  · rintro ⟨rfl, hmin⟩
    exact ⟨mem_closedBall.mpr le_rfl, fun h ↦ (mem_closure_iff_frequently.mp h)
      (hmin.mono fun z hz ↦ not_lt.mpr hz)⟩

/-- **At most countably many radii at a center have a closed-ball defect.**
In a separable pseudometric space, fix $c$. There are at most countably many positive radii
$r$ for which closing the open ball about $c$ gives less than the closed ball.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.13, p. 272,
https://www.jirka.org/ra/, poses a comparison for a single ball rather than a count of radii. -/
theorem countable_exceptional_ball_radii {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    (c : X) : {r : ℝ | 0 < r ∧ closure (ball c r) ≠ closedBall c r}.Countable := by
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis X
  apply (hB.image (fun U : Set X ↦ sInf ((dist · c) '' U))).mono
  rintro r ⟨_, hne⟩
  obtain ⟨y, hy, hnot⟩ := (ssubset_iff_of_subset closure_ball_subset_closedBall).mp
    (ssubset_iff_subset_ne.mpr ⟨closure_ball_subset_closedBall, hne⟩)
  obtain ⟨he, hm⟩ := (mem_closedBall_sdiff_closure_ball_iff c y r).mp ⟨hy, hnot⟩
  obtain ⟨U, hU, hyU, hl⟩ := hb.mem_nhds_iff.mp hm
  refine ⟨U, hU, IsLeast.csInf_eq ⟨⟨y, hyU, he⟩, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact he.symm.trans_le (hl hz)

private abbrev Points (D : Set ℝ) := Option D

private def weight {D : Set ℝ} : Points D → ℝ
  | none => 0
  | some x => x.val

private noncomputable def radial {D : Set ℝ} (x y : Points D) : ℝ := by
  classical exact if x = y then 0 else max (weight x) (weight y)

private lemma weight_nonneg {D : Set ℝ} (hD : D ⊆ Ioi 0) (x : Points D) : 0 ≤ weight x := by
  cases x with
  | none => exact le_rfl
  | some x => exact (hD x.2).le

private lemma radial_nonneg {D : Set ℝ} (hD : D ⊆ Ioi 0) (x y : Points D) : 0 ≤ radial x y := by
  by_cases h : x = y
  · simp [radial, h]
  · simpa [radial, h] using (weight_nonneg hD x).trans (le_max_left (weight x) (weight y))

private lemma radial_ultra {D : Set ℝ} (hD : D ⊆ Ioi 0) (x y z : Points D) :
    radial x z ≤ max (radial x y) (radial y z) := by
  by_cases h : x = z
  · subst x
    rw [show radial z z = 0 by simp [radial]]
    exact (radial_nonneg hD z y).trans (le_max_left ..)
  by_cases hxy : x = y
  · subst y; exact le_max_right ..
  by_cases hyz : y = z
  · subst y; exact le_max_left ..
  simp only [radial, ite_eq_right h, ite_eq_right hxy, ite_eq_right hyz]
  exact max_le_max (le_max_left ..) (le_max_right ..)

@[instance_reducible] private noncomputable def radialMetric {D : Set ℝ} (hD : D ⊆ Ioi 0) :
    MetricSpace (Points D) where
  dist := radial
  dist_self x := by simp [radial]
  dist_comm x y := by by_cases h : x = y <;> simp [radial, h, Ne.symm, max_comm]
  dist_triangle x y z := (radial_ultra hD x y z).trans (max_le
    (le_add_of_nonneg_right (radial_nonneg hD y z)) (le_add_of_nonneg_left (radial_nonneg hD x y)))
  eq_of_dist_eq_zero {x y} he := by
    by_contra h
    have hle := (le_max_left (weight x) (weight y)).trans_eq (show max (weight x) (weight y) = 0 by
      simpa [radial, h] using he)
    have hr := (le_max_right (weight x) (weight y)).trans_eq (show max (weight x) (weight y) = 0 by
      simpa [radial, h] using he)
    cases x with
    | some x => exact (hD x.2).not_ge hle
    | none => cases y with
      | none => exact h rfl
      | some y => exact (hD y.2).not_ge hr

/-- **Realization of exactly the countable positive sets of exceptional ball radii.**
A set $D\subseteq\mathbb R$ is countable and consists of positive numbers precisely when it is
the set of positive radii at a single point of a complete separable ultrametric space for which
the closure of the open ball is not the closed ball.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.13, p. 272,
https://www.jirka.org/ra/, asks about open and closed balls in a metric space; the prescribed
exceptional set and the complete realization are additional results. -/
theorem exists_ultrametric_exceptional_ball_radii_iff (D : Set ℝ) :
    (D.Countable ∧ D ⊆ Ioi 0) ↔ ∃ (X : Type) (d : MetricSpace X), letI := d
      CompleteSpace X ∧ SeparableSpace X ∧ IsUltrametricDist X ∧
        ∃ c : X, D = {r : ℝ | 0 < r ∧ closure (ball c r) ≠ closedBall c r} := by
  classical
  constructor
  · rintro ⟨hc, hp⟩
    let _ : Countable D := hc.to_subtype
    let d := radialMetric hp
    let _ : MetricSpace (Points D) := d
    let c : Points D := none
    have hrad (x : Points D) : dist x c = weight x := by
      cases x with
      | none => exact dist_self c
      | some y => change radial (some y) none = _; simp [radial, weight, (hp y.2).le]
    have hcomp : CompleteSpace (Points D) := by
      apply complete_of_cauchySeq_tendsto
      intro u hu
      by_cases h : Tendsto u atTop (𝓝 c)
      · exact ⟨c, h⟩
      rw [Metric.tendsto_atTop] at h
      push Not at h
      obtain ⟨ε, hε, hn⟩ := h
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      obtain ⟨m, hm, hfar⟩ := hn N
      have he (j : ℕ) (hj : N ≤ j) : u j = u m := by
        by_contra hne
        have hl : ε ≤ radial (u j) (u m) := by
          rw [hrad] at hfar
          exact hfar.trans (by simp [radial, hne])
        exact hl.not_gt (hN j hj m hm)
      exact ⟨u m, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun j hj ↦ (he j hj).symm⟩)⟩
    let _ : IsUltrametricDist (Points D) := ⟨radial_ultra hp⟩
    refine ⟨Points D, d, hcomp, inferInstance, inferInstance, c, ?_⟩
    ext r
    change r ∈ D ↔ 0 < r ∧ closure (ball c r) ≠ closedBall c r
    rw [(IsUltrametricDist.isClosed_ball c r).closure_eq]
    constructor
    · intro hr
      refine ⟨hp hr, fun he ↦ ?_⟩
      let y : Points D := some ⟨r, hr⟩
      have hdist : dist y c = r := hrad y
      have hmem := mem_closedBall.mpr hdist.le
      rw [← he] at hmem
      exact hdist.ge.not_gt (mem_ball.mp hmem)
    · rintro ⟨hr, hn⟩
      obtain ⟨y, hy, hy'⟩ := (ssubset_iff_of_subset ball_subset_closedBall).mp
        (ssubset_iff_subset_ne.mpr ⟨ball_subset_closedBall, hn⟩)
      have hd := (mem_closedBall.mp hy).antisymm (not_lt.mp hy')
      rw [hrad] at hd
      cases y with
      | none => exact (hr.ne (by exact hd)).elim
      | some y => exact hd ▸ y.2
  · rintro ⟨X, d, hc, hs, hu, c, rfl⟩
    let _ := d
    exact ⟨countable_exceptional_ball_radii c, fun _ h ↦ h.1⟩

end Metric
