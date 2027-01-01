/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.IntervalPartialIsometry.IndependentGenerators

/-!
# Independent restrictions of identities and a translation

Identity loops cannot survive in an open domain. In contrast, generating the germ of a
nonzero translation requires a nonempty restriction.
-/

open Set Relation Metric IntervalPartialIsometry IntervalPartialIsometry.Internal

noncomputable section

private def identities {I : Type*} (_ : I) : IntervalPartialIsometry :=
  ⟨0, 1, IsometryEquiv.refl ℝ⟩

private theorem finite_orbits {I : Type*} : FiniteWindowOrbits (identities (I := I)) := by
  intro x r _
  refine (finite_singleton x).subset ?_
  intro y hy
  change ReflTransGen (Step source target (fun e : Occurrence (identities (I := I)) =>
    r ≤ (identities e.val.1).slack e.val.2)) x y at hy
  induction hy with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> exact ih

example {I : Type*} [Finite I] : ∃ l u : I → ℝ, ∀ i,
    0 ≤ l i ∧ u i ≤ 1 ∧ u i ≤ l i ∧ Germ identities l u (0, 1) (0, 1) := by
  obtain ⟨l, u, h, hf, hg⟩ := exists_independent_restrictions (finite_orbits (I := I))
  refine ⟨l, u, fun i => ⟨h.lo i, h.hi i, ?_, hg i 0 1 ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_ne_one⟩⟩
  by_contra! hlt
  obtain ⟨t, hl, hu⟩ := exists_between hlt
  let e : Occurrence (identities (I := I)) := ⟨(i, t),
    lt_min (sub_pos.mpr ((h.lo i).trans_lt hl)) (sub_pos.mpr (hu.trans_le (h.hi i)))⟩
  obtain ⟨d, hd, hn⟩ := hf {e} (finite_singleton e) (singleton_nonempty e)
    (by rintro _ (rfl : _ = e); exact ⟨hl, hu⟩)
  exact hn ReflTransGen.refl

private def shift (_ : Unit) : IntervalPartialIsometry :=
  ⟨0, 1, ⟨Equiv.addRight 1, Isometry.of_dist_eq fun x y => by
    change dist (x + 1) (y + 1) = dist x y
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]⟩⟩

private theorem shift_finite_orbits : FiniteWindowOrbits shift := by
  let c (t : ℝ) := if t ≤ 1 then t else t - 1
  have hc (e : Occurrence shift) : c (source e) = c (target e) := by
    have h : 0 < min (source e - 0) (1 - source e) := e.2
    obtain ⟨hl, hu⟩ := lt_min_iff.mp h
    have ht : 1 < source e + 1 := lt_add_of_pos_left _ (sub_pos.mp hl)
    change c (source e) = c (source e + 1)
    simp [c, (sub_pos.mp hu).le, ht.not_ge]
  intro x r _
  refine ((finite_singleton (c x + 1)).insert (c x)).subset ?_
  intro y hy
  change ReflTransGen (Step source target (fun e : Occurrence shift =>
    r ≤ (shift e.val.1).slack e.val.2)) x y at hy
  have he : c x = c y := by
    induction hy with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact ih.trans (hc e)
      · exact ih.trans (hc e).symm
  rw [he]
  by_cases h : y ≤ 1 <;> simp [c, h]

example : ∃ l u : Unit → ℝ, IsIndependent shift l u ∧ Germ shift l u (0, 1) (1, 2) ∧
    l () ≤ u () := by
  obtain ⟨l, u, _, hf, hg⟩ := exists_independent_restrictions shift_finite_orbits
  have h := hg () 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
  change Germ shift l u (0, 1) (0 + 1, 1 + 1) at h
  rw [zero_add, one_add_one_eq_two] at h
  refine ⟨l, u, hf, h, ?_⟩
  obtain ⟨_, _, hp⟩ := h
  rcases ReflTransGen.cases_head hp with he | ⟨_, ⟨_, ⟨hx, _⟩, _⟩, _⟩
  · exact (zero_ne_one (congrArg Prod.fst he : (0 : ℝ) = 1)).elim
  · exact hx.1.trans hx.2
