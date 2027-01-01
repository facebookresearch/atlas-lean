/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SectionProfiles
import Mathlib.Algebra.Group.End

/-!
# No empty trace on a section extension

The nonempty profiles intersect in pairs. This makes the points of empty
profile adjacent to every point of partial profile. A full-profile point
commuting with an empty one then centralizes all partial-profile points,
which contradicts the centralizer obstruction.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

open Bounds

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {x y z : G}

private abbrev R (x y : G) := x * y * x⁻¹
private abbrev meets (p : Nat → G) (x : G) := ∃ i < 165, Commute (p i) x
private abbrev full (p : Nat → G) (x : G) := ∀ i < 165, Commute (p i) x

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma fix (q : Commute x y) : R x y = y := by
  exact mul_inv_eq_iff_eq_mul.mpr q.eq

private lemma tw (s : Reduced G D) (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  change MulAut.conj x (MulAut.conj x y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]; rfl

private lemma across (s : Reduced G D) (hx : x ∈ D) :
    Commute y (R x z) ↔ Commute (R x y) z := by rw [← shift x y, tw s hx]

private lemma unchanged (c : Commute y x) : Commute y (R x z) ↔ Commute y z := by
  have e := shift x y z
  rwa [fix c.symm] at e

private lemma marked (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (hx : x ∈ D) (m : meets p x) : ∃ j < 507, 165 ≤ j ∧ Profile p 165 (mask j) x := by
  obtain ⟨j, hj, a, q⟩ := upper s inf h hx
  refine ⟨j, ?_, a, q⟩
  by_contra no
  have eq : j = 507 := by omega
  obtain ⟨i, hi, c⟩ := m
  simpa [eq, lastMask] using (q i hi).mp c

private lemma overlap (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (hx : x ∈ D) (hy : y ∈ D) (m : meets p x) (n : meets p y) :
    ∃ i < 165, Commute (p i) x ∧ Commute (p i) y := by
  obtain ⟨a, ha, _, e⟩ := marked s inf h hx m
  obtain ⟨b, hb, _, f⟩ := marked s inf h hy n
  have t := of_decide_eq_true (checkAll_sound (checkAll_sound intersect a ha) b hb)
  by_contra! no
  apply t
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clip, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases l : i < 165
  · have v := no i l
    by_cases u : Commute (p i) x
    · simp [show (mask b).testBit i = false by simpa using mt (f i l).mpr (v u)]
    simp [show (mask a).testBit i = false by simpa using mt (e i l).mpr u]
  simp [l]

private lemma staysEmpty (s : Reduced G D) (inf : D.Infinite)
    (h : Realized D p 165 sectionChart.op) (hx : x ∈ D) (hy : y ∈ D)
    (q : ¬ meets p x) (m : meets p y) : ¬ meets p (R y x) := by
  intro e
  obtain ⟨i, hi, cy, c⟩ := overlap s inf h hy (s.stable _ _ hx) m e
  exact q ⟨i, hi, (unchanged cy).mp c⟩

private lemma separated (s : Reduced G D) (inf : D.Infinite)
    (h : Realized D p 165 sectionChart.op) (hx : x ∈ D) (hy : y ∈ D)
    (q : ¬ meets p x) (m : meets p y) (n : ¬ full p y) : ¬ Commute x y := by
  intro xy
  obtain ⟨i, hi, cy⟩ := m
  obtain ⟨j, hj, jy⟩ : ∃ j < 165, ¬ Commute (p j) y := by
    by_contra! all; exact n all
  have jx : ¬ Commute (p j) x := fun c => q ⟨_, hj, c⟩
  have w : meets p (R (p j) y) := by
    obtain ⟨a, _, e⟩ := h.2 j hj i hi
    refine ⟨_, a, ?_⟩
    rw [← e]; exact (shift _ _ _).mpr cy
  have xw : ¬ Commute x (R (p j) y) := by
    rw [show R (p j) y = R y (p j) from s.cross _ (h.1 _) _ hy jy, unchanged xy]
    exact fun a => jx a.symm
  have hw : R (p j) y ∈ D := s.stable _ _ hy
  apply staysEmpty s inf h hx hw q w
  refine ⟨j, hj, ?_⟩
  rw [show R (R (p j) y) x = R x (R (p j) y) from (s.cross _ hx _ hw xw).symm,
    across s hx, show R x (p j) = R (p j) x from (s.cross _ (h.1 _) _ hx jx).symm, shift]
  exact xy

private lemma noEmpty (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (hx : x ∈ D) : meets p x := by
  by_contra empty
  let K := {z | z ∈ D ∧ full p z ∧ ∃ y ∈ D, ¬ meets p y ∧ Commute z y}
  have ne : K.Nonempty := by
    obtain ⟨z, hz, a, b⟩ := s.common hx (h.1 0)
    refine ⟨z, hz, ?_, x, hx, empty, a.symm⟩
    by_contra no
    exact separated s inf h hx hz empty ⟨0, by decide, b⟩ no a
  have adj : ¬ Commute (p 0) (p 1) := by
    rw [(h.2 0 (by decide) 1 (by decide)).2.1]; decide +kernel
  refine s.centralizerObstruction (K := K) (h.1 0) (h.1 1) adj (fun _ u => u.1) ne
    (fun _ v => v.2.1 0 (by decide)) (fun _ v => v.2.1 1 (by decide)) ?_
  rintro t ht c z ⟨hz, f, y, hy, ny, zy⟩
  have m : meets p t := ⟨0, by decide, c.symm⟩
  by_cases b : full p t
  · refine ⟨s.stable _ _ hz, fun i hi => (unchanged (b i hi)).mpr (f i hi),
      R t y, s.stable _ _ hy, staysEmpty s inf h hy ht ny m, (shift _ _ _).mpr zy⟩
  have e : Commute t z := by
    by_contra n
    have eq : R t z = R z t := s.cross _ ht _ hz n
    have part : meets p (R t z) := by
      rw [eq]; exact ⟨0, by decide, (unchanged (f 0 (by decide))).mpr c.symm⟩
    have miss : ¬ full p (R t z) := by
      rw [eq]; exact fun u => b fun i hi => (unchanged (f i hi)).mp (u i hi)
    exact separated s inf h (s.stable t _ hy) (s.stable t _ hz)
      (staysEmpty s inf h hy ht ny m) part miss ((shift _ _ _).mpr zy.symm)
  rw [show t * z * t⁻¹ = z from fix e]
  exact ⟨hz, f, y, hy, ny, zy⟩

/- Every ambient test point has a closed-row, 45-point, or full profile. -/
public lemma catalogue (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (hx : x ∈ D) : ∃ j < 507, 165 ≤ j ∧ Profile p 165 (mask j) x :=
  marked s inf h hx (noEmpty s inf h hx)

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section
