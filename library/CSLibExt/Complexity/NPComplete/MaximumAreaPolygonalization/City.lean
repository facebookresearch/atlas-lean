/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pattern

/-!
# Compatibility between cells

Translate the cell plans by their grid offsets. On a shared line,
the cells can only meet at the two different arms of a seam disk.
At the outside of a row, pins replace seam disks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Tiles Spin Lanes Positions Schedule

variable {m k : ℕ} {u v : Positions.Box m k} {a d : Stamp} {b : List Bool}

/-- The offset of the cell's northwest square, in squares. -/
def offset (u : Positions.Box m k) : Z := (114 * (u.1 : ℤ), 124 * (u.2 : ℤ))

/-- Local flags at a particular cell of the given mask. -/
def flags (b : List Bool) (u : Positions.Box m k) := mode m k b u.1 u.2

/-- Translate a share by a displacement in squares. -/
def slide (z : Z) (a : Stamp) : Stamp := ⟨a.pose.shift z, a.part⟩

/-- All translated cell plans, before replacing markers by sectors. -/
def city (m k : ℕ) (b : List Bool) : Multiset Stamp :=
  ∑ u : Positions.Box m k, (↑(plan (flags b u)) : Multiset Stamp).map (slide (offset u))

private theorem slide_inj (z : Z) : Function.Injective (slide z) := by
  rintro ⟨⟨i, r⟩, a⟩ ⟨⟨j, t⟩, d⟩
  simp [slide, Pose.shift]

private theorem local_ok (z : Z) (f : Mode) :
    Compatible ((↑(plan f) : Multiset Stamp).map (slide z)) := by
  refine ⟨(plan_ok f).distinct.map (slide_inj z), ?_⟩
  intro a ha d hd h
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hd
  exact (plan_ok f).agree x hx y hy (add_left_cancel (a := z) h)

/-- A collection of compatible plans is compatible if coincident
addresses across plans agree on the glyph but differ in share. -/
theorem combine_plans {α : Type} (s : Finset α) (f : α → Multiset Stamp)
    (ok : ∀ x, Compatible (f x))
    (cross : ∀ x y, x ≠ y → ∀ a ∈ f x, ∀ d ∈ f y, a.pose.addr = d.pose.addr →
      a.glyph = d.glyph ∧ a.part ≠ d.part) : Compatible (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; constructor <;> simp
  | insert x s hx ih =>
    have pair (a : Stamp) (ha : a ∈ f x) (d : Stamp) (hd : d ∈ ∑ y ∈ s, f y)
        (e : a.pose.addr = d.pose.addr) : a.glyph = d.glyph ∧ a.part ≠ d.part := by
      obtain ⟨y, hy, h⟩ := Multiset.mem_sum.mp hd
      exact cross x y (by rintro rfl; contradiction) a ha d h e
    rw [Finset.sum_insert hx]
    refine ⟨Multiset.nodup_add.mpr ⟨(ok x).distinct, ih.distinct,
      Multiset.disjoint_left.mpr fun {_} h h' => (pair _ h _ h' rfl).2 rfl⟩, ?_⟩
    intro a ha d hd h
    rcases Multiset.mem_add.mp ha with ha | ha <;> rcases Multiset.mem_add.mp hd with hd | hd
    · exact (ok x).agree _ ha _ hd h
    · exact (pair _ ha _ hd h).1
    · exact (pair _ hd _ ha h.symm).1.symm
    · exact ih.agree _ ha _ hd h

private theorem limits {f : Mode} (h : region f a) :
    0 ≤ a.pose.addr.1 ∧ a.pose.addr.1 ≤ 114 ∧ 0 ≤ a.pose.addr.2 ∧ a.pose.addr.2 ≤ 124 := by
  rcases h with h | h | h | h | h
  · unfold inner at h; omega
  all_goals omega

private theorem seam (h : u ≠ v) (ha : region (flags b u) a) (hd : region (flags b v) d)
    (he : offset u + a.pose.addr = offset v + d.pose.addr) :
    a.glyph = d.glyph ∧ a.part ≠ d.part := by
  have la := limits ha
  have ld := limits hd
  simp only [offset, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
  have hn : u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val := by
    by_contra! heq
    exact h (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have cut : (a.pose.addr.1 = 0 ∧ d.pose.addr.1 = 114) ∨
      (a.pose.addr.1 = 114 ∧ d.pose.addr.1 = 0) ∨
      (a.pose.addr.2 = 0 ∧ d.pose.addr.2 = 124 ∧ u.2.val ≠ 0) ∨
      (a.pose.addr.2 = 124 ∧ d.pose.addr.2 = 0 ∧ v.2.val ≠ 0) := by omega
  rcases cut with cut | cut | cut | cut
  all_goals
    try first
    | have hw : (flags b u).west = false := by simp [flags, mode, cut.2.2]
      simp only [region, inner, hw, Bool.false_eq_true, ↓reduceIte] at ha
    | have hw : (flags b v).west = false := by simp [flags, mode, cut.2.2]
      simp only [region, inner, hw, Bool.false_eq_true, ↓reduceIte] at hd
    simp only [region, inner] at ha hd
    rcases ha with ha | ha | ha | ha | ha <;> try omega
    rcases hd with hd | hd | hd | hd | hd <;> try omega
    simp_all [Stamp.glyph, Share.shape, Sink.shape]

/-- Every rectangular array has compatible cell plans. -/
theorem city_ok (m k : ℕ) (b : List Bool) : Compatible (city m k b) := by
  refine combine_plans _ _ (fun _ => local_ok _ _) ?_
  intro u v h a ha d hd he
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hd
  exact seam (b := b) (a := x) (d := y) h (plan_region (Multiset.mem_coe.mp hx))
    (plan_region (Multiset.mem_coe.mp hy)) he

/-- Address bounds and the orientation and location of every share
on the west boundary. -/
def district (m k : ℕ) (a : Stamp) : Prop :=
  0 ≤ a.pose.addr.1 ∧ a.pose.addr.1 ≤ 114 * (m : ℤ) ∧
  0 ≤ a.pose.addr.2 ∧ a.pose.addr.2 ≤ 124 * (k : ℤ) ∧
  (a.pose.addr.2 = 0 → a.pose.spin = south ∧ a.part = .last .pin ∧
    (a.pose.addr.1 = 85 ∨ 199 ≤ a.pose.addr.1))

/-- Every planned share obeys the district bounds. Only west pins
can lie in column zero. -/
theorem city_district (h : a ∈ city m k b) : district m k a := by
  obtain ⟨u, _, hu⟩ := Multiset.mem_sum.mp h
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hu
  have hr := plan_region (Multiset.mem_coe.mp hx)
  have hl := limits hr
  simp only [district, slide, Pose.shift, offset, Prod.fst_add, Prod.snd_add]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro h₀
  have hw : (flags b u).west = true := by simp [flags, mode]; omega
  simp only [region, inner, hw, ↓reduceIte] at hr
  rcases hr with h | h | h | h | h <;> try omega
  exact ⟨h.2.2.2.1, h.2.2.2.2, by omega⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
