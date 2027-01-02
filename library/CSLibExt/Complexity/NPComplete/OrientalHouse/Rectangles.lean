/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Program
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orders

/-!
# Separating the bands of a crossing

A horizontal seam can meet only vertical runs. Two such runs on opposite
sides of the seam are compatible, and at their common endpoint both
horizontal directions remain free. This permits composition without a
quadratic intersection test on the complete program.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile.Run

variable {r s : Run} {rs ss : List Run}

/-- A side unused by a given segment at a point. -/
def Free (p : Point) (d : Fin 4) (r : Run) :=
  (r.a = p → heading p r.b ≠ d.val) ∧ (r.b = p → heading p r.a ≠ d.val)

/-- No run intersections apart from shared ends, and at most three
incident directions at each point. -/
structure Clean (rs : List Run) : Prop where
  axial (r : Run) : r ∈ rs → r.axial
  apart (r : Run) : r ∈ rs → ∀ s ∈ rs, r ≠ s → r.compatible s
  gap (p) : ∃ d, ∀ r ∈ rs, Free p d r

/-- Finite test restricted to the endpoints of the runs. -/
def gaps (rs : List Run) :=
  (rs.flatMap fun r => [r.a, r.b]).all fun p =>
    [0, 1, 2, 3].any fun d : Fin 4 => rs.all fun r =>
      !(r.a == p && heading p r.b == d.val || r.b == p && heading p r.a == d.val)

theorem swap (h : r.compatible s) : s.compatible r := by
  simp only [compatible, Box.apart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    max_comm s.box.lo.1, max_comm s.box.lo.2, min_comm s.box.hi.1, min_comm s.box.hi.2] at *
  grind

theorem clean (h : simple rs) (g : gaps rs) : Clean rs := by
  refine ⟨(simple_spec h).1, ?_, ?_⟩
  · clear g
    induction rs with
    | nil => simp
    | cons a rs ih =>
      simp only [simple, Bool.and_eq_true, List.all_eq_true] at h
      intro r hr s hs ne
      rcases List.mem_cons.mp hr with eq | hr' <;> rcases List.mem_cons.mp hs with he | hs'
      · exact (ne (eq.trans he.symm)).elim
      · exact eq.symm ▸ h.1.2 _ hs'
      · exact he.symm ▸ swap (h.1.2 _ hr')
      · exact ih h.2 _ hr' _ hs' ne
  intro p
  by_cases hp : p ∈ rs.flatMap (fun r => [r.a, r.b])
  · obtain ⟨d, -, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp g p hp)
    refine ⟨d, fun r hr => ?_⟩
    have e := List.all_eq_true.mp hd r hr
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at e
    exact ⟨fun he => e.1.resolve_left (not_not.mpr he),
      fun he => e.2.resolve_left (not_not.mpr he)⟩
  refine ⟨0, fun r hr => ?_⟩
  exact ⟨fun he => (hp (List.mem_flatMap.mpr ⟨r, hr, by simp [he]⟩)).elim,
    fun he => (hp (List.mem_flatMap.mpr ⟨r, hr, by simp [he]⟩)).elim⟩

theorem box_shift (r : Run) (v : Point) :
    (r.shift v).box.lo = v + r.box.lo ∧ (r.shift v).box.hi = v + r.box.hi := by
  simp [shift, box, Prod.ext_iff, min_add_add_left, max_add_add_left]

theorem Clean.shifted (h : Clean rs) (v : Point) : Clean (rs.map (shift v)) := by
  constructor
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    simpa [shift, Run.axial] using h.axial x hx
  · intro r hr s hs ne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    have sep := h.apart x hx y hy (fun e => ne (congrArg _ e))
    simp only [compatible, Box.apart, (box_shift _ _).1, (box_shift _ _).2, Prod.fst_add,
      Prod.snd_add, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      add_lt_add_iff_left, min_add_add_left, max_add_add_left, add_right_inj] at sep ⊢
    simpa only [shift, add_right_inj] using sep
  intro p
  obtain ⟨d, hd⟩ := h.gap (p - v)
  refine ⟨d, fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have m := hd x hx
  have e : p = v + (p - v) := by rw [add_comm, sub_add_cancel]
  rw [e]
  simpa only [Free, heading, shift, Prod.fst_add, Prod.snd_add, add_right_inj,
    add_lt_add_iff_left] using m

/-- A seam separates two vertical runs. -/
theorem vertical {r s : Run} (hr : r.a.1 = r.b.1) (hs : s.a.1 = s.b.1)
    (le : r.box.hi.2 ≤ s.box.lo.2) : r.compatible s := by
  simp [compatible, Box.apart, box, Prod.ext_iff] at le ⊢
  omega

/-- Horizontal composition criterion for layer boundaries. -/
theorem Clean.append (a : Clean rs) (b : Clean ss)
    (cross : ∀ r ∈ rs, ∀ s ∈ ss, r.box.apart s.box = false →
      r.a.1 = r.b.1 ∧ s.a.1 = s.b.1 ∧ (r.box.hi.2 ≤ s.box.lo.2 ∨ s.box.hi.2 ≤ r.box.lo.2)) :
    Clean (rs ++ ss) := by
  constructor
  · rw [List.forall_mem_append]; exact ⟨a.axial, b.axial⟩
  · have ok (r) (hr : r ∈ rs) (s) (hs : s ∈ ss) : r.compatible s := by
      cases h : r.box.apart s.box with
      | true => simp [compatible, h]
      | false =>
        obtain ⟨x, y, le | le⟩ := cross r hr s hs h
        · exact vertical x y le
        · exact swap (vertical y x le)
    intro r hr s hs ne
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
    · exact a.apart _ hr _ hs ne
    · exact ok _ hr _ hs
    · exact swap (ok _ hs _ hr)
    · exact b.apart _ hr _ hs ne
  intro p
  have empty (l : List Run) (he : ¬ ∃ r ∈ l, r.End p) (d) : ∀ r ∈ l, Free p d r :=
    fun r hr => ⟨fun e => (he ⟨r, hr, .inl e.symm⟩).elim,
      fun e => (he ⟨r, hr, .inr e.symm⟩).elim⟩
  simp only [List.forall_mem_append]
  by_cases hr : ∃ r ∈ rs, r.End p
  · by_cases hs : ∃ s ∈ ss, s.End p
    · obtain ⟨r, hr, er⟩ := hr
      obtain ⟨s, hs, es⟩ := hs
      have touch {x y : Run} (hx : x.End p) (hy : y.End p) : x.box.apart y.box = false :=
        Bool.eq_false_iff.mpr (fun e => Box.excludes e (end_mem hx) (end_mem hy))
      have free (x : Run) (hv : x.End p → x.a.1 = x.b.1) : Free p 1 x := by
        constructor
        · rintro rfl
          have e := hv (.inl rfl)
          simp only [heading, e, lt_self_iff_false, ite_false]; split_ifs <;> decide
        · rintro rfl
          have e := hv (.inr rfl)
          simp only [heading, e, lt_self_iff_false, ite_false]; split_ifs <;> decide
      exact ⟨1, fun x hx => free x (fun e => (cross _ hx _ hs (touch e es)).1),
        fun y hy => free y (fun e => (cross _ hr _ hy (touch er e)).2.1)⟩
    obtain ⟨d, hd⟩ := a.gap p
    exact ⟨d, hd, empty ss hs d⟩
  obtain ⟨d, hd⟩ := b.gap p
  exact ⟨d, empty rs hr d, hd⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile.Run
