/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.LocalRule

/-!
# Transferring geometric colorings

A translation moves the points and the directed pairs together. To
join two lists it suffices that their common vertices are ordinary and
that the diagonal values agree there. At a gate all neighbors still
belong to its own list, so the exact-one condition does not change.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

variable {rs ss : List Run} {g : Point → Bool} {f : Run → Bool}
  {a b : Point → Point → Bool}

/-- All points occurring as ends of segments. -/
def Live (rs : List Run) (p : Point) := ∃ q, (p, q) ∈ darts rs

theorem live_iff {p : Point} : Live rs p ↔ ∃ r ∈ rs, r.End p := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨r, hr, e⟩ := dart_iff.mp h
    exact ⟨_, hr, e.imp And.left And.left⟩
  rintro ⟨r, hr, rfl | rfl⟩
  · exact ⟨_, dart_iff.mpr ⟨_, hr, .inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨_, dart_iff.mpr ⟨_, hr, .inr ⟨rfl, rfl⟩⟩⟩

theorem dart_shift (o p q : Point) :
    (o + p, o + q) ∈ darts (rs.map (Run.shift o)) ↔ (p, q) ∈ darts rs := by
  rw [dart_iff, dart_iff]
  constructor
  · rintro ⟨s, hs, pair⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact ⟨r, hr, by simpa [Run.shift] using pair⟩
  rintro ⟨r, hr, h⟩
  exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, by simpa [Run.shift] using h⟩

theorem translate (o : Point) :
    Colored (rs.map (Run.shift o)) g f a ↔
      Colored rs (fun p => g (o + p)) (fun r => f (r.shift o)) (fun p q => a (o + p) (o + q)) := by
  have one (p) : (∃! z, (o + p, z) ∈ darts (rs.map (Run.shift o)) ∧ a (o + p) z = true) ↔
      ∃! z, (p, z) ∈ darts rs ∧ a (o + p) (o + z) = true := by
    symm
    apply (Equiv.addLeft o).existsUnique_congr
    intro z
    exact and_congr (dart_shift o p z).symm Iff.rfl
  constructor
  · intro h
    exact ⟨fun r hr => h.along _ (List.mem_map.mpr ⟨r, hr, rfl⟩),
      fun p q hd => h.signal _ _ ((dart_shift o p q).mpr hd),
      fun p q hd hg => (one _).mp (h.test _ _ ((dart_shift o p q).mpr hd) hg)⟩
  intro h
  constructor
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact h.along _ hr
  · intro p q
    obtain ⟨x, rfl⟩ := (Equiv.addLeft o).surjective p
    obtain ⟨y, rfl⟩ := (Equiv.addLeft o).surjective q
    exact fun hd => h.signal x y ((dart_shift o x y).mp hd)
  intro p q
  obtain ⟨x, rfl⟩ := (Equiv.addLeft o).surjective p
  obtain ⟨y, rfl⟩ := (Equiv.addLeft o).surjective q
  exact fun hd hg => (one x).mpr (h.test x y ((dart_shift o x y).mp hd) hg)

/-- Agreement of the diagonal and all occupied ends of the listed segments. -/
def Same (rs : List Run) (a b : Point → Point → Bool) :=
  ∀ p, Live rs p → a p p = b p p ∧ ∀ q, (p, q) ∈ darts rs → a p q = b p q

/-- Updating functions outside the ends of the drawn runs has no effect. -/
theorem Colored.change {g' : Point → Bool} {f' : Run → Bool} (h : Colored rs g f a)
    (gate : ∀ p, Live rs p → g' p = g p) (wire : ∀ r ∈ rs, f' r = f r)
    (colors : Same rs b a) : Colored rs g' f' b := by
  have eq (p q) (hd : (p, q) ∈ darts rs) := (colors p ⟨q, hd⟩).2 q hd
  constructor
  · intro r hr
    rw [eq _ _ (dart_iff.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩),
      eq _ _ (dart_iff.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩), wire r hr, h.along r hr]
  · intro p q hd hg
    rw [eq p q hd, (colors p ⟨q, hd⟩).1]
    exact h.signal _ _ hd ((gate p ⟨q, hd⟩).symm.trans hg)
  intro p q hd hg
  apply (existsUnique_congr _).mp (h.test p q hd ((gate p ⟨q, hd⟩).symm.trans hg))
  intro z
  by_cases e : (p, z) ∈ darts rs
  · rw [eq p z e]
  simp [e]

theorem colored_append (common : ∀ p, Live rs p → Live ss p → g p = false) :
    Colored (rs ++ ss) g f a ↔ Colored rs g f a ∧ Colored ss g f a := by
  have join (p q) : (p, q) ∈ darts (rs ++ ss) ↔ (p, q) ∈ darts rs ∨ (p, q) ∈ darts ss := by
    simp [darts]
  have l (p q) (hd : (p, q) ∈ darts rs) (hg : g p = true) :
      (∃! z, (p, z) ∈ darts (rs ++ ss) ∧ a p z = true) ↔
        ∃! z, (p, z) ∈ darts rs ∧ a p z = true := by
    have off (z) : (p, z) ∉ darts ss := fun h => by
      rw [common p ⟨q, hd⟩ ⟨z, h⟩] at hg; contradiction
    simp only [join, off, or_false]
  have r (p q) (hd : (p, q) ∈ darts ss) (hg : g p = true) :
      (∃! z, (p, z) ∈ darts (rs ++ ss) ∧ a p z = true) ↔
        ∃! z, (p, z) ∈ darts ss ∧ a p z = true := by
    have off (z) : (p, z) ∉ darts rs := fun h => by
      rw [common p ⟨z, h⟩ ⟨q, hd⟩] at hg; contradiction
    simp only [join, off, false_or]
  constructor
  · intro h
    exact ⟨⟨fun _ hr => h.along _ (List.mem_append_left _ hr),
      fun p q hd => h.signal _ _ ((join p q).mpr (.inl hd)),
      fun p q hd hg => (l p q hd hg).mp (h.test _ _ ((join p q).mpr (.inl hd)) hg)⟩,
      ⟨fun _ hs => h.along _ (List.mem_append_right _ hs),
      fun p q hd => h.signal _ _ ((join p q).mpr (.inr hd)),
      fun p q hd hg => (r p q hd hg).mp (h.test _ _ ((join p q).mpr (.inr hd)) hg)⟩⟩
  rintro ⟨x, y⟩
  exact ⟨fun s hs => (List.mem_append.mp hs).elim (x.along s) (y.along s),
    fun p q hd => ((join p q).mp hd).elim (x.signal p q) (y.signal p q),
    fun p q hd hg => ((join p q).mp hd).elim (fun t => (l _ _ t hg).mpr (x.test _ _ t hg))
      (fun t => (r _ _ t hg).mpr (y.test _ _ t hg))⟩

/-- Choose the left coloring on its support. On the overlap every port
has the common diagonal value, even those coming from the right. -/
theorem combine (left : Colored rs g f a) (right : Colored ss g f b)
    (common : ∀ p, Live rs p → Live ss p → g p = false ∧ a p p = b p p) :
    ∃ c, Colored (rs ++ ss) g f c ∧ Same rs c a ∧ Same ss c b := by
  classical
  let c (p q : Point) := if Live rs p then if Live ss p then a p p else a p q else b p q
  have l : Same rs c a := by
    intro p hp
    by_cases hs : Live ss p
    · simp only [c, hp, hs, ite_true, true_and]
      exact fun q h => (left.signal _ _ h (common p hp hs).1).symm
    simp [c, hp, hs]
  have r : Same ss c b := by
    intro p hp
    by_cases hr : Live rs p
    · obtain ⟨off, eq⟩ := common p hr hp
      simp only [c, hr, hp, ite_true, eq, true_and]
      exact fun q h => (right.signal _ _ h off).symm
    simp [c, hr]
  refine ⟨c, (colored_append (fun p x y => (common p x y).1)).mpr ?_, l, r⟩
  exact ⟨left.change (fun _ _ => rfl) (fun _ _ => rfl) l,
    right.change (fun _ _ => rfl) (fun _ _ => rfl) r⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
