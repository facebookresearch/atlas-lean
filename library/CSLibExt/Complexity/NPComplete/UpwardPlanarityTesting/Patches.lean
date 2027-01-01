/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Mesh
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Abel

/-!
# Joining collections of oriented triangles

Record one dart for each side and one mark at the middle vertex of each transitive
triangle. Addition keeps all multiplicities. In particular, no check that sides are
paired or unique is needed until all the pieces have been put together. The joining rule
ensures connectivity across sides. A fan center can be left out of the record when its
spokes are paired and it has both marks: it can always be chosen fresh at assembly time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

/-- Side incidences with a forward flag, and the middle vertices counted with multiplicity. -/
abbrev Record := Multiset (Site × Site × Bool) × Multiset Site

/-- A dart of a counterclockwise triangle. The flag is true if the arc follows the dart. -/
def side (x y : Site) (b : Bool) : Record := ({(x, y, b)}, 0)

/-- A unit at the middle vertex of a transitive triangle. -/
def mark (x : Site) : Record := (0, {x})

/-- Two opposite incidences of the same arc. -/
def pair (x y : Site) (b : Bool) := side x y b + side y x (!b)

/-- A record built from transitive triangles by joining across common sides. -/
inductive Joined : Record → Prop
  | tri (x y z : Site) (b : Bool) : Joined (side x y b + side y z b + side z x (!b) + mark y)
  | add {p q : Record} {x y : Site} {b : Bool} (l : Joined p) (r : Joined q)
      (e : (x, y, b) ∈ p.1) (f : (y, x, !b) ∈ q.1) : Joined (p + q)

/-- Darts with their orientation flags forgotten. -/
def darts (p : Record) := p.1.map fun t => (t.1, t.2.1)

/-- Final incidence and angle conditions with two exceptional vertices. -/
structure Closed (a c : Site) (p : Record) : Prop where
  simple : (darts p).Nodup
  ne : ∀ ⦃x y b⦄, (x, y, b) ∈ p.1 → x ≠ y
  rev : ∀ ⦃x y b⦄, (x, y, b) ∈ p.1 → (y, x, !b) ∈ p.1
  angle : ∀ ⦃x y b⦄, (x, y, b) ∈ p.1 → p.2.count x = if x = a ∨ x = c then 0 else 2

/-- For any exceptional sites `a,c` and record `r`, some extra record `t` makes `p + t`
joined and preserves `Closed a c` when added to `p + r`. -/
def Tiled (p : Record) : Prop := ∀ (a c : Site) (r : Record), ∃ t : Record,
    Joined (p + t) ∧ (Closed a c (p + r) → Closed a c (p + t + r))

variable {p q : Record} {x y : Site} {b : Bool}

/-- One transitive triangle is a tile, with either direction for the two consecutive arcs. -/
theorem Tiled.tri (x y z : Site) (b : Bool) :
    Tiled (side x y b + side y z b + side z x (!b) + mark y) := by
  exact fun _ _ _ => ⟨0, by rw [add_zero]; exact .tri .., by simp⟩

/-- Glue along a side with opposite incidences. -/
theorem Tiled.add (l : Tiled p) (r : Tiled q) (e : (x, y, b) ∈ p.1)
    (f : (y, x, !b) ∈ q.1) : Tiled (p + q) := by
  intro a c u
  obtain ⟨s, hs, cs⟩ := l a c (q + u)
  obtain ⟨t, ht, ct⟩ := r a c (p + s + u)
  refine ⟨s + t, ?_, fun h => ?_⟩
  · rw [add_add_add_comm]
    exact hs.add ht (Multiset.mem_add.mpr (.inl e)) (Multiset.mem_add.mpr (.inl f))
  · rw [add_assoc p q] at h
    have i := cs h
    rw [← add_assoc, add_comm (p + s) q, add_assoc] at i
    convert ct i using 1
    abel

/-- Paired spokes about a point with the flags read outwards. -/
def spokes (z : Site) (l : List (Site × Bool)) : Record :=
  (l.map fun t => pair z t.1 t.2).sum

private theorem spokes_mem {z u v : Site} {l : List (Site × Bool)} :
    (u, v, b) ∈ (spokes z l).1 ↔ (u = z ∧ (v, b) ∈ l) ∨ (v = z ∧ (u, !b) ∈ l) := by
  induction l with
  | nil => simp [spokes]
  | cons t l ih =>
    change (u, v, b) ∈ (pair z t.1 t.2 + spokes z l).1 ↔ _
    obtain ⟨i, j⟩ := t
    simp only [pair, side, Prod.fst_add, Multiset.mem_add, Multiset.mem_singleton,
      Prod.mk.injEq, ih, List.mem_cons]
    cases b <;> cases j <;> grind only

private theorem spokes_marks (z : Site) (l : List (Site × Bool)) : (spokes z l).2 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change (pair z t.1 t.2 + spokes z l).2 = 0
    simp [pair, side, ih]

private theorem spokes_darts {z : Site} {l : List (Site × Bool)}
    (s : (l.map Prod.fst).Nodup) (n : z ∉ l.map Prod.fst) : (darts (spokes z l)).Nodup := by
  induction l with
  | nil => simp [darts, spokes]
  | cons t l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at s n
    have h := ih s.2 n.2
    change (darts (pair z t.1 t.2 + spokes z l)).Nodup
    unfold darts at h ⊢
    simp only [pair, side, Prod.fst_add, Multiset.map_add, Multiset.map_singleton,
      Multiset.nodup_add, Multiset.nodup_singleton, h, Multiset.disjoint_left, Multiset.mem_add,
      Multiset.mem_singleton, Multiset.mem_map, Prod.exists, spokes_mem]
    simp only [List.mem_map, Prod.exists] at s
    grind

private def names (p : Record) : Finset Site :=
  (p.1.map Prod.fst).toFinset ∪ (p.1.map fun e => e.2.1).toFinset ∪ p.2.toFinset

/-- Hide a fresh center with two marks and a pair of darts to each of several distinct
boundary vertices. Each boundary vertex already has a dart in the visible part. -/
theorem Tiled.hide (l : List (Site × Bool)) (s : (l.map Prod.fst).Nodup)
    (inc : ∀ u ∈ l.map Prod.fst, ∃ v b, (u, v, b) ∈ p.1)
    (h : ∀ s : Finset Site, ∃ z ∉ s, Tiled (p + spokes z l + mark z + mark z)) : Tiled p := by
  intro a c r
  obtain ⟨z, hz, tile⟩ := h
    (insert a (insert c (names (p + r) ∪ (l.map Prod.fst).toFinset)))
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hz
  obtain ⟨za, zc, hn, nl⟩ := hz
  simp only [names, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map, not_or] at hn
  have outside {u v : Site} {b : Bool} (m : (u, v, b) ∈ (p + r).1) : u ≠ z ∧ v ≠ z :=
    ⟨fun e => hn.1.1 ⟨_, m, e⟩, fun e => hn.1.2 ⟨_, m, e⟩⟩
  obtain ⟨t, ht, ct⟩ := tile a c r
  refine ⟨spokes z l + mark z + mark z + t, by simpa only [add_assoc] using ht, fun m => ?_⟩
  simp only [← add_assoc] at ct ⊢
  apply ct
  rw [add_right_comm _ (mark z) r, add_right_comm _ (mark z) r, add_right_comm _ (spokes z l) r]
  have mem {u v : Site} {b : Bool} : (u, v, b) ∈ (p + r + spokes z l + mark z + mark z).1 ↔
      (u, v, b) ∈ (p + r).1 ∨ (u = z ∧ (v, b) ∈ l) ∨ (v = z ∧ (u, !b) ∈ l) := by
    simp only [mark, Prod.fst_add, add_zero, Multiset.mem_add, spokes_mem]
  have away {u : Site} {b : Bool} (e : (u, b) ∈ l) : u ≠ z :=
    fun eq => nl (List.mem_map.mpr ⟨_, e, eq⟩)
  refine ⟨?_, fun u v b e => ?_, fun u v b e => ?_, fun u v b e => ?_⟩
  · simp only [mark, darts, Prod.fst_add, add_zero, Multiset.map_add, Multiset.nodup_add]
    -- Separate old darts from spokes before splitting the old record.
    have old := m.simple
    have new := spokes_darts s nl
    simp only [darts, Prod.fst_add, Multiset.map_add, Multiset.nodup_add] at old new
    refine ⟨old, new, Multiset.disjoint_left.mpr ?_⟩
    rw [← Multiset.map_add]
    rintro _ h₁ h₂
    obtain ⟨⟨u, v, b⟩, e, rfl⟩ := Multiset.mem_map.mp h₁
    obtain ⟨⟨i, j, d⟩, g, eq⟩ := Multiset.mem_map.mp h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have := outside e
    grind [spokes_mem]
  · rcases mem.mp e with g | ⟨rfl, g⟩ | ⟨rfl, g⟩
    · exact m.ne g
    · exact (away g).symm
    · exact away g
  · rw [mem] at e ⊢
    rcases e with g | g | g
    · exact .inl (m.rev g)
    · exact .inr (.inr (by simpa using g))
    · exact .inr (.inl g)
  · change ((p + r).2 + (spokes z l).2 + {z} + {z} : Multiset Site).count u = _
    rw [spokes_marks, add_zero, Multiset.count_add, Multiset.count_add, Multiset.count_singleton]
    by_cases eq : u = z
    · subst u
      rw [Multiset.count_eq_zero_of_notMem hn.2]
      simp [za, zc]
    simp only [eq, ↓reduceIte, add_zero]
    rcases mem.mp e with g | ⟨g, _⟩ | ⟨_, g⟩
    · exact m.angle g
    · contradiction
    · obtain ⟨w, i, k⟩ := inc u (List.mem_map.mpr ⟨_, g, rfl⟩)
      exact m.angle (Multiset.mem_add.mpr (.inl k))

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
