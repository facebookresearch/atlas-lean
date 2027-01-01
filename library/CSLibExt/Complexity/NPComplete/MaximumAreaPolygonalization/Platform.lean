/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Stream

/-!
# A board for the opened array

Read bounds for the raw coordinates from the allocated square of
each vertex. The terminal can be moved to the origin without
coinciding with any other vertex. Count the distinct lattice points
to bound the number of sites in the drawing.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Wires Lanes

private theorem stock {E : Type} [Fintype E] {g : Switch.Diagram E} {c : E → Cable}
    (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ i : p.Vertex, ∃ s ∈ chart c, p.atVertex i ∈ Stamp.stock v s := by
  intro p i
  have hm : p.atVertex i ∈ (∑ j, ({p.atVertex j} : Multiset Z)) := by
    rw [Multiset.mem_sum]
    exact ⟨i, Finset.mem_univ _, Multiset.mem_singleton.mpr rfl⟩
  rw [Bundles.count, Multiset.mem_sum] at hm
  obtain ⟨e, _, he⟩ := hm
  rw [Cable.supply c e v (h.fit e), Multiset.mem_bind] at he
  obtain ⟨s, hs, hi⟩ := he
  exact ⟨s, mem_chart c e (Multiset.mem_coe.mp hs), hi⟩

variable {m k : ℕ} {b : List Bool}

/-- The horizontal offset `baseX m k` is at least 10000 for all dimensions. -/
theorem baseX_lower (m k : ℕ) : 10000 ≤ baseX m k := by
  simp only [baseX, extent, show table.width = 2480000 from rfl,
    show table.height = 2280000 from rfl]
  omega

/-- The coordinates of every vertex before the extension are bounded
and lie strictly inside the right-facing cone. -/
theorem inside (i : (wires m k b).Vertex) :
    let z := (wires m k b).atVertex i
    Box (((draw table m k b).bound : ℤ) / 2) z ∧ |z.2| < z.1 := by
  obtain ⟨s, hs, hi⟩ := stock (weave m k b) (baseX m k, 1702500) i
  have hb := chart_district hs
  have hz := Stamp.in_square hi
  change (let z := (wires m k b).atVertex i
          let c := (baseX m k, (1702500 : ℤ)) + vector s.pose.addr
          c.1 - 10000 < z.1 ∧ z.1 ≤ c.1 + 10000 ∧ c.2 - 10000 < z.2 ∧ z.2 ≤ c.2 + 10000) at hz
  unfold district at hb
  simp only [Box, abs_le, abs_lt, draw, baseX, extent, vector, Prod.fst_add, Prod.snd_add,
    show table.width = 2480000 from rfl, show table.height = 2280000 from rfl] at hz ⊢
  omega

/-- An injection of a finite type into a square of radius at most half the bound
uses at most the cube of the bound, for bounds of at least 1000. -/
theorem count_grid {α : Type} [Fintype α] (z : α → Z) (h : Function.Injective z)
    {n : ℕ} (hn : 1000 ≤ n) (hb : ∀ x, Box ((n : ℤ) / 2) (z x)) :
    Fintype.card α ≤ n ^ 3 := by
  let f : α → Fin (n + 1) × Fin (n + 1) := fun x =>
    (⟨((z x).1 + (n : ℤ) / 2).toNat, by have := abs_le.mp (hb x).1; omega⟩,
     ⟨((z x).2 + (n : ℤ) / 2).toNat, by have := abs_le.mp (hb x).2; omega⟩)
  have hi : Function.Injective f := by
    intro x y e
    have hx := hb x
    have hy := hb y
    simp only [Box, abs_le] at hx hy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    apply h
    ext <;> omega
  apply (Fintype.card_le_of_injective f hi).trans
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ = n * n * 4 := by ring
    _ ≤ n * n * n := Nat.mul_le_mul_left _ (by omega)
    _ = n ^ 3 := by ring

variable [NeZero m] [NeZero k]

/-- For positive dimensions, the root vertex immediately after the cut. -/
def terminal (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :=
  (wires m k b).advance (openingAt m k b)

/-- For positive dimensions, the coordinates of the array after opening the wiring. -/
def pointAt (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :=
  Paths.coord (openingAt m k b)

/-- In positive dimensions, the coordinates are unchanged at every vertex except the root. -/
theorem unchanged {i : (wires m k b).Vertex} (hi : i ≠ terminal m k b) :
    pointAt m k b i = (wires m k b).atVertex i := by
  classical
  exact ite_eq_right hi

/-- For positive dimensions, the root has coordinates `(0, 0)`. -/
theorem at_root (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    pointAt m k b (terminal m k b) = (0, 0) := by
  simp [pointAt, terminal, Paths.coord]

/-- In positive dimensions, after moving the terminal, all site positions stay within half
the drawing bound in both coordinates. -/
theorem point_bound (i : (wires m k b).Vertex) :
    Box (((draw table m k b).bound : ℤ) / 2) (pointAt m k b i) := by
  by_cases h : i = terminal m k b
  · rw [h, at_root]
    simp [Box]
    omega
  rw [unchanged h]
  exact (inside i).1

/-- For positive dimensions, distinct vertices have distinct final coordinates. -/
theorem point_inj (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    Function.Injective (pointAt m k b) := by
  have h (x : (wires m k b).Vertex) (hx : x ≠ terminal m k b) :
      pointAt m k b x ≠ (0, 0) := by
    rw [unchanged hx]
    intro he
    have hu := (inside x).2
    rw [he] at hu
    simp at hu
  intro i j hij
  by_cases hi : i = terminal m k b <;> by_cases hj : j = terminal m k b
  · exact hi.trans hj.symm
  · exact (h j hj (hij.symm.trans (hi ▸ at_root m k b))).elim
  · exact (h i hi (hij.trans (hj ▸ at_root m k b))).elim
  rw [unchanged hi, unchanged hj] at hij
  exact (weave m k b).distinct _ hij

/-- For positive dimensions the site list and its coordinate bounds
give a placement of the opened paths at the supplied coordinates. -/
theorem placed (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    (wires m k b).Placed (Medial.advance (diagram m k b)) (openingAt m k b)
      (draw table m k b) (entry m k b) (pointAt m k b) := by
  classical
  have hl : 1000 ≤ (draw table m k b).bound := by simp only [draw]; omega
  have he := enumerated m k b
  refine ⟨(opening b _).internal, Paths.site_pos _ _, Paths.site_neighbors _ _, hl,
    ?_, he, start m k b, rfl, rfl, point_bound, ?_⟩
  · obtain ⟨l, hn, hc, hp⟩ := he
    have ht : l.toFinset = Finset.univ := by ext; simp [hc]
    have hc' : l.length = Fintype.card (wires m k b).Vertex := by
      rw [← List.toFinset_card_of_nodup hn, ht, Finset.card_univ]
    have heq := congrArg List.length hp
    rw [List.length_map, List.length_cons, hc'] at heq
    change (array table m k b).length + 1 ≤ _
    rw [← heq]
    exact count_grid _ (point_inj m k b) hl point_bound
  · intro i hi
    rw [unchanged hi]
    exact (inside i).2

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
