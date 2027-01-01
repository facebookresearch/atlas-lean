/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatNPComplete
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.GraphTheory.HamiltonianBook.Drawing

/-!
# SAT reduces to MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3

This module proves `satDec_polyManyOneRed_monopolarityC4ToC8FreePlanarSubcubic` by a reduction
from PLANAR MONOTONE RECTILINEAR 3SAT.

Let `A` be the stable set of a monopolar partition. At most one of two adjacent vertices is in `A`.
If a vertex of a triangle has a neighbour that is not adjacent to the rest of the triangle, then
exactly one of the two is in `A`. So in a chain of triangles, each joined to the next by an edge, at
least one of the two outer neighbours of the chain is in `A`.

* Every leg of a clause gets a *cell* on 19 vertices: a ring through six vertices joined by edges
  and by chains of triangles in turn, so that every other one of the six is in `A`. The literal of
  the leg is true when vertex 5 of its cell is not in `A`.
* Two edges join the cells of consecutive legs of a variable. They force the two literals to agree
  when both legs are on the same side of the line, and to differ otherwise.
* The vertices 6 of the cells of a clause form a path on three vertices, so one of them is in `A`,
  and vertex 5 of that cell is not. A clause with one or two literals repeats its first leg.
* A malformed instance or one with an empty clause goes to a fixed no-instance.

For planarity, the cells lie along the spine of a two-page book in the order of the legs, with the
paths of the positive clauses on one page and those of the negative clauses on the other.

## References

For the underlying NP-hardness result:

* V. B. Le and R. Nevries, "Complexity and algorithms for recognizing polar and monopolar
  graphs", Theoretical Computer Science 528 (2014), 1-11, doi:10.1016/j.tcs.2014.01.032;
* V. B. Le and R. Nevries, "Recognizing polar planar graphs using new results for monopolarity",
  ISAAC 2011, Lecture Notes in Computer Science 7074 (2011), 120-129,
  doi:10.1007/978-3-642-25591-5_14;
* recorded in G. Philip and S. T. Sridhara, "Faster algorithms for graph monopolarity",
  arXiv:2410.06337 (2024), Section 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic

/-! ### The gadget graph -/

-- The legs `0, …, size - 1` of the clauses, three to a clause: the variable of a leg, its place on
-- the line, and whether its clause is drawn above the line.
private structure Layout where
  size : ℕ
  own : ℕ → ℕ
  key : ℕ → ℕ
  up : ℕ → Bool

-- Vertex `x.2 < 19` of the cell of leg `x.1`.
private abbrev Spot := ℕ × ℕ

-- The edges of a cell. The ring is 0-1-3-4-5-7-9-10-11-12-14-15-17-18, its triangles have the third
-- vertices 2, 8, 13, 16, and 6 is the vertex on the path of the clause.
private def cell : List Spot :=
  [(0, 1), (1, 2), (2, 3), (1, 3), (3, 4), (4, 5), (5, 6), (5, 7), (7, 8), (8, 9), (7, 9), (9, 10),
   (10, 11), (11, 12), (12, 13), (13, 14), (12, 14), (14, 15), (15, 16), (16, 17), (15, 17),
   (17, 18), (0, 18)]

-- The edges from a cell to the next one, for legs on the same side and on opposite sides.
private def joints (same : Bool) : List Spot :=
  if same then [(11, 4), (18, 0)] else [(11, 0), (18, 4)]

-- Leg `l` is the next leg of the variable of `k`.
private def Next (T : Layout) (k l : ℕ) : Prop :=
  T.own k = T.own l ∧ T.key k < T.key l ∧ ∀ j < T.size, ¬ (T.key k < T.key j ∧ T.key j < T.key l)

private def Arc (T : Layout) (x y : Spot) : Prop :=
  (x.1 = y.1 ∧ (x.2, y.2) ∈ cell) ∨
  (Next T x.1 y.1 ∧ (x.2, y.2) ∈ joints (T.up x.1 == T.up y.1)) ∨
  (x.1 / 3 = y.1 / 3 ∧ y.1 = x.1 + 1 ∧ x.2 = 6 ∧ y.2 = 6)

private def Rel (T : Layout) (x y : Spot) : Prop := Arc T x y ∨ Arc T y x

-- The legs come from a crossing-free drawing: clauses on one side do not interleave, and the legs
-- of a variable are not separated by a leg of another variable.
private structure Good (T : Layout) : Prop where
  triple : 3 ∣ T.size
  inj : ∀ k < T.size, ∀ l < T.size, T.key k = T.key l → k = l
  side : ∀ k l, k / 3 = l / 3 → T.up k = T.up l
  flat : ∀ a < T.size, ∀ b < T.size, ∀ c < T.size, ∀ d < T.size, a / 3 = b / 3 → c / 3 = d / 3 →
    a / 3 ≠ c / 3 → T.up a = T.up c → ¬ (T.key a < T.key c ∧ T.key c < T.key b ∧ T.key b < T.key d)
  solid : ∀ k < T.size, ∀ l < T.size, ∀ m < T.size, T.own k = T.own m →
    T.key k < T.key l → T.key l < T.key m → T.own l = T.own k

-- The vertices of the graph are numbered cell by cell.
private def loc (u : ℕ) : Spot := (u / 19, u % 19)

private theorem loc_lt {n : ℕ} (u : Fin (19 * n)) : (loc u).1 < n ∧ (loc u).2 < 19 := by
  have := u.isLt
  unfold loc
  dsimp only
  omega

private theorem loc_inj {n : ℕ} {u v : Fin (19 * n)} (h : loc u = loc v) : u = v := by
  simp only [loc, Prod.mk.injEq] at h
  ext
  omega

/-! ### Neighbours -/

private theorem mem_joints {s : Bool} {a b : ℕ} (h : (a, b) ∈ joints s) :
    (a = 11 ∧ b = 4 ∧ s = true) ∨ (a = 18 ∧ b = 0 ∧ s = true) ∨
    (a = 11 ∧ b = 0 ∧ s = false) ∨ (a = 18 ∧ b = 4 ∧ s = false) := by
  cases s <;> simp_all [joints]

-- The neighbours of a vertex in its cell.
private def beside : ℕ → List ℕ
  | 0 => [1, 18] | 1 => [0, 2, 3] | 2 => [1, 3] | 3 => [1, 2, 4] | 4 => [3, 5] | 5 => [4, 6, 7]
  | 6 => [5] | 7 => [5, 8, 9] | 8 => [7, 9] | 9 => [7, 8, 10] | 10 => [9, 11] | 11 => [10, 12]
  | 12 => [11, 13, 14] | 13 => [12, 14] | 14 => [12, 13, 15] | 15 => [14, 16, 17] | 16 => [15, 17]
  | 17 => [15, 16, 18] | 18 => [0, 17] | _ => []

private theorem mem_beside : ∀ e ∈ cell, e.2 ∈ beside e.1 ∧ e.1 ∈ beside e.2 := by decide

private theorem rel_cases {T : Layout} {k a l b : ℕ} (h : Rel T (k, a) (l, b)) :
    (l = k ∧ b ∈ beside a) ∨
    (Next T k l ∧ ((a = 11 ∧ b = 4 ∧ T.up k = T.up l) ∨ (a = 18 ∧ b = 0 ∧ T.up k = T.up l) ∨
      (a = 11 ∧ b = 0 ∧ T.up k ≠ T.up l) ∨ (a = 18 ∧ b = 4 ∧ T.up k ≠ T.up l))) ∨
    (Next T l k ∧ ((b = 11 ∧ a = 4 ∧ T.up l = T.up k) ∨ (b = 18 ∧ a = 0 ∧ T.up l = T.up k) ∨
      (b = 11 ∧ a = 0 ∧ T.up l ≠ T.up k) ∨ (b = 18 ∧ a = 4 ∧ T.up l ≠ T.up k))) ∨
    (k / 3 = l / 3 ∧ (l = k + 1 ∨ k = l + 1) ∧ a = 6 ∧ b = 6) := by
  rcases h with (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩) | (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩)
  · exact .inl ⟨h.symm, (mem_beside _ h').1⟩
  · have := mem_joints h'
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at this
    exact .inr (.inl ⟨h, this⟩)
  · exact .inr (.inr (.inr ⟨h, .inl h', h''⟩))
  · exact .inl ⟨h, (mem_beside _ h').2⟩
  · have := mem_joints h'
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at this
    exact .inr (.inr (.inl ⟨h, this⟩))
  · exact .inr (.inr (.inr ⟨h.symm, .inr h', h''.2, h''.1⟩))

private theorem Next.ne {T : Layout} {k l : ℕ} (h : Next T k l) : k ≠ l := by
  rintro rfl
  exact lt_irrefl _ h.2.1

private theorem rel_same {T : Layout} {k a b : ℕ} : Rel T (k, a) (k, b) ↔ b ∈ beside a := by
  constructor
  · intro r
    rcases rel_cases r with h | ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact h.2
    · exact (h.ne rfl).elim
    · exact (h.ne rfl).elim
    · omega
  · intro h
    have ha : a < 19 := by
      by_contra ha
      have : beside a = [] := by unfold beside; split <;> first | rfl | omega
      simp [this] at h
    rcases (by decide : ∀ a < 19, ∀ b ∈ beside a, (a, b) ∈ cell ∨ (b, a) ∈ cell) a ha b h with h | h
    · exact .inl (.inl ⟨rfl, h⟩)
    · exact .inr (.inl ⟨rfl, h⟩)

private theorem next_unique {T : Layout} (hT : Good T) {k l l' : ℕ} (hl : l < T.size)
    (hl' : l' < T.size) (h : Next T k l) (h' : Next T k l') : l = l' := by
  apply hT.inj l hl l' hl'
  have := h.2.2 l' hl'
  have := h'.2.2 l hl
  have := h.2.1
  have := h'.2.1
  omega

private theorem prev_unique {T : Layout} (hT : Good T) {k k' l : ℕ} (hk : k < T.size)
    (hk' : k' < T.size) (h : Next T k l) (h' : Next T k' l) : k = k' := by
  apply hT.inj k hk k' hk'
  have := h.2.2 k' hk'
  have := h'.2.2 k hk
  have := h.2.1
  have := h'.2.1
  omega

-- A vertex other than 6 has at most one neighbour in another cell.
private theorem outside_unique {T : Layout} (hT : Good T) {k a l b m c : ℕ} (ha : a ≠ 6)
    (hl : l < T.size) (hm : m < T.size) (h : Rel T (k, a) (l, b)) (h' : Rel T (k, a) (m, c))
    (hlk : l ≠ k) (hmk : m ≠ k) : l = m ∧ b = c := by
  rcases rel_cases h with ⟨rfl, -⟩ | ⟨h, g⟩ | ⟨h, g⟩ | h <;>
    rcases rel_cases h' with ⟨rfl, -⟩ | ⟨h', g'⟩ | ⟨h', g'⟩ | h' <;> try omega
  · obtain rfl := next_unique hT hl hm h h'
    refine ⟨rfl, ?_⟩
    by_cases e : T.up k = T.up l <;>
      simp only [e, ne_eq, not_true, and_false, or_false, and_true, not_false_iff, false_or]
        at g g' <;> omega
  · obtain rfl := prev_unique hT hl hm h h'
    refine ⟨rfl, ?_⟩
    by_cases e : T.up l = T.up k <;>
      simp only [e, ne_eq, not_true, and_false, or_false, and_true, not_false_iff, false_or]
        at g g' <;> omega

private theorem few_neighbours {T : Layout} (hT : Good T) {k a : ℕ} (ha : a < 19) :
    ∃ s : List Spot, s.length ≤ 3 ∧ ∀ y : Spot, y.1 < T.size → Rel T (k, a) y → y ∈ s := by
  by_cases h6 : a = 6
  · subst h6
    refine ⟨[(k, 5), (k + 1, 6), (k - 1, 6)], by simp, ?_⟩
    rintro ⟨l, b⟩ hl r
    rcases rel_cases r with h | ⟨-, h⟩ | ⟨-, h⟩ | h
    · simp_all [beside]
    · omega
    · omega
    · obtain ⟨-, rfl | rfl, -, rfl⟩ := h <;> simp
  by_cases he : ∃ y : Spot, y.1 < T.size ∧ Rel T (k, a) y ∧ y.1 ≠ k
  · obtain ⟨⟨m, c⟩, hm, r, hne⟩ := he
    have hp : a ∈ [0, 4, 11, 18] := by
      rcases rel_cases r with h | ⟨-, h⟩ | ⟨-, h⟩ | h
      · exact (hne h.1).elim
      · rcases h with h | h | h | h <;> simp [h]
      · rcases h with h | h | h | h <;> simp [h]
      · omega
    refine ⟨(m, c) :: (beside a).map (k, ·), ?_, ?_⟩
    · have : ∀ a ∈ [0, 4, 11, 18], (beside a).length ≤ 2 := by decide
      simpa [Nat.lt_succ_iff] using this a hp
    · rintro ⟨l, b⟩ hl r'
      by_cases h : l = k
      · subst h
        simp [rel_same.mp r']
      · obtain ⟨rfl, rfl⟩ := outside_unique hT h6 hl hm r' r h hne
        simp
  · push Not at he
    refine ⟨(beside a).map (k, ·), ?_, ?_⟩
    · have : ∀ a < 19, (beside a).length ≤ 3 := by decide
      simpa using this a ha
    · rintro ⟨l, b⟩ hl r
      obtain rfl : l = k := he _ hl r
      exact List.mem_map.mpr ⟨b, rel_same.mp r, rfl⟩

open Classical in
private theorem degree_le {T : Layout} (hT : Good T) {G : SimpleGraph (Fin (19 * T.size))}
    (hG : ∀ u v, G.Adj u v ↔ Rel T (loc u) (loc v)) (v : Fin (19 * T.size)) : G.degree v ≤ 3 := by
  obtain ⟨s, hs, h⟩ := few_neighbours hT (k := (loc v).1) (loc_lt v).2
  rw [← G.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ fun (u v : Fin (19 * T.size)) => loc_inj (u := u) (v := v)]
  refine (Finset.card_le_card (t := s.toFinset) ?_).trans (s.toFinset_card_le.trans hs)
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  rw [SimpleGraph.mem_neighborFinset, hG] at hu
  exact List.mem_toFinset.mpr (h _ (loc_lt u).1 hu)

/-! ### Planarity

The spine order runs through the cells in the order of the legs, and through each cell in the order
of its numbering. The edges of a cell lie on the page opposite to its clause.
-/

private def place (T : Layout) (x : Spot) : ℕ := 19 * T.key x.1 + x.2

-- The page of the edge from `x` to a vertex `y` further to the right.
private def page (T : Layout) (x y : Spot) : Bool :=
  if x.1 = y.1 then !T.up x.1 else if x.2 = 18 then T.up y.1 else T.up x.1

private theorem cell_order : ∀ e ∈ cell, e.1 < e.2 ∧ e.2 < 19 := by decide

private theorem cell_flat : ∀ e ∈ cell, ∀ f ∈ cell, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) := by
  decide

-- An edge from `x` to a vertex `y` further to the right.
private def Shape (T : Layout) (x y : Spot) : Prop :=
  (x.1 = y.1 ∧ (x.2, y.2) ∈ cell) ∨
  (Next T x.1 y.1 ∧ (x.2, y.2) ∈ joints (T.up x.1 == T.up y.1)) ∨
  (x.1 / 3 = y.1 / 3 ∧ x.1 ≠ y.1 ∧ x.2 = 6 ∧ y.2 = 6)

private theorem shape_of_rel {T : Layout} {x y : Spot} (h : Rel T x y)
    (hp : place T x < place T y) : Shape T x y := by
  unfold place at hp
  rcases h with (⟨h, h'⟩ | h | ⟨h, h', h''⟩) | (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩)
  · exact .inl ⟨h, h'⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h, by omega, h''⟩)
  · have := cell_order _ h'
    rw [h] at hp
    dsimp at this
    omega
  · have := h.2.1
    rcases mem_joints h' with h | h | h | h <;> omega
  · exact .inr (.inr ⟨h.symm, by omega, h''.2, h''.1⟩)

-- No leg lies strictly between consecutive legs of a variable.
private theorem Next.between {T : Layout} (hT : Good T) {k l m : ℕ} (hk : k < T.size)
    (hl : l < T.size) (hm : m < T.size) (h : Next T k l) (h₁ : T.key k ≤ T.key m)
    (h₂ : T.key m ≤ T.key l) : m = k ∨ m = l := by
  by_contra! hc
  have := h.2.2 m hm
  have : T.key m ≠ T.key k := fun e => hc.1 (hT.inj m hm k hk e)
  have : T.key m ≠ T.key l := fun e => hc.2 (hT.inj m hm l hl e)
  omega

-- Edges that cross along the spine lie on different pages.
private theorem pages_differ {T : Layout} (hT : Good T) {x y z w : Spot}
    (hx : x.1 < T.size ∧ x.2 < 19) (hy : y.1 < T.size ∧ y.2 < 19) (hz : z.1 < T.size ∧ z.2 < 19)
    (hw : w.1 < T.size ∧ w.2 < 19) (h : Shape T x y) (h' : Shape T z w)
    (h₁ : place T x < place T z) (h₂ : place T z < place T y) (h₃ : place T y < place T w) :
    page T x y ≠ page T z w := by
  obtain ⟨k, a⟩ := x
  obtain ⟨l, b⟩ := y
  obtain ⟨m, c⟩ := z
  obtain ⟨n, d⟩ := w
  unfold place at h₁ h₂ h₃
  unfold Shape at h h'
  dsimp only at *
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  obtain ⟨hz, hz'⟩ := hz
  obtain ⟨hw, hw'⟩ := hw
  rcases h with ⟨rfl, h⟩ | ⟨h, hj⟩ | ⟨h, hne, rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, h'⟩ | ⟨h', hj'⟩ | ⟨h', hne', rfl, rfl⟩
  · -- two edges of cells
    obtain rfl := hT.inj k hx m hz (by omega)
    exact (cell_flat _ h _ h' (by dsimp; omega)).elim
  · -- an edge of a cell and a joint
    obtain rfl := hT.inj k hx m hz (by omega)
    have hc : c = 11 := by rcases mem_joints hj' with h | h | h | h <;> omega
    subst hc
    simp [page, h'.ne]
  · -- an edge of a cell and an edge of a clause
    obtain rfl := hT.inj k hx m hz (by omega)
    simp [page, hne']
  · -- a joint and an edge of a cell
    obtain rfl := hT.inj l hy m hz (by omega)
    have hkl := h.ne
    have hb : 0 < b := by omega
    rcases mem_joints hj with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · simp_all [page]
    · omega
    · omega
    · simp_all [page]
  · -- two joints
    have := h.2.1
    have := h'.2.1
    rcases h.between hT hx hy hz (by omega) (by omega) with rfl | rfl
    · obtain rfl := next_unique hT hy hw h h'
      have hmn := h.ne
      rcases mem_joints hj with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
        rcases mem_joints hj' with
          ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
        simp_all [page]
    · rcases mem_joints hj with h | h | h | h <;>
        rcases mem_joints hj' with h' | h' | h' | h' <;> omega
  · -- a joint and an edge of a clause
    rcases h.between hT hx hy hz (by omega) (by omega) with rfl | rfl <;>
      rcases mem_joints hj with h | h | h | h <;> omega
  · -- an edge of a clause and an edge of a cell
    obtain rfl := hT.inj l hy m hz (by omega)
    simp [page, hne, hT.side k l h]
  · -- an edge of a clause and a joint
    rcases h'.between hT hz hw hy (by omega) (by omega) with rfl | rfl <;>
      rcases mem_joints hj' with h | h | h | h <;> omega
  · -- two edges of clauses
    by_cases hc : k / 3 = m / 3
    · have h₁' : k ≠ m := by rintro rfl; omega
      have h₂' : m ≠ l := by rintro rfl; omega
      have h₃' : l ≠ n := by rintro rfl; omega
      have h₄' : k ≠ n := by rintro rfl; omega
      omega
    · have := hT.flat k hx l hy m hz n hw h h' hc
      intro he
      simp only [page, hne, hne', ite_false] at he
      exact this (by simpa using he) (by omega)

private theorem planar {T : Layout} (hT : Good T) {G : SimpleGraph (Fin (19 * T.size))}
    (hG : ∀ u v, G.Adj u v ↔ Rel T (loc u) (loc v)) : G.IsPlanar := by
  let pos : Fin (19 * T.size) → ℕ := fun u => place T (loc u)
  have inj : Function.Injective pos := by
    intro u v h
    have hu := loc_lt u
    have hv := loc_lt v
    unfold pos place at h
    have h₁ := hT.inj _ hu.1 _ hv.1 (by omega)
    rw [h₁] at h
    exact loc_inj (Prod.ext h₁ (by omega))
  let color : Sym2 (Fin (19 * T.size)) → Fin 2 := Sym2.lift ⟨fun u v =>
    if pos u < pos v then finTwoEquiv.symm (page T (loc u) (loc v))
      else finTwoEquiv.symm (page T (loc v) (loc u)), fun u v => by
        rcases lt_trichotomy (pos u) (pos v) with h | h | h
        · simp [h, h.not_gt]
        · rw [inj h]
        · simp [h, h.not_gt]⟩
  have main : ∀ x y z w : Fin (19 * T.size), G.Adj x y → G.Adj z w → pos x < pos z →
      pos z < pos y → pos y < pos w → color s(x, y) ≠ color s(z, w) := by
    intro x y z w hxy hzw h₁ h₂ h₃
    have := pages_differ hT (loc_lt x) (loc_lt y) (loc_lt z) (loc_lt w)
      (shape_of_rel ((hG _ _).mp hxy) (h₁.trans h₂)) (shape_of_rel ((hG _ _).mp hzw) (h₂.trans h₃))
      h₁ h₂ h₃
    simpa [color, h₁.trans h₂, h₂.trans h₃] using this
  apply MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
  refine ⟨pos, inj, fun e => color e, ?_⟩
  rintro ⟨e, he⟩ ⟨f, hf⟩ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, h⟩
  obtain rfl : e = s(v, w) := (Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩
  obtain rfl : f = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact main _ _ _ _ he hf h₁ h₂ h₃
  · exact (main _ _ _ _ hf he h₁ h₂ h₃).symm

/-! ### Short induced cycles -/

-- Every vertex of `S` has two neighbours in `S` that are not adjacent to each other.
private structure Round (T : Layout) (S : Finset Spot) : Prop where
  lt : ∀ x ∈ S, x.1 < T.size ∧ x.2 < 19
  two : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ Rel T x y ∧ Rel T x z ∧ ¬ Rel T y z

variable {T : Layout} {S : Finset Spot}

private theorem Round.inner (h : Round T S) {k a : ℕ} (ha : a ∉ [0, 4, 6, 11, 18])
    (hm : (k, a) ∈ S) : ∃ b ∈ beside a, ∃ c ∈ beside a, b ≠ c ∧ c ∉ beside b ∧
      (k, b) ∈ S ∧ (k, c) ∈ S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
  have key {l b : ℕ} (r : Rel T (k, a) (l, b)) : l = k ∧ b ∈ beside a := by
    rcases rel_cases r with h | ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact h
    · omega
    · omega
    · omega
  obtain ⟨⟨l, b⟩, hb, ⟨m, c⟩, hc, hne, r, r', hn⟩ := h.two _ hm
  obtain ⟨rfl, h₁⟩ := key r
  obtain ⟨rfl, h₂⟩ := key r'
  exact ⟨b, h₁, c, h₂, fun e => hne (by rw [e]), fun e => hn (rel_same.mpr e), hb, hc⟩

-- The third vertices of the triangles.
private def tips : List ℕ := [2, 8, 13, 16]

private theorem Round.tip (h : Round T S) {k a : ℕ} (ha : a ∈ tips) : (k, a) ∉ S := by
  intro hm
  obtain ⟨b, hb, c, hc, hne, h₁, -⟩ := h.inner
    ((by decide : ∀ a ∈ tips, a ∉ [0, 4, 6, 11, 18]) a ha) hm
  exact h₁ ((by decide : ∀ a ∈ tips, ∀ b ∈ beside a, ∀ c ∈ beside a, b ≠ c → c ∈ beside b)
    a ha b hb c hc hne)

-- The vertices with no neighbour in another cell and just two neighbours that are not tips.
private def through : ℕ → ℕ × ℕ
  | 1 => (0, 3) | 3 => (1, 4) | 7 => (5, 9) | 9 => (7, 10) | 10 => (9, 11) | 12 => (11, 14)
  | 14 => (12, 15) | 15 => (14, 17) | 17 => (15, 18) | _ => (0, 0)

private theorem Round.path (h : Round T S) (a : ℕ) (ha : a ∈ [1, 3, 7, 9, 10, 12, 14, 15, 17])
    {k : ℕ} (hm : (k, a) ∈ S) : (k, (through a).1) ∈ S ∧ (k, (through a).2) ∈ S := by
  obtain ⟨b, hb, c, hc, hne, h₁, hb', hc'⟩ := h.inner
    ((by decide : ∀ a ∈ [1, 3, 7, 9, 10, 12, 14, 15, 17], a ∉ [0, 4, 6, 11, 18]) a ha) hm
  have := (by decide : ∀ a ∈ [1, 3, 7, 9, 10, 12, 14, 15, 17], ∀ b ∈ beside a, ∀ c ∈ beside a,
    (b = c ∨ c ∈ beside b) ∨ b ∈ tips ∨ c ∈ tips ∨ (b, c) = through a ∨ (c, b) = through a)
    a ha b hb c hc
  rcases this.resolve_left (by tauto) with h₃ | h₃ | h₃ | h₃
  · exact (h.tip h₃ hb').elim
  · exact (h.tip h₃ hc').elim
  · rw [← h₃]
    exact ⟨hb', hc'⟩
  · rw [← h₃]
    exact ⟨hc', hb'⟩

private theorem Round.five (h : Round T S) {k : ℕ} (hm : (k, 5) ∈ S) :
    (k, 4) ∈ S ∧ (k, 6) ∈ S ∨ (k, 4) ∈ S ∧ (k, 7) ∈ S ∨ (k, 6) ∈ S ∧ (k, 7) ∈ S := by
  obtain ⟨b, hb, c, hc, hne, -, hb', hc'⟩ := h.inner (by decide) hm
  simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at hb hc
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> tauto

-- A vertex of a clause path.
private theorem Round.six (h : Round T S) {k : ℕ} (hm : (k, 6) ∈ S) :
    ((k, 5) ∈ S ∧ ∃ l, l ≠ k ∧ (l, 6) ∈ S) ∨ (k % 3 = 1 ∧ (k + 1, 6) ∈ S) := by
  obtain ⟨⟨l, b⟩, hb, ⟨m, c⟩, hc, hne, r, r', -⟩ := h.two _ hm
  have key {l b : ℕ} (r : Rel T (k, 6) (l, b)) : (l = k ∧ b = 5) ∨
      ((k / 3 = l / 3 ∧ (l = k + 1 ∨ k = l + 1)) ∧ b = 6) := by
    rcases rel_cases r with h | ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact .inl ⟨h.1, by simpa [beside] using h.2⟩
    · omega
    · omega
    · exact .inr ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩
  rcases key r with ⟨rfl, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases key r' with ⟨rfl, rfl⟩ | ⟨h₂, rfl⟩
  · exact (hne rfl).elim
  · exact .inl ⟨hb, m, by omega, hc⟩
  · exact .inl ⟨hc, l, by omega, hb⟩
  · right
    have : l ≠ m := fun e => hne (by rw [e])
    refine ⟨by omega, ?_⟩
    rcases h₁.2 with h | h
    · exact h ▸ hb
    · obtain rfl : m = k + 1 := by omega
      exact hc

private theorem Round.outer (h : Round T S) (hT : Good T) {k a : ℕ} (ha : a ∈ [0, 4, 11, 18])
    (hm : (k, a) ∈ S) : ∃ b ∈ beside a, (k, b) ∈ S ∧
      ((∃ c ∈ beside a, b ≠ c ∧ (k, c) ∈ S) ∨ ∃ l b, (l, b) ∈ S ∧ l ≠ k ∧ Rel T (k, a) (l, b)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have key {l b : ℕ} (r : Rel T (k, a) (l, b)) (h : l = k) : b ∈ beside a := by
    subst h
    exact rel_same.mp r
  obtain ⟨⟨l, b⟩, hb, ⟨m, c⟩, hc, hne, r, r', -⟩ := h.two _ hm
  by_cases hl : l = k
  · refine ⟨b, key r hl, hl ▸ hb, ?_⟩
    by_cases hm' : m = k
    · exact .inl ⟨c, key r' hm', fun e => hne (by rw [e, hl, hm']), hm' ▸ hc⟩
    · exact .inr ⟨m, c, hc, hm', r'⟩
  · by_cases hm' : m = k
    · exact ⟨c, key r' hm', hm' ▸ hc, .inr ⟨l, b, hb, hl, r⟩⟩
    · obtain ⟨rfl, rfl⟩ := outside_unique hT (by omega) (h.lt _ hb).1 (h.lt _ hc).1 r r' hl hm'
      exact (hne rfl).elim

-- From a vertex `a` with neighbours `b`, `c` in its cell, or on to the next cell.
private theorem Round.right (h : Round T S) (hT : Good T) {k a b c s d : ℕ}
    (hp : (a, b, c, s, d) ∈ [(11, 10, 12, 4, 0), (18, 0, 17, 0, 4)]) (hm : (k, a) ∈ S) :
    (k, b) ∈ S ∧ (k, c) ∈ S ∨ ((k, b) ∈ S ∨ (k, c) ∈ S) ∧
      ∃ l, Next T k l ∧ (T.up k = T.up l ∧ (l, s) ∈ S ∨ T.up k ≠ T.up l ∧ (l, d) ∈ S) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
  · obtain ⟨b, hb, hb', h'⟩ := h.outer hT (by decide) hm
    simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases h' with ⟨c, hc, hne, hc'⟩ | ⟨l, c, hc, hl, r⟩
    · simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at hc
      left
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
    · right
      refine ⟨by rcases hb with rfl | rfl <;> tauto, l, ?_⟩
      rcases rel_cases r with h | ⟨h, h'⟩ | ⟨-, h⟩ | h
      · exact (hl h.1).elim
      · refine ⟨h, ?_⟩
        rcases h' with ⟨e, rfl, h⟩ | ⟨e, rfl, h⟩ | ⟨e, rfl, h⟩ | ⟨e, rfl, h⟩ <;>
          first | omega | exact .inl ⟨h, hc⟩ | exact .inr ⟨h, hc⟩
      · omega
      · omega

-- From a vertex `a` with neighbours `b`, `c` in its cell, or back to the previous cell.
private theorem Round.left (h : Round T S) (hT : Good T) {k a b c s d : ℕ}
    (hp : (a, b, c, s, d) ∈ [(0, 1, 18, 18, 11), (4, 3, 5, 11, 18)]) (hm : (k, a) ∈ S) :
    (k, b) ∈ S ∧ (k, c) ∈ S ∨ ((k, b) ∈ S ∨ (k, c) ∈ S) ∧
      ∃ j, Next T j k ∧ (T.up j = T.up k ∧ (j, s) ∈ S ∨ T.up j ≠ T.up k ∧ (j, d) ∈ S) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
  · obtain ⟨b, hb, hb', h'⟩ := h.outer hT (by decide) hm
    simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases h' with ⟨c, hc, hne, hc'⟩ | ⟨l, c, hc, hl, r⟩
    · simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at hc
      left
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
    · right
      refine ⟨by rcases hb with rfl | rfl <;> tauto, l, ?_⟩
      rcases rel_cases r with h | ⟨-, h⟩ | ⟨h, h'⟩ | h
      · exact (hl h.1).elim
      · omega
      · refine ⟨h, ?_⟩
        rcases h' with ⟨rfl, e, h⟩ | ⟨rfl, e, h⟩ | ⟨rfl, e, h⟩ | ⟨rfl, e, h⟩ <;>
          first | omega | exact .inl ⟨h, hc⟩ | exact .inr ⟨h, hc⟩
      · omega

-- The vertices of some cells, each given with a list of numbers.
private def pile (l : List (ℕ × List ℕ)) : List Spot := l.flatMap fun p => p.2.map (p.1, ·)

private theorem overfull (hc : S.card < 9) (l : List (ℕ × List ℕ)) (hs : ∀ x ∈ pile l, x ∈ S)
    (hd : (pile l).Nodup) (hl : (pile l).length = 9) : False := by
  have := Finset.card_le_card (fun x hx => hs x (List.mem_toFinset.mp hx) : (pile l).toFinset ⊆ S)
  rw [List.toFinset_card_of_nodup hd] at this
  omega

-- Close the goal with nine distinct vertices of a set that has at most eight.
local macro "nine" l:term : tactic => `(tactic| exact
  (overfull (by assumption) $l (by simp [pile, *]) (by simp [pile, *]) (by simp [pile])).elim)

private theorem Round.large (h : Round T S) (hT : Good T) (hS : S.Nonempty) : 9 ≤ S.card := by
  by_contra! hc
  have i1 {k} : (k, 1) ∈ S → (k, 0) ∈ S ∧ (k, 3) ∈ S := h.path 1 (by decide)
  have i3 {k} : (k, 3) ∈ S → (k, 1) ∈ S ∧ (k, 4) ∈ S := h.path 3 (by decide)
  have i7 {k} : (k, 7) ∈ S → (k, 5) ∈ S ∧ (k, 9) ∈ S := h.path 7 (by decide)
  have i9 {k} : (k, 9) ∈ S → (k, 7) ∈ S ∧ (k, 10) ∈ S := h.path 9 (by decide)
  have i10 {k} : (k, 10) ∈ S → (k, 9) ∈ S ∧ (k, 11) ∈ S := h.path 10 (by decide)
  have i12 {k} : (k, 12) ∈ S → (k, 11) ∈ S ∧ (k, 14) ∈ S := h.path 12 (by decide)
  have i14 {k} : (k, 14) ∈ S → (k, 12) ∈ S ∧ (k, 15) ∈ S := h.path 14 (by decide)
  have i15 {k} : (k, 15) ∈ S → (k, 14) ∈ S ∧ (k, 17) ∈ S := h.path 15 (by decide)
  have i17 {k} : (k, 17) ∈ S → (k, 15) ∈ S ∧ (k, 18) ∈ S := h.path 17 (by decide)
  have i11 {k} (hm : (k, 11) ∈ S) := h.right hT (.head _) hm
  have i18 {k} (hm : (k, 18) ∈ S) := h.right hT (.tail _ (.head _)) hm
  have i0 {k} (hm : (k, 0) ∈ S) := h.left hT (.head _) hm
  have i4 {k} (hm : (k, 4) ∈ S) := h.left hT (.tail _ (.head _)) hm
  -- `S` does not meet the double chain at the right end of a cell
  have o12 {k} : (k, 12) ∉ S := fun h12 => by
    obtain ⟨h11, h14⟩ := i12 h12
    have h15 := (i14 h14).2
    have h17 := (i15 h15).2
    have h18 := (i17 h17).2
    have o10 : (k, 10) ∉ S := fun h10 => by
      have h9 := (i10 h10).1
      have h7 := (i9 h9).1
      nine [(k, [11, 12, 14, 15, 17, 18, 10, 9, 7])]
    rcases i11 h11 with ⟨h10, -⟩ | ⟨h10 | -, l, hl, ⟨-, h4⟩ | ⟨e, h0⟩⟩
    · exact o10 h10
    · exact o10 h10
    · exact o10 h10
    · have : (l, 3) ∈ S ∨ (l, 5) ∈ S := by have := i4 h4; tauto
      rcases this with h3 | h5
      · have h1 := (i3 h3).1
        nine [(k, [11, 12, 14, 15, 17, 18]), (l, [4, 3, 1])]
      · have : (l, 6) ∈ S ∨ (l, 7) ∈ S := by have := h.five h5; tauto
        rcases this with h' | h'
        · nine [(k, [11, 12, 14, 15, 17, 18]), (l, [4, 5, 6])]
        · nine [(k, [11, 12, 14, 15, 17, 18]), (l, [4, 5, 7])]
    · have hlk := hl.ne.symm
      have : (l, 1) ∈ S ∨ (l, 18) ∈ S := by have := i0 h0; tauto
      rcases this with h1 | h18'
      · have h3 := (i1 h1).2
        nine [(k, [11, 12, 14, 15, 17, 18]), (l, [0, 1, 3])]
      · have o0 : (k, 0) ∉ S := fun h0' => by
          have hkl := hl.ne
          nine [(k, [11, 12, 14, 15, 17, 18, 0]), (l, [0, 18])]
        rcases i18 h18 with ⟨h0', -⟩ | ⟨h0' | -, m, hm, h'⟩
        · exact o0 h0'
        · exact o0 h0'
        · have hm' : m < T.size := by rcases h' with h' | h' <;> exact (h.lt _ h'.2).1
          obtain rfl := next_unique hT (h.lt _ h0).1 hm' hl hm
          have h4 := (h'.resolve_left fun h' => e h'.1).2
          have hkl := hl.ne
          nine [(k, [11, 12, 14, 15, 17, 18]), (l, [0, 18, 4])]
  have o14 {k} : (k, 14) ∉ S := fun h => o12 (i14 h).1
  have o15 {k} : (k, 15) ∉ S := fun h => o14 (i15 h).1
  have o17 {k} : (k, 17) ∉ S := fun h => o15 (i17 h).1
  have e18 {k} (h18 : (k, 18) ∈ S) : (k, 0) ∈ S ∧ ∃ l, Next T k l ∧ ((l, 0) ∈ S ∨ (l, 4) ∈ S) := by
    rcases i18 h18 with ⟨-, h17⟩ | ⟨h0 | h17, l, hl, h'⟩
    · exact (o17 h17).elim
    · exact ⟨h0, l, hl, by tauto⟩
    · exact (o17 h17).elim
  -- nor the chain to the right of the clause vertex
  have o10 {k} : (k, 10) ∉ S := fun h10 => by
    obtain ⟨h9, h11⟩ := i10 h10
    have h7 := (i9 h9).1
    have h5 := (i7 h7).1
    have side : (k, 4) ∈ S ∨ (k, 6) ∈ S := by have := h.five h5; tauto
    rcases i11 h11 with ⟨-, h12⟩ | ⟨-, l, hl, h'⟩
    · exact o12 h12
    have hkl := hl.ne
    have hlk := hkl.symm
    rcases h' with ⟨-, h4⟩ | ⟨-, h0⟩
    · have : (l, 3) ∈ S ∨ (l, 5) ∈ S := by have := i4 h4; tauto
      rcases this with h3 | h5'
      · have h1 := (i3 h3).1
        have h0 := (i1 h1).1
        nine [(k, [5, 7, 9, 10, 11]), (l, [4, 3, 1, 0])]
      · have : (l, 6) ∈ S ∨ (l, 7) ∈ S := by have := h.five h5'; tauto
        rcases this with h' | h' <;> rcases side with h'' | h''
        · nine [(k, [5, 7, 9, 10, 11, 4]), (l, [4, 5, 6])]
        · nine [(k, [5, 7, 9, 10, 11, 6]), (l, [4, 5, 6])]
        · nine [(k, [5, 7, 9, 10, 11, 4]), (l, [4, 5, 7])]
        · nine [(k, [5, 7, 9, 10, 11, 6]), (l, [4, 5, 7])]
    · have : (l, 1) ∈ S ∨ (l, 18) ∈ S := by have := i0 h0; tauto
      rcases this with h1 | h18
      · have h3 := (i1 h1).2
        have h4 := (i3 h3).2
        nine [(k, [5, 7, 9, 10, 11]), (l, [0, 1, 3, 4])]
      · obtain ⟨-, m, hm, h'⟩ := e18 h18
        have hlm := hm.ne
        have hkm : k ≠ m := by rintro rfl; exact lt_asymm hl.2.1 hm.2.1
        rcases h' with h' | h' <;> rcases side with h'' | h''
        · nine [(k, [5, 7, 9, 10, 11, 4]), (l, [0, 18]), (m, [0])]
        · nine [(k, [5, 7, 9, 10, 11, 6]), (l, [0, 18]), (m, [0])]
        · nine [(k, [5, 7, 9, 10, 11, 4]), (l, [0, 18]), (m, [4])]
        · nine [(k, [5, 7, 9, 10, 11, 6]), (l, [0, 18]), (m, [4])]
  have o7 {k} : (k, 7) ∉ S := fun h => o10 (i9 (i7 h).2).2
  have o11 {k} : (k, 11) ∉ S := fun h => by
    have := i11 h
    have := @o10 k
    have := @o12 k
    tauto
  -- nor the chain at the left end of a cell
  have o1 {k} : (k, 1) ∉ S := fun h1 => by
    obtain ⟨h0, h3⟩ := i1 h1
    have h4 := (i3 h3).2
    have left : (k, 18) ∈ S ∨ ∃ j, Next T j k ∧ T.up j = T.up k ∧ (j, 18) ∈ S := by
      rcases i0 h0 with ⟨-, h⟩ | ⟨-, j, hj, h | h⟩
      · exact .inl h
      · exact .inr ⟨j, hj, h⟩
      · exact (o11 h.2).elim
    have turn : (k, 5) ∈ S ∨ ∃ j, Next T j k ∧ T.up j ≠ T.up k ∧ (j, 18) ∈ S := by
      rcases i4 h4 with ⟨-, h⟩ | ⟨-, j, hj, h | h⟩
      · exact .inl h
      · exact (o11 h.2).elim
      · exact .inr ⟨j, hj, h⟩
    rcases turn with h5 | ⟨j, hj, e, h18⟩
    · have h6 : (k, 6) ∈ S := by have := h.five h5; have := @o7 k; tauto
      obtain ⟨m, hm, h6'⟩ : ∃ m, m ≠ k ∧ (m, 6) ∈ S := by
        rcases h.six h6 with h | h
        · exact h.2
        · exact ⟨k + 1, by omega, h.2⟩
      have hkm := hm.symm
      rcases left with h18 | ⟨j, hj, -, h18⟩
      · obtain ⟨-, l, hl, h'⟩ := e18 h18
        have hkl := hl.ne
        rcases h' with h' | h'
        · nine [(k, [0, 1, 3, 4, 5, 6, 18]), (m, [6]), (l, [0])]
        · nine [(k, [0, 1, 3, 4, 5, 6, 18]), (m, [6]), (l, [4])]
      · have h0' := (e18 h18).1
        have hkj := hj.ne.symm
        nine [(k, [0, 1, 3, 4, 5, 6]), (m, [6]), (j, [18, 0])]
    · have h0' := (e18 h18).1
      have hkj := hj.ne.symm
      rcases left with h18' | ⟨j', hj', e', h18'⟩
      · obtain ⟨-, l, hl, h'⟩ := e18 h18'
        have hkl := hl.ne
        have hjl : j ≠ l := by rintro rfl; exact lt_asymm hl.2.1 hj.2.1
        have next : (j, 1) ∈ S ∨ ∃ i, Next T i j ∧ (i, 18) ∈ S := by
          rcases i0 h0' with ⟨h, -⟩ | ⟨-, i, hi, h | h⟩
          · exact .inl h
          · exact .inr ⟨i, hi, h.2⟩
          · exact (o11 h.2).elim
        rcases next with h1' | ⟨i, hi, h18''⟩
        · rcases h' with h' | h'
          · nine [(k, [0, 1, 3, 4, 18]), (j, [18, 0, 1]), (l, [0])]
          · nine [(k, [0, 1, 3, 4, 18]), (j, [18, 0, 1]), (l, [4])]
        · have hji := hi.ne.symm
          have hki : k ≠ i := by rintro rfl; exact lt_asymm hj.2.1 hi.2.1
          rcases h' with h' | h'
          · nine [(k, [0, 1, 3, 4, 18]), (j, [18, 0]), (l, [0]), (i, [18])]
          · nine [(k, [0, 1, 3, 4, 18]), (j, [18, 0]), (l, [4]), (i, [18])]
      · obtain rfl := prev_unique hT (h.lt _ h18).1 (h.lt _ h18').1 hj hj'
        exact e e'
  -- the edges 0-18 and 18-0 lead ever further to the left
  have o18 : ∀ n k, T.key k = n → (k, 18) ∉ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro k rfl h18
      rcases i0 (e18 h18).1 with ⟨h, -⟩ | ⟨-, j, hj, h | h⟩
      · exact o1 h
      · exact ih _ hj.2.1 j rfl h.2
      · exact o11 h.2
  have o0 {k} : (k, 0) ∉ S := fun h => by
    have := i0 h
    have := @o1 k
    have := o18 _ k rfl
    tauto
  have o5 {k} : (k, 5) ∉ S := fun h5 => by
    have h4 : (k, 4) ∈ S := by have := h.five h5; have := @o7 k; tauto
    rcases i4 h4 with ⟨h3, -⟩ | ⟨-, j, -, h | h⟩
    · exact o1 (i3 h3).1
    · exact o11 h.2
    · exact o18 _ j rfl h.2
  have o6 {k} : (k, 6) ∉ S := fun h6 => by
    rcases h.six h6 with h' | h'
    · exact o5 h'.1
    · rcases h.six h'.2 with h' | h'
      · exact o5 h'.1
      · omega
  have o4 {k} : (k, 4) ∉ S := fun h => by
    rcases i4 h with ⟨h3, -⟩ | ⟨h3 | h5, -⟩
    · exact o1 (i3 h3).1
    · exact o1 (i3 h3).1
    · exact o5 h5
  obtain ⟨⟨k, a⟩, hx⟩ := hS
  have ha : a < 19 := (h.lt _ hx).2
  interval_cases a
  exacts [o0 hx, o1 hx, h.tip (by decide) hx, o1 (i3 hx).1, o4 hx, o5 hx, o6 hx, o7 hx,
    h.tip (by decide) hx, o7 (i9 hx).1, o10 hx, o11 hx, o12 hx, h.tip (by decide) hx, o14 hx,
    o15 hx, h.tip (by decide) hx, o17 hx, o18 _ k rfl hx]

private theorem no_short_cycle (hT : Good T) {G : SimpleGraph (Fin (19 * T.size))}
    (hG : ∀ u v, G.Adj u v ↔ Rel T (loc u) (loc v)) {n : ℕ} (h₄ : 4 ≤ n) (h₈ : n ≤ 8) :
    ¬ (SimpleGraph.cycleGraph n).IsIndContained G := by
  rintro ⟨f⟩
  have turn : ∀ i : Fin n, ∃ j k, j ≠ k ∧ (SimpleGraph.cycleGraph n).Adj i j ∧
      (SimpleGraph.cycleGraph n).Adj i k ∧ ¬ (SimpleGraph.cycleGraph n).Adj j k := by
    clear f
    interval_cases n <;> decide
  have h : Round T (Finset.univ.image fun i => loc (f i)) := by
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact loc_lt (f i)
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, k, hne, h₁, h₂, h₃⟩ := turn i
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), _,
        Finset.mem_image_of_mem _ (Finset.mem_univ k), fun e => hne (f.injective (loc_inj e)), ?_⟩
      rw [← hG, ← hG, ← hG, f.map_adj_iff, f.map_adj_iff, f.map_adj_iff]
      exact ⟨h₁, h₂, h₃⟩
  have := h.large hT ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => loc (f i))
  rw [Finset.card_fin] at this
  omega

/-! ### Monopolar partitions of the gadget graph -/

-- A monopolar partition, given by its stable set `M` of vertices.
private structure Split (T : Layout) (M : Spot → Prop) : Prop where
  stable : ∀ {k a l b}, k < T.size → a < 19 → l < T.size → b < 19 → Rel T (k, a) (l, b) →
    M (k, a) → ¬ M (l, b)
  cluster : ∀ {k a l b m c}, k < T.size → a < 19 → l < T.size → b < 19 → m < T.size → c < 19 →
    Rel T (k, a) (l, b) → Rel T (l, b) (m, c) → (k, a) ≠ (m, c) → ¬ Rel T (k, a) (m, c) →
    M (k, a) ∨ M (l, b) ∨ M (m, c)

variable {M : Spot → Prop}

-- A vertex `b` of a triangle `b`, `c`, `d` lies on the other side from its third neighbour `a`.
private theorem Split.bend (h : Split T M) {k : ℕ} (hk : k < T.size) (a b c d : ℕ)
    (hl : a < 19 ∧ b < 19 ∧ c < 19 ∧ d < 19)
    (h₁ : b ∈ beside a ∧ c ∈ beside b ∧ d ∈ beside b ∧ d ∈ beside c)
    (h₂ : c ∉ a :: beside a ∧ d ∉ a :: beside a) : M (k, a) ↔ ¬ M (k, b) := by
  obtain ⟨ha, hb, hc, hd⟩ := hl
  simp only [List.mem_cons, not_or] at h₂
  refine ⟨h.stable hk ha hk hb (rel_same.mpr h₁.1), fun hn => ?_⟩
  by_contra ha'
  have hc' := (h.cluster hk ha hk hb hk hc (rel_same.mpr h₁.1) (rel_same.mpr h₁.2.1)
    (by simpa using Ne.symm h₂.1.1) (mt rel_same.mp h₂.1.2)).resolve_left ha'
  have hd' := (h.cluster hk ha hk hb hk hd (rel_same.mpr h₁.1) (rel_same.mpr h₁.2.2.1)
    (by simpa using Ne.symm h₂.2.1) (mt rel_same.mp h₂.2.2)).resolve_left ha'
  exact h.stable hk hc hk hd (rel_same.mpr h₁.2.2.2) (hc'.resolve_left hn) (hd'.resolve_left hn)

-- The six vertices of a ring outside the triangles are alternately in the stable set and outside.
private theorem Split.ring (h : Split T M) {k : ℕ} (hk : k < T.size) :
    (M (k, 0) ↔ M (k, 5)) ∧ (M (k, 4) ↔ ¬ M (k, 5)) ∧ (M (k, 11) ↔ M (k, 5)) ∧
      (M (k, 18) ↔ ¬ M (k, 5)) := by
  have b₁ := h.bend hk 0 1 2 3 (by decide) (by decide) (by decide)
  have b₂ := h.bend hk 4 3 1 2 (by decide) (by decide) (by decide)
  have b₃ := h.bend hk 5 7 8 9 (by decide) (by decide) (by decide)
  have b₄ := h.bend hk 10 9 7 8 (by decide) (by decide) (by decide)
  have b₅ := h.bend hk 11 12 13 14 (by decide) (by decide) (by decide)
  have b₆ := h.bend hk 15 14 12 13 (by decide) (by decide) (by decide)
  have b₇ := h.bend hk 18 17 15 16 (by decide) (by decide) (by decide)
  have edge (a b : ℕ) (hab : a < 19 ∧ b < 19 ∧ b ∈ beside a) : M (k, a) → ¬ M (k, b) :=
    h.stable hk hab.1 hk hab.2.1 (rel_same.mpr hab.2.2)
  have e₁ := edge 1 3 (by decide)
  have e₂ := edge 4 5 (by decide)
  have e₃ := edge 7 9 (by decide)
  have e₄ := edge 10 11 (by decide)
  have e₅ := edge 12 14 (by decide)
  have e₆ := edge 15 17 (by decide)
  have e₇ := edge 0 18 (by decide)
  grind

-- All legs of a variable read the same value off their cells.
private theorem Split.value (h : Split T M) (hT : Good T) : ∀ k < T.size, ∀ l < T.size,
    T.own k = T.own l → ((M (k, 5) ↔ T.up k = true) ↔ (M (l, 5) ↔ T.up l = true)) := by
  have near {k l : ℕ} (hk : k < T.size) (hl : l < T.size) (hn : Next T k l) :
      (M (k, 5) ↔ T.up k = true) ↔ (M (l, 5) ↔ T.up l = true) := by
    have rk := h.ring hk
    have rl := h.ring hl
    have tie (a b : ℕ) (hab : a < 19 ∧ b < 19) (hj : (a, b) ∈ joints (T.up k == T.up l)) :
        M (k, a) → ¬ M (l, b) := h.stable hk hab.1 hl hab.2 (.inl (.inr (.inl ⟨hn, hj⟩)))
    by_cases e : T.up k = T.up l
    · have t₁ := tie 11 4 (by decide) (by simp [e, joints])
      have t₂ := tie 18 0 (by decide) (by simp [e, joints])
      rw [rk.2.2.1, rl.2.1, not_not] at t₁
      rw [rk.2.2.2, rl.1] at t₂
      rw [e, show M (k, 5) ↔ M (l, 5) from ⟨t₁, not_imp_not.mp t₂⟩]
    · have t₁ := tie 11 0 (by decide) (by simp [e, joints])
      have t₂ := tie 18 4 (by decide) (by simp [e, joints])
      rw [rk.2.2.1, rl.1] at t₁
      rw [rk.2.2.2, rl.2.1, not_not] at t₂
      rw [show M (k, 5) ↔ ¬ M (l, 5) from ⟨t₁, fun h => by_contra fun h' => h (t₂ h')⟩,
        show T.up k = true ↔ ¬ T.up l = true by
          cases h : T.up k <;> cases h' : T.up l <;> simp_all, not_iff_not]
  have go : ∀ n, ∀ k < T.size, ∀ l < T.size, T.own k = T.own l → T.key k < T.key l →
      T.key l - T.key k = n → ((M (k, 5) ↔ T.up k = true) ↔ (M (l, 5) ↔ T.up l = true)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk l hl ho hlt hn
      by_cases hj : ∃ j < T.size, T.key k < T.key j ∧ T.key j < T.key l
      · obtain ⟨j, hj, h₁, h₂⟩ := hj
        have hs := hT.solid k hk j hj l hl ho h₁ h₂
        exact (ih _ (by omega) k hk j hj hs.symm h₁ rfl).trans
          (ih _ (by omega) j hj l hl (hs.trans ho) h₂ rfl)
      · push Not at hj
        exact near hk hl ⟨ho, hlt, fun j hj' h' => (hj j hj' h'.1).not_gt h'.2⟩
  intro k hk l hl ho
  rcases lt_trichotomy (T.key k) (T.key l) with hlt | he | hlt
  · exact go _ k hk l hl ho hlt rfl
  · rw [hT.inj k hk l hl he]
  · exact (go _ l hl k hk ho.symm hlt rfl).symm

-- The clauses with legs `3 * c`, `3 * c + 1`, `3 * c + 2` are satisfied by the values `v`.
private def Holds (T : Layout) (v : ℕ → Bool) : Prop :=
  ∀ c, 3 * c < T.size → ∃ j < 3, v (T.own (3 * c + j)) = T.up (3 * c + j)

private theorem Split.sound (h : Split T M) (hT : Good T) : ∃ v, Holds T v := by
  classical
  refine ⟨fun x => decide (∃ k < T.size, T.own k = x ∧ ¬ (M (k, 5) ↔ T.up k = true)), ?_⟩
  intro c hc
  obtain ⟨m, hm⟩ := hT.triple
  have hlt {j : ℕ} (hj : j < 3) : 3 * c + j < T.size := by omega
  have path {j : ℕ} (hj : j < 2) : Rel T (3 * c + j, 6) (3 * c + (j + 1), 6) :=
    .inl (.inr (.inr ⟨by dsimp only; omega, rfl, rfl, rfl⟩))
  have apart : ¬ Rel T (3 * c + 0, 6) (3 * c + 2, 6) := by
    intro r
    rcases rel_cases r with h | ⟨-, h⟩ | ⟨-, h⟩ | h <;> omega
  have key : ∃ j < 3, M (3 * c + j, 6) := by
    rcases h.cluster (hlt (by decide)) (by decide) (hlt (by decide)) (by decide) (hlt (by decide))
      (by decide) (path (j := 0) (by decide)) (path (j := 1) (by decide)) (by simp) apart
      with h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  obtain ⟨j, hj, hM⟩ := key
  refine ⟨j, hj, ?_⟩
  have h5 : ¬ M (3 * c + j, 5) :=
    h.stable (hlt hj) (by decide) (hlt hj) (by decide) (rel_same.mpr (by decide)) hM
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, ho, hn⟩
    have := (not_congr (h.value hT k hk _ (hlt hj) ho)).mp hn
    tauto
  · intro hu
    exact ⟨_, hlt hj, rfl, by tauto⟩

-- The stable set when the literal of leg `k` has the truth value `t k`.
private def mark (t : ℕ → Bool) (x : Spot) : Bool :=
  if x.2 ∈ [0, 3, 5, 9, 11, 14, 17] then !t x.1
  else if x.2 ∈ [1, 4, 7, 10, 12, 15, 18] then t x.1
  else if x.2 = 6 then t x.1 && (x.1 % 3 == 1 || !t (3 * (x.1 / 3) + 1))
  else false

-- The only neighbour of `x` that can be outside the stable set together with `x`.
private def mate (t : ℕ → Bool) (x : Spot) : Spot :=
  match x.2 with
  | 1 | 3 => (x.1, 2) | 2 => (x.1, if t x.1 then 3 else 1)
  | 7 | 9 => (x.1, 8) | 8 => (x.1, if t x.1 then 9 else 7)
  | 12 | 14 => (x.1, 13) | 13 => (x.1, if t x.1 then 14 else 12)
  | 15 | 17 => (x.1, 16) | 16 => (x.1, if t x.1 then 17 else 15)
  | 5 => (x.1, 6)
  | 6 =>
    if t x.1 then (x.1, 5)
    else if x.1 % 3 = 1 then (if t (x.1 - 1) then x.1 + 1 else x.1 - 1, 6)
    else (3 * (x.1 / 3) + 1, 6)
  | _ => x

private theorem split_complete {v : ℕ → Bool} (hv : Holds T v) : ∃ M, Split T M := by
  let t : ℕ → Bool := fun k => v (T.own k) == T.up k
  have key : ∀ {k a l b}, k < T.size → l < T.size → a < 19 → Rel T (k, a) (l, b) →
      (mark t (k, a) = true → mark t (l, b) = false) ∧
      (mark t (k, a) = false → mark t (l, b) = false → (l, b) = mate t (k, a)) := by
    intro k a l b hk hl ha r
    rcases rel_cases r with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', rfl, rfl⟩
    · clear r
      cases ht : t l <;> interval_cases a <;>
        simp only [beside, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl | rfl <;> simp [mark, mate, ht]
    · have ho : T.own k = T.own l := h.1
      rcases h' with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
        simp only [mark, t, ho] <;> generalize v (T.own l) = z <;> revert e <;>
        cases T.up k <;> cases T.up l <;> cases z <;> simp
    · have ho : T.own l = T.own k := h.1
      rcases h' with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
        simp only [mark, t, ho] <;> generalize v (T.own k) = z <;> revert e <;>
        cases T.up k <;> cases T.up l <;> cases z <;> simp
    · obtain ⟨j, hj, hv⟩ := hv (k / 3) (by omega)
      have hv : t (3 * (k / 3) + j) = true := by simp [t, hv]
      have hd : 3 * (l / 3) + 1 = 3 * (k / 3) + 1 := by omega
      by_cases hk' : k % 3 = 1
      · have hm : 3 * (k / 3) + 1 = k := by omega
        have hl' : l % 3 ≠ 1 := by omega
        have hj' : 3 * (k / 3) + j = k - 1 ∨ 3 * (k / 3) + j = k ∨ 3 * (k / 3) + j = k + 1 := by
          omega
        simp only [mark, mate, hd, hm, hk']
        rcases h' with rfl | rfl
        · rcases hj' with e | e | e <;> rw [e] at hv <;> simp_all
        · rcases hj' with e | e | e <;> rw [e] at hv <;> simp_all
      · have hm : 3 * (k / 3) + 1 = l := by omega
        have hl' : l % 3 = 1 := by omega
        simp only [mark, mate, hd, hm, hl', hk']
        cases t l <;> cases t k <;> simp [hk']
  refine ⟨fun x => mark t x = true, ⟨?_, ?_⟩⟩
  · intro k a l b hk ha hl hb r h
    simp [(key hk hl ha r).1 h]
  · intro k a l b m c hk ha hl hb hm hc r r' hne _
    by_contra! h
    simp only [ne_eq, Bool.not_eq_true] at h
    exact hne (((key hl hk hb r.symm).2 h.2.1 h.1).trans ((key hl hm hb r').2 h.2.1 h.2.2).symm)

private theorem monopolar_iff (hT : Good T) {G : SimpleGraph (Fin (19 * T.size))}
    (hG : ∀ u v, G.Adj u v ↔ Rel T (loc u) (loc v)) :
    PartitionIntoCliquesMonopolar.IsMonopolar G ↔ ∃ v, Holds T v := by
  constructor
  · rintro ⟨A, hA, hB⟩
    have at_loc {k a : ℕ} (hk : k < T.size) (ha : a < 19) :
        ∃ u : Fin (19 * T.size), loc u = (k, a) := by
      refine ⟨⟨19 * k + a, by omega⟩, ?_⟩
      simp only [loc, Prod.mk.injEq]
      omega
    apply Split.sound (M := fun x => ∃ u ∈ A, loc u = x) _ hT
    constructor
    · rintro k a l b hk ha hl hb r ⟨u, hu, eu⟩ ⟨w, hw, ew⟩
      rw [← eu, ← ew, ← hG] at r
      exact hA hu hw r.ne r
    · intro k a l b m c hk ha hl hb hm hc r r' hne hn
      obtain ⟨x, hx⟩ := at_loc hk ha
      obtain ⟨y, hy⟩ := at_loc hl hb
      obtain ⟨z, hz⟩ := at_loc hm hc
      rw [← hx, ← hy, ← hG] at r
      rw [← hy, ← hz, ← hG] at r'
      rw [← hx, ← hz, ← hG] at hn
      by_contra! h
      have hxA : x ∉ A := fun hh => h.1 x hh hx
      have hyA : y ∉ A := fun hh => h.2.1 y hh hy
      have hzA : z ∉ A := fun hh => h.2.2 z hh hz
      have r₁ : (G.induce Aᶜ).Adj ⟨x, hxA⟩ ⟨y, hyA⟩ := r
      have r₂ : (G.induce Aᶜ).Adj ⟨y, hyA⟩ ⟨z, hzA⟩ := r'
      have hxz : x ≠ z := fun e => hne (by rw [← hx, ← hz, e])
      exact hn (hB ⟨x, hxA⟩ ⟨z, hzA⟩ (fun e => hxz (congrArg Subtype.val e))
        (r₁.reachable.trans r₂.reachable))
  · rintro ⟨v, hv⟩
    obtain ⟨M, hM⟩ := split_complete hv
    refine ⟨{u | M (loc u)}, ?_, ?_⟩
    · intro x hx y hy _ r
      exact hM.stable (loc_lt x).1 (loc_lt x).2 (loc_lt y).1 (loc_lt y).2 ((hG x y).mp r) hx hy
    · rintro x z hne ⟨p⟩
      induction p with
      | nil => exact (hne rfl).elim
      | @cons x y z r _ ih =>
        by_cases hyz : y = z
        · exact hyz ▸ r
        have r₁ : G.Adj x y := r
        have r₂ : G.Adj y z := ih hyz
        change G.Adj x z
        by_contra hn
        rw [hG] at r₁ r₂ hn
        rcases hM.cluster (loc_lt _).1 (loc_lt _).2 (loc_lt _).1 (loc_lt _).2 (loc_lt _).1
          (loc_lt _).2 r₁ r₂ (fun e => hne (Subtype.ext (loc_inj e))) hn with h | h | h
        · exact x.2 h
        · exact y.2 h
        · exact z.2 h

/-! ### Writing down the graph -/

open PlanarMonotoneRectilinearThreeSat
  (PlanarMonotoneRectilinearThreeSatInstance clause side leg height)

-- A leg: its variable, its place on the line, and whether its clause is above the line.
private abbrev Row := ℕ × ℕ × Bool

private def layoutOf (R : List Row) : Layout where
  size := R.length
  own k := (R.getD k (0, 0, true)).1
  key k := (R.getD k (0, 0, true)).2.1
  up k := (R.getD k (0, 0, true)).2.2

private def arcTest (R : List Row) (k a l b : ℕ) : Bool :=
  (decide (k = l) && decide ((a, b) ∈ cell)) ||
  (decide ((R.getD k (0, 0, true)).1 = (R.getD l (0, 0, true)).1) &&
    decide ((R.getD k (0, 0, true)).2.1 < (R.getD l (0, 0, true)).2.1) &&
    (R.all fun r => !(decide ((R.getD k (0, 0, true)).2.1 < r.2.1) &&
      decide (r.2.1 < (R.getD l (0, 0, true)).2.1))) &&
    (if (R.getD k (0, 0, true)).2.2 = (R.getD l (0, 0, true)).2.2 then
      decide ((a, b) ∈ joints true) else decide ((a, b) ∈ joints false))) ||
  (decide (k / 3 = l / 3) && decide (l = k + 1) && decide (a = 6) && decide (b = 6))

private def emit (R : List Row) : MonopolarityInstance :=
  (19 * R.length, (List.range (19 * R.length) ×ˢ List.range (19 * R.length)).filter fun e =>
    decide (e.1 < e.2) && (arcTest R (e.1 / 19) (e.1 % 19) (e.2 / 19) (e.2 % 19) ||
      arcTest R (e.2 / 19) (e.2 % 19) (e.1 / 19) (e.1 % 19)))

private theorem arcTest_iff {R : List Row} {k a l b : ℕ} :
    arcTest R k a l b = true ↔ Arc (layoutOf R) (k, a) (l, b) := by
  have all_iff (p : ℕ → Prop) : (∀ r ∈ R, p r.2.1) ↔
      ∀ j < R.length, p (R.getD j (0, 0, true)).2.1 := by
    constructor
    · intro h j hj
      rw [List.getD_eq_getElem _ _ hj]
      exact h _ (List.getElem_mem hj)
    · intro h r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have := h j hj
      rwa [List.getD_eq_getElem _ _ hj] at this
  unfold arcTest Arc Next layoutOf
  rw [← all_iff fun x => ¬ ((R.getD k (0, 0, true)).2.1 < x ∧ x < (R.getD l (0, 0, true)).2.1)]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and_or]
  by_cases h : (R.getD k (0, 0, true)).2.2 = (R.getD l (0, 0, true)).2.2
  · simp only [h, ite_true, decide_eq_true_eq, beq_self_eq_true]
    tauto
  · simp only [h, ite_false, decide_eq_true_eq, beq_eq_false_iff_ne.mpr h]
    tauto

private theorem mem_emit {R : List Row} {e : ℕ × ℕ} : e ∈ (emit R).2 ↔
    (e.1 < 19 * R.length ∧ e.2 < 19 * R.length) ∧ e.1 < e.2 ∧
      Rel (layoutOf R) (loc e.1) (loc e.2) := by
  obtain ⟨u, v⟩ := e
  simp only [emit, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, arcTest_iff, Rel, loc]

private theorem adj_emit {R : List Row} (u v : Fin (19 * R.length)) :
    (Graph (emit R)).Adj u v ↔ Rel (layoutOf R) (loc u) (loc v) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ (emit R).2 ∨ (v.val, u.val) ∈ (emit R).2) ↔ _
  rw [mem_emit, mem_emit]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.2.2
    · exact h.2.2.symm
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      exact (by decide : ∀ a < 19, a ∉ beside a) _ (loc_lt u).2 (rel_same.mp h)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · exact .inl ⟨⟨u.isLt, v.isLt⟩, hlt, h⟩
    · exact .inr ⟨⟨v.isLt, u.isLt⟩, hlt, h.symm⟩

private theorem emit_correct {R : List Row} (hR : Good (layoutOf R)) :
    WellFormed (emit R) ∧ (MonopolarityFeasible (emit R) ↔ ∃ v, Holds (layoutOf R) v) := by
  refine ⟨⟨⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩,
    planar hR adj_emit, degree_le hR adj_emit, fun n h₄ h₈ => no_short_cycle hR adj_emit h₄ h₈⟩,
    monopolar_iff hR adj_emit⟩
  have h := mem_emit.mp he
  exact ⟨h.1.1, h.1.2, h.2.1.ne, fun h' => lt_asymm h.2.1 (mem_emit.mp h').2.1⟩

/-! ### Reading the legs off the drawing -/

private abbrev Drawing := PlanarMonotoneRectilinearThreeSatInstance

-- Legs `3 * c`, `3 * c + 1`, `3 * c + 2` stand for the literals of clause `c`, the missing ones for
-- the first literal.
private def slot (i : Drawing) (k : ℕ) : ℕ :=
  if k % 3 < (clause i (k / 3)).length then k % 3 else 0

private def row (i : Drawing) (k : ℕ) : Row :=
  (((clause i (k / 3)).getD (slot i k) (0, true)).1,
    6 * leg i (k / 3) (slot i k) + (if side i (k / 3) = true then 3 else 0) + (k % 3 - slot i k),
    side i (k / 3))

private def rows (i : Drawing) : List Row := (List.range (3 * i.2.1.length)).map (row i)

private theorem get_rows {i : Drawing} {k : ℕ} (hk : k < 3 * i.2.1.length) :
    (rows i).getD k (0, 0, true) = row i k := by
  rw [List.getD_eq_getElem _ _ (by simpa [rows] using hk)]
  simp [rows]

private theorem slot_lt {i : Drawing} (hp : ∀ C ∈ i.2.1, 0 < C.length) {k : ℕ}
    (hk : k < 3 * i.2.1.length) : k / 3 < i.2.1.length ∧ clause i (k / 3) ∈ i.2.1 ∧
      slot i k < (clause i (k / 3)).length := by
  have hc : k / 3 < i.2.1.length := by omega
  have hm : clause i (k / 3) ∈ i.2.1 := by
    unfold clause
    rw [List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem hc
  refine ⟨hc, hm, ?_⟩
  unfold slot
  split_ifs with h
  · exact h
  · exact hp _ hm

private theorem rows_good {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
    (hp : ∀ C ∈ i.2.1, 0 < C.length) : Good (layoutOf (rows i)) := by
  obtain ⟨hC, -, -, -, -, -, hdis, -, hin, hne, hcross⟩ := hw
  have size : (layoutOf (rows i)).size = 3 * i.2.1.length := by simp [layoutOf, rows]
  have own {k} (hk : k < 3 * i.2.1.length) : (layoutOf (rows i)).own k =
      ((clause i (k / 3)).getD (slot i k) (0, true)).1 := congrArg Prod.fst (get_rows hk)
  have key {k} (hk : k < 3 * i.2.1.length) : (layoutOf (rows i)).key k =
      6 * leg i (k / 3) (slot i k) + (if side i (k / 3) = true then 3 else 0) +
        (k % 3 - slot i k) := congrArg (fun r => r.2.1) (get_rows hk)
  have up {k} (hk : k < 3 * i.2.1.length) : (layoutOf (rows i)).up k = side i (k / 3) :=
    congrArg (fun r => r.2.2) (get_rows hk)
  have mono {k l} (hk : k < 3 * i.2.1.length) (hl : l < 3 * i.2.1.length)
      (h : (layoutOf (rows i)).key k < (layoutOf (rows i)).key l) :
      leg i (k / 3) (slot i k) ≤ leg i (l / 3) (slot i l) := by
    rw [key hk, key hl] at h
    split_ifs at h <;> omega
  constructor
  · exact ⟨_, size⟩
  · intro k hk l hl h
    rw [size] at hk hl
    obtain ⟨hk₁, -, hk₂⟩ := slot_lt hp hk
    obtain ⟨hl₁, -, hl₂⟩ := slot_lt hp hl
    rw [key hk, key hl] at h
    have hs : side i (k / 3) = side i (l / 3) := by
      cases h₁ : side i (k / 3) <;> cases h₂ : side i (l / 3) <;> simp [h₁, h₂] at h ⊢ <;> omega
    rw [hs] at h
    have he : (k / 3, slot i k) = (l / 3, slot i l) := by
      by_contra he
      exact hne _ hk₁ _ hl₁ hs _ hk₂ _ hl₂ he (by omega)
    simp only [Prod.mk.injEq] at he
    have : slot i k ≤ k % 3 := by unfold slot; split_ifs <;> omega
    have : slot i l ≤ l % 3 := by unfold slot; split_ifs <;> omega
    rw [he.1, he.2] at h
    omega
  · intro k l h
    by_cases hk : k < 3 * i.2.1.length
    · rw [up hk, up (by omega), h]
    · have hr : (rows i).length = 3 * i.2.1.length := by simp [rows]
      simp only [layoutOf]
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · intro a ha b hb c hc d hd hab hcd hne' hs ⟨h₁, h₂, h₃⟩
    rw [size] at ha hb hc hd
    rw [up ha, up hc] at hs
    have m₁ := mono ha hc h₁
    have m₂ := mono hc hb h₂
    have m₃ := mono hb hd h₃
    obtain ⟨ha₁, -, ha₂⟩ := slot_lt hp ha
    obtain ⟨-, -, hb₂⟩ := slot_lt hp hb
    obtain ⟨hc₁, -, hc₂⟩ := slot_lt hp hc
    obtain ⟨-, -, hd₂⟩ := slot_lt hp hd
    rw [← hab] at m₂ m₃ hb₂
    rw [← hcd] at m₃ hd₂
    rcases le_total (height i (c / 3)) (height i (a / 3)) with h | h
    · exact hcross _ ha₁ _ hc₁ hne' hs h _ hb₂ _ hc₂ _ hd₂ ⟨m₂, m₃⟩
    · exact hcross _ hc₁ _ ha₁ (Ne.symm hne') hs.symm h _ hc₂ _ ha₂ _ hb₂ ⟨m₁, m₂⟩
  · intro k hk l hl m hm ho h₁ h₂
    rw [size] at hk hl hm
    rw [own hk, own hm] at ho
    rw [own hl, own hk]
    have m₁ := mono hk hl h₁
    have m₂ := mono hl hm h₂
    obtain ⟨hk₁, hk₃, hk₂⟩ := slot_lt hp hk
    obtain ⟨hl₁, hl₃, hl₂⟩ := slot_lt hp hl
    obtain ⟨hm₁, hm₃, hm₂⟩ := slot_lt hp hm
    have bound {k} (h : clause i (k / 3) ∈ i.2.1) (h' : slot i k < (clause i (k / 3)).length) :
        ((clause i (k / 3)).getD (slot i k) (0, true)).1 < i.1 := by
      rw [List.getD_eq_getElem _ _ h']
      exact (hC _ h).2.2 _ (List.getElem_mem h')
    have ik := hin _ hk₁ _ hk₂
    have il := hin _ hl₁ _ hl₂
    have im := hin _ hm₁ _ hm₂
    by_contra hne'
    rw [← ho] at im
    rcases hdis _ (bound hl₃ hl₂) _ (bound hk₃ hk₂) hne' with h | h <;> omega

private theorem rows_sat {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
    (hp : ∀ C ∈ i.2.1, 0 < C.length) :
    PlanarMonotoneRectilinearThreeSat.PlanarMonotoneRectilinearThreeSatFeasible i ↔
      ∃ v, Holds (layoutOf (rows i)) v := by
  obtain ⟨hC, hmono, -⟩ := hw
  have size : (rows i).length = 3 * i.2.1.length := by simp [rows]
  -- all literals of a clause have the sign of its side
  have sign {k} (hk : k < 3 * i.2.1.length) :
      ∀ l ∈ clause i (k / 3), l.2 = side i (k / 3) := by
    obtain ⟨-, hm, -⟩ := slot_lt hp hk
    have h₀ : (clause i (k / 3)).headD (0, true) ∈ clause i (k / 3) := by
      rw [List.headD_eq_getD, List.getD_eq_getElem _ _ (hp _ hm)]
      exact List.getElem_mem _
    intro l hl
    unfold side
    rcases hmono _ hm with h | h <;> rw [h _ hl, h _ h₀]
  have value (v : ℕ → Bool) {k} (hk : k < 3 * i.2.1.length) :
      v ((layoutOf (rows i)).own k) = (layoutOf (rows i)).up k ↔
        v ((clause i (k / 3)).getD (slot i k) (0, true)).1 = side i (k / 3) := by
    simp only [layoutOf, get_rows hk, row]
  constructor
  · rintro ⟨s, -, hs⟩
    refine ⟨fun x => s.getD x false, fun c hc => ?_⟩
    have hc' : 3 * c < 3 * i.2.1.length := size ▸ hc
    obtain ⟨-, hm, -⟩ := slot_lt hp hc'
    obtain ⟨l, hl, he⟩ := hs _ hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    have h₃ := (hC _ hm).1
    have hd : (3 * c + j) / 3 = 3 * c / 3 := by omega
    have hk : 3 * c + j < 3 * i.2.1.length := by omega
    refine ⟨j, by omega, (value (fun x => s.getD x false) hk).mpr ?_⟩
    have ht : slot i (3 * c + j) = j := by
      unfold slot
      rw [hd, show (3 * c + j) % 3 = j by omega, ite_eq_left hj]
    rw [ht, hd, List.getD_eq_getElem _ _ hj, ← sign hc' _ (List.getElem_mem hj)]
    exact he
  · rintro ⟨v, hv⟩
    refine ⟨(List.range i.1).map v, by simp, fun C hC' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hC'
    have hc : c < i.2.1.length := hc
    obtain ⟨j, hj, h⟩ := hv c (by change _ < (rows i).length; omega)
    have hk : 3 * c + j < 3 * i.2.1.length := by omega
    rw [value v hk] at h
    obtain ⟨-, hm, hs⟩ := slot_lt hp hk
    have he : clause i ((3 * c + j) / 3) = i.2.1[c] := by
      rw [show (3 * c + j) / 3 = c by omega, clause, List.getD_eq_getElem _ _ hc]
    rw [List.getD_eq_getElem _ _ hs] at h
    have hl := List.getElem_mem hs
    have hl' : (clause i ((3 * c + j) / 3))[slot i (3 * c + j)] ∈ i.2.1[c] := by
      rw [← he]
      exact hl
    have hb : (clause i ((3 * c + j) / 3))[slot i (3 * c + j)].1 <
        ((List.range i.1).map v).length := by simpa using (hC _ hm).2.2 _ hl
    refine ⟨_, hl', ?_⟩
    simp only [Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]
    rw [List.getD_eq_getElem _ _ hb, List.getElem_map, List.getElem_range, h, sign hk _ hl]

/-! ### The reduction -/

-- The instance is well formed and has no empty clause.
private def okay (i : Drawing) : Bool :=
  (i.2.1.all fun C => decide (0 < C.length) && decide (C.length < 4) &&
    decide ((C.map fun l => l.1).dedup = C.map fun l => l.1) &&
    C.all fun l => decide (l.1 < i.1)) &&
  (i.2.1.all fun C => (C.all fun l => l.2) || C.all fun l => !l.2) &&
  decide (i.2.2.1.length = i.1) && decide (i.2.2.2.1.length = i.2.1.length) &&
  decide ((i.2.2.2.2.map fun l => l.length) = i.2.1.map fun l => l.length) &&
  ((List.range i.2.2.1.length).all fun u =>
    !decide ((i.2.2.1.getD u (0, 0)).2 < (i.2.2.1.getD u (0, 0)).1)) &&
  ((List.range i.2.2.1.length).all fun u => (List.range i.2.2.1.length).all fun v =>
    decide (u = v) || decide ((i.2.2.1.getD u (0, 0)).2 < (i.2.2.1.getD v (0, 0)).1) ||
      decide ((i.2.2.1.getD v (0, 0)).2 < (i.2.2.1.getD u (0, 0)).1)) &&
  (i.2.2.2.1.all fun h => decide (0 < h)) &&
  ((List.range i.2.1.length).all fun c => (List.range (i.2.1.getD c []).length).all fun j =>
    !decide ((i.2.2.2.2.getD c []).getD j 0 <
        (i.2.2.1.getD ((i.2.1.getD c []).getD j (0, true)).1 (0, 0)).1) &&
      !decide ((i.2.2.1.getD ((i.2.1.getD c []).getD j (0, true)).1 (0, 0)).2 <
        (i.2.2.2.2.getD c []).getD j 0)) &&
  ((List.range i.2.1.length).all fun c => (List.range i.2.1.length).all fun d =>
    !decide (((i.2.1.getD c []).headD (0, true)).2 = ((i.2.1.getD d []).headD (0, true)).2) ||
    (List.range (i.2.1.getD c []).length).all fun j =>
      (List.range (i.2.1.getD d []).length).all fun k => decide ((c, j) = (d, k)) ||
        !decide ((i.2.2.2.2.getD c []).getD j 0 = (i.2.2.2.2.getD d []).getD k 0)) &&
  ((List.range i.2.1.length).all fun c => (List.range i.2.1.length).all fun d =>
    decide (c = d) ||
    !decide (((i.2.1.getD c []).headD (0, true)).2 = ((i.2.1.getD d []).headD (0, true)).2) ||
    decide (i.2.2.2.1.getD c 0 < i.2.2.2.1.getD d 0) ||
    (List.range (i.2.1.getD c []).length).all fun j =>
      (List.range (i.2.1.getD d []).length).all fun k =>
        (List.range (i.2.1.getD d []).length).all fun l =>
          decide ((i.2.2.2.2.getD c []).getD j 0 < (i.2.2.2.2.getD d []).getD k 0) ||
          decide ((i.2.2.2.2.getD d []).getD l 0 < (i.2.2.2.2.getD c []).getD j 0))

private theorem okay_iff (i : Drawing) : okay i = true ↔
    PlanarMonotoneRectilinearThreeSat.WellFormed i ∧ ∀ C ∈ i.2.1, 0 < C.length := by
  unfold okay PlanarMonotoneRectilinearThreeSat.WellFormed
    PlanarMonotoneRectilinearThreeSat.IsMonotoneRectilinearRepresentation side clause leg height
    PlanarMonotoneRectilinearThreeSat.varInterval
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, List.mem_range, List.dedup_eq_self, not_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨A, B⟩, C⟩, D⟩, E⟩, F⟩, G⟩, H⟩, I⟩, J⟩, K⟩
    rw [C] at F G
    refine ⟨⟨fun c hc => ⟨by have := (A c hc).1.1.2; omega, (A c hc).1.2, (A c hc).2⟩, B, C, D, E,
      F, fun u hu v hv hne => ?_, H, I, fun c hc d hd hs j hj k hk hne =>
        ((J c hc d hd).resolve_left (not_not.mpr hs) j hj k hk).resolve_left hne,
      fun c hc d hd hne hs hh j hj k hk l hl h => ?_⟩, fun c hc => (A c hc).1.1.1⟩
    · have := G u hu v hv
      tauto
    · refine hne ((((K c hc d hd).resolve_right fun h' => ?_).resolve_right
        (not_lt.mpr hh)).resolve_right (not_not.mpr hs))
      have := h' j hj k hk l hl
      omega
  · rintro ⟨⟨A, B, C, D, E, F, G, H, I, J, K⟩, L⟩
    rw [C]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun c hc => ⟨⟨⟨L c hc, by have := (A c hc).1; omega⟩, (A c hc).2.1⟩,
      (A c hc).2.2⟩, B⟩, rfl⟩, D⟩, E⟩, F⟩, fun u hu v hv => ?_⟩, H⟩, I⟩, fun c hc d hd => ?_⟩,
      fun c hc d hd => ?_⟩
    · have := G u hu v hv
      tauto
    · refine or_iff_not_imp_left.mpr fun hs j hj k hk => ?_
      have := J c hc d hd (not_not.mp hs) j hj k hk
      tauto
    · refine or_iff_not_imp_left.mpr fun h j hj k hk l hl => ?_
      simp only [not_or, not_not, not_lt] at h
      have := K c hc d hd h.1.1 h.1.2 h.2 j hj k hk l hl
      omega

private def noGraph : MonopolarityInstance := (0, [(0, 0)])

private theorem not_wellFormed_noGraph : ¬ WellFormed noGraph := fun h => by
  simpa [noGraph] using h.1.2 (0, 0) (by simp [noGraph])

private def reduce (i : Drawing) : MonopolarityInstance :=
  if okay i = true then emit (rows i) else noGraph

private theorem reduce_correct (i : Drawing) :
    (WellFormed (reduce i) ∧ MonopolarityFeasible (reduce i)) ↔
      PlanarMonotoneRectilinearThreeSat.WellFormed i ∧
        PlanarMonotoneRectilinearThreeSat.PlanarMonotoneRectilinearThreeSatFeasible i := by
  by_cases h : okay i = true
  · obtain ⟨hw, hp⟩ := (okay_iff i).mp h
    have hG := emit_correct (rows_good hw hp)
    rw [show reduce i = emit (rows i) from ite_eq_left h, rows_sat hw hp]
    exact ⟨fun hh => ⟨hw, hG.2.mp hh.2⟩, fun hh => ⟨hG.1, hG.2.mpr hh.2⟩⟩
  · rw [show reduce i = noGraph from ite_eq_right h]
    refine ⟨fun hh => (not_wellFormed_noGraph hh.1).elim, fun ⟨hw, s, _, hs⟩ =>
      (h ((okay_iff i).mpr ⟨hw, fun C hC => ?_⟩)).elim⟩
    obtain ⟨l, hl, -⟩ := hs C hC
    exact List.length_pos_of_mem hl

section Encoding

open Cslib.Complexity.PolynomialEncoding BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem raw_range_mul {l : α → List β} (hl : PolyRaw l) (n : ℕ) :
    PolyRaw fun a => List.range (n * (l a).length) :=
  (PolyRaw.range_length_comp
    (PolyRaw.listFlatMap (f := fun _ _ => List.range n) hl (PolyRaw.const _))).congr
    fun a => by simp [Nat.mul_comm]

private theorem raw_arcTest {R : α → List Row} {k a l b : α → ℕ} (hR : PolyRaw R) (hk : PolyRaw k)
    (ha : PolyRaw a) (hl : PolyRaw l) (hb : PolyRaw b) :
    PolyRaw fun x => arcTest (R x) (k x) (a x) (l x) (b x) := by
  unfold arcTest
  fun_prop

private theorem raw_emit : PolyRaw emit := by
  have h := raw_range_mul (PolyRaw.id (α := List Row)) 19
  have h₂ : PolyRaw fun R : List Row =>
      List.range (19 * R.length) ×ˢ List.range (19 * R.length) :=
    (PolyRaw.listFlatMap (f := fun R u => (List.range (19 * R.length)).map (Prod.mk u)) h
      (PolyRaw.listMap (f := fun (p : List Row × ℕ) (v : ℕ) => (p.2, v)) (PolyRaw.fst.comp h)
        (by fun_prop))).congr fun _ => rfl
  refine PolyRaw.pair (by fun_prop) (PolyRaw.filter_comp (p := fun (R : List Row) (e : ℕ × ℕ) =>
    decide (e.1 < e.2) && (arcTest R (e.1 / 19) (e.1 % 19) (e.2 / 19) (e.2 % 19) ||
      arcTest R (e.2 / 19) (e.2 % 19) (e.1 / 19) (e.1 % 19))) h₂ ?_)
  exact PolyRaw.and_comp (by fun_prop) (PolyRaw.or_comp
    (raw_arcTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (raw_arcTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))

private theorem raw_rows : PolyRaw rows := by
  refine PolyRaw.listMap (f := row) (raw_range_mul (by fun_prop) 3) ?_
  unfold row slot side leg clause
  fun_prop

private theorem raw_okay : PolyRaw okay := by
  unfold okay
  fun_prop

private theorem reduction : Cslib.Complexity.PolyManyOneRed
    PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec
    monopolarityC4ToC8FreePlanarSubcubicDec := by
  classical
  have raw : PolyRaw reduce := raw_okay.ite (raw_rows.comp raw_emit) (PolyRaw.const noGraph)
  have canonical : PolyCanonical Drawing := polyCanonical_prod polyCanonical_nat <|
    polyCanonical_prod (polyCanonical_list <| polyCanonical_list <|
      polyCanonical_prod polyCanonical_nat polyCanonical_bool) <|
    polyCanonical_prod (polyCanonical_list <|
      polyCanonical_prod polyCanonical_nat polyCanonical_nat) <|
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) <|
      polyCanonical_list <| polyCanonical_list polyCanonical_nat
  have decodable : PolyDecodable Drawing := polyDecodable_prod polyDecodable_nat <|
    polyDecodable_prod (polyDecodable_list <| polyDecodable_list <|
      polyDecodable_prod polyDecodable_nat polyDecodable_bool) <|
    polyDecodable_prod (polyDecodable_list <|
      polyDecodable_prod polyDecodable_nat polyDecodable_nat) <|
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) <|
      polyDecodable_list <| polyDecodable_list polyDecodable_nat
  refine ⟨_, (PolyRaw.decodeElim canonical decodable raw noGraph).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec
    monopolarityC4ToC8FreePlanarSubcubicDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := Drawing) x with
  | none => simp [not_wellFormed_noGraph]
  | some i =>
    rw [Option.elim_some, decide_eq_true_eq, decide_eq_true_eq]
    exact (reduce_correct i).symm

end Encoding

/-- **SAT reduces to MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Le and Nevries (2011, 2014). -/
public theorem satDec_polyManyOneRed_monopolarityC4ToC8FreePlanarSubcubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monopolarityC4ToC8FreePlanarSubcubicDec :=
  (PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans reduction

end MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic
