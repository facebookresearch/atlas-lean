/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Offsets

/-!
# Matching the vertices along the spanning cycle

An internal chord is confined to a single path group. Every contact on
the same page lies outside that chord. The contact positions of all groups
preserve the order of the slots, so matches between contacts inherit
the page separation proved for the grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

noncomputable section

variable {m n : ℕ} {g h : Site m n} {p q : Bool} {bits : List Bool} {a b c d : ℕ}

/-- For two valid within-group positions, the group index cannot decrease as the vertex
number increases. -/
theorem index_le_of_vertex_le (ha : a < (groupShape bits g).size)
    (hb : b < (groupShape bits h).size) (he : vertex bits g a ≤ vertex bits h b) :
    index g ≤ index h :=
  le_of_not_gt fun hl => he.not_gt (vertex_lt_of_index_lt hb ha hl)

/-- A potential contact consists of a site in spine order and one of its three
slots, numbered zero through two. -/
abbrev Contact (m n : ℕ) := Site m n × Fin 3

namespace Contact

/-- Slot number within the block. -/
def slot (x : Contact m n) := 3 * x.1.2.val + x.2.val

/-- Vertex number of the even path position assigned to this slot. -/
def atVertex (bits : List Bool) (x : Contact m n) :=
  vertex bits x.1 ((groupShape bits x.1).contact x.2)

/-- A slot match lifted to the contacts of the path groups. -/
def Bridge (bits : List Bool) (p : Bool) (x y : Contact m n) :=
  Match bits p x.1.1 (slot x) y.1.1 (slot y)

variable {x y u v : Contact m n}

/-- A local slot is below 1413. Its quotient and remainder modulo three give the site
position and contact index within the block. -/
theorem decode (x : Contact m n) :
    slot x / 3 = x.1.2.val ∧ slot x % 3 = x.2.val ∧ slot x < 1413 := by
  unfold slot
  omega

/-- Every slot below 1413 in a physical cell corresponds to a contact. -/
theorem exists_slot (z : Coord m n) (ha : a < 1413) :
    ∃ x : Contact m n, x.1.1 = z ∧ slot x = a :=
  ⟨((z, ⟨a / 3, by omega⟩), ⟨a % 3, by omega⟩), rfl, by simp [slot]; omega⟩

/-- A contact and its successor both lie strictly before the end of the group.
The contact is strictly after the group's first vertex. -/
theorem interior (bits : List Bool) (x : Contact m n) :
    0 < (groupShape bits x.1).contact x.2 ∧
    (groupShape bits x.1).contact x.2 + 1 < (groupShape bits x.1).size := by
  have := (groupShape bits x.1).bounds.2.2 _ x.2.isLt
  omega

/-- A contact always has a valid local position. -/
theorem valid (bits : List Bool) (x : Contact m n) :
    (groupShape bits x.1).contact x.2 < (groupShape bits x.1).size :=
  Nat.lt_of_succ_lt (interior bits x).2

/-- Contact positions are strictly increasing in global slot order. -/
theorem increasing (bits : List Bool) (hl : seat x.1.1 (slot x) < seat y.1.1 (slot y)) :
    atVertex bits x < atVertex bits y := by
  unfold seat slot at hl
  rcases lt_trichotomy (index x.1) (index y.1) with h | h | h
  · exact vertex_lt_of_index_lt (valid bits x) (valid bits y) h
  · obtain ⟨g, i⟩ := x
    obtain ⟨k, j⟩ := y
    change index g = index k at h
    obtain rfl := index_injective h
    dsimp only at hl
    simp only [atVertex, vertex, Shape.contact]
    omega
  · unfold index at h
    omega

/-- Equal global slots have the same group and the same contact index. -/
theorem seat_injective (he : seat x.1.1 (slot x) = seat y.1.1 (slot y)) : x = y := by
  obtain ⟨he, hs⟩ := seat_inj (decode x).2.2 (decode y).2.2 he
  have := decode x
  have := decode y
  exact Prod.ext (Prod.ext he (Fin.ext (by omega))) (Fin.ext (by omega))

/-- Vertex order of contacts is also sufficient for their global slot order. -/
theorem reflects (hl : atVertex bits x < atVertex bits y) :
    seat x.1.1 (slot x) < seat y.1.1 (slot y) := by
  rcases lt_trichotomy (seat x.1.1 (slot x)) (seat y.1.1 (slot y)) with h | h | h
  · exact h
  · exact (hl.ne (congrArg (atVertex bits) (seat_injective h))).elim
  · exact (hl.asymm (increasing bits h)).elim

/-- The global vertex assigned to a contact identifies that contact. -/
theorem atVertex_injective (bits : List Bool) :
    Function.Injective (atVertex (m := m) (n := n) bits) := by
  intro x y he
  apply seat_injective
  exact le_antisymm (le_of_not_gt fun h => (increasing bits h).ne he.symm)
    (le_of_not_gt fun h => (increasing bits h).ne he)

/-- The contact of a bridge is occupied on the bridge's page. -/
theorem Bridge.arm (h : Bridge bits p x y) :
    ((groupShape bits x.1).contact x.2, p) ∈ (groupShape bits x.1).arms := by
  exact Shape.mem_arms.mpr ⟨_, x.2.isLt, (Mode.page_iff x.2.isLt).mpr (Match.used h), rfl⟩

/-- Every contact listed by a group has a bridge to another group. -/
theorem bridge_of_arm (ha : (a, p) ∈ (groupShape bits g).arms) :
    ∃ i : Fin 3, ∃ y : Contact m n,
      Bridge bits p (g, i) y ∧ (groupShape bits g).contact i = a := by
  obtain ⟨i, hi, hp, he⟩ := Shape.mem_arms.mp ha
  obtain ⟨z, b, hb⟩ := (used_iff bits p g.1 (3 * g.2.val + i)).mp ((Mode.page_iff hi).mp hp)
  obtain ⟨y, rfl, rfl⟩ := exists_slot z hb.symm.used.bounds.1
  exact ⟨⟨i, hi⟩, y, hb, he⟩

/-- An oriented bridge gives the reverse bridge by `Match.symm`. -/
theorem Bridge.symm (h : Bridge bits p x y) : Bridge bits p y x := Match.symm h

/-- A bridge has a unique page and destination from a given contact. -/
theorem Bridge.unique (h : Bridge bits p x y) (h' : Bridge bits q x v) : p = q ∧ y = v := by
  obtain ⟨hp, he, hs⟩ := Match.unique h h'
  exact ⟨hp, seat_injective (by rw [he, hs])⟩

/-- Bridge endpoints in increasing vertex order belong to strictly ordered groups. -/
theorem Bridge.ordered (h : Bridge bits p x y) (hl : atVertex bits x < atVertex bits y) :
    index x.1 < index y.1 := by
  refine lt_of_le_of_ne (index_le_of_vertex_le (valid bits x) (valid bits y) hl.le) ?_
  intro he
  have hg := index_injective he
  apply Match.apart h (congrArg Prod.fst hg)
  rw [(decode x).1, (decode y).1, hg]

/-- Two bridges on the same page, each oriented toward increasing vertex numbers, cannot
alternate in vertex order by `Match.nested`. -/
theorem Bridge.nested (h : Bridge bits p x y) (h' : Bridge bits p u v)
    (hab : atVertex bits x < atVertex bits y) (hcd : atVertex bits u < atVertex bits v)
    (hl : atVertex bits x < atVertex bits u) (hm : atVertex bits u < atVertex bits y) :
    atVertex bits v ≤ atVertex bits y :=
  le_of_not_gt fun hr => (Match.nested h h' (reflects hab) (reflects hcd) (reflects hl)
    (reflects hm)).not_gt (reflects hr)

/-- Endpoints of an increasing bridge are not consecutive along the cycle,
including across the final edge. -/
theorem Bridge.gap (h : Bridge bits p x y) (hl : atVertex bits x < atVertex bits y) :
    atVertex bits x + 1 < atVertex bits y ∧
      atVertex bits y + 1 < order m n + atVertex bits x := by
  have hg := vertex_lt_of_index_lt (interior bits x).2 (valid bits y) (h.ordered hl)
  have hy := vertex_lt (interior bits y).2
  unfold atVertex vertex at *
  omega

end Contact

open Contact

/-- Chords of the full cycle, with either orientation. Each is internal to
one path group or is a bridge between two groups. -/
inductive Chord (m n : ℕ) (bits : List Bool) : Bool → ℕ → ℕ → Prop
  | inner {g : Site m n} {p : Bool} {a b : ℕ} (h : (groupShape bits g).Pair p a b) :
      Chord m n bits p (vertex bits g a) (vertex bits g b)
  | outer {x y : Contact m n} {p : Bool} (h : Bridge bits p x y) :
      Chord m n bits p (atVertex bits x) (atVertex bits y)

private theorem paired_bounds {s : Shape} (h : s.Pair p a b) : a < s.size ∧ b < s.size ∧ a ≠ b := by
  rcases h with h | h <;> have := Shape.chord_bounds h <;> omega

private theorem inner_ne_contact {x y : Contact m n} (h : (groupShape bits g).Pair p a b)
    (he : vertex bits g a = atVertex bits x) (hb : Bridge bits q x y) : False := by
  obtain ⟨rfl, rfl⟩ := vertex_inj (paired_bounds h).1 (valid bits x) he
  exact h.not_arm q hb.arm

/-- The chord relation is symmetric. -/
theorem Chord.symm (h : Chord m n bits p a b) : Chord m n bits p b a := by
  cases h with
  | inner he => exact .inner (Or.symm he)
  | outer he => exact .outer he.symm

/-- The endpoints lie in the vertex range and are distinct. -/
theorem Chord.bounds (h : Chord m n bits p a b) : a < order m n ∧ b < order m n ∧ a ≠ b := by
  cases h with
  | inner he =>
    obtain ⟨ha, hb, hn⟩ := paired_bounds he
    exact ⟨vertex_lt ha, vertex_lt hb, fun h => hn (vertex_inj ha hb h).2⟩
  | @outer x y p he =>
    refine ⟨vertex_lt (valid bits x), vertex_lt (valid bits y), fun h => ?_⟩
    obtain rfl := atVertex_injective bits h
    exact Match.apart he rfl rfl

/-- Every vertex lies on a chord. -/
theorem chord_exists (bits : List Bool) (ha : a < order m n) : ∃ p b, Chord m n bits p a b := by
  obtain ⟨g, u, hu, rfl⟩ := exists_vertex bits ha
  rcases Shape.covers hu with ⟨p, b, he⟩ | ⟨p, he⟩
  · exact ⟨p, _, .inner he⟩
  · obtain ⟨i, y, hb, rfl⟩ := bridge_of_arm he
    exact ⟨p, atVertex bits y, .outer (x := (g, i)) (y := y) hb⟩

/-- Each vertex determines the unique page and other endpoint of its chord. -/
theorem Chord.unique (h : Chord m n bits p a b) (h' : Chord m n bits q a c) :
    p = q ∧ b = c := by
  generalize he : a = d at h'
  cases h with
  | inner hi =>
    cases h' with
    | inner hj =>
      obtain ⟨rfl, rfl⟩ := vertex_inj (paired_bounds hi).1 (paired_bounds hj).1 he
      obtain ⟨rfl, rfl⟩ := hi.unique hj
      exact ⟨rfl, rfl⟩
    | outer hj => exact (inner_ne_contact hi he hj).elim
  | outer hi =>
    cases h' with
    | inner hj => exact (inner_ne_contact hj he.symm hi).elim
    | outer hj =>
      obtain rfl := atVertex_injective bits he
      obtain ⟨rfl, rfl⟩ := hi.unique hj
      exact ⟨rfl, rfl⟩

private theorem forward_pair (h : (groupShape bits g).Pair p a b)
    (hl : vertex bits g a < vertex bits g b) : (a, b, p) ∈ (groupShape bits g).chords := by
  rcases h with h | h
  · exact h
  · have := Shape.chord_bounds h
    unfold vertex at hl
    omega

/-- No increasing chord is a consecutive pair or the closing edge of the cycle. -/
theorem Chord.gap (h : Chord m n bits p a b) (hl : a < b) :
    a + 1 < b ∧ b + 1 < order m n + a := by
  cases h with
  | @inner g p i j he =>
    have h₁ := Shape.chord_bounds (forward_pair he hl)
    have h₂ := (groupShape bits g).bounds.1
    have h₃ := vertex_lt (g := g) (bits := bits) (a := (groupShape bits g).size - 1) (by omega)
    unfold vertex at *
    omega
  | outer he => exact he.gap hl

private theorem within_group (h₁ : (groupShape bits g).Pair p a b)
    (hc : c < (groupShape bits h).size) (hl : vertex bits g a < vertex bits h c)
    (hm : vertex bits h c < vertex bits g b) : g = h := by
  have hb := paired_bounds h₁
  exact index_injective (le_antisymm (index_le_of_vertex_le hb.1 hc hl.le)
    (index_le_of_vertex_le hc hb.2.1 hm.le))

private theorem between_impossible {x y : Contact m n} (h : (groupShape bits g).Pair p a b)
    (he : Bridge bits p x y) (hl : vertex bits g a < atVertex bits x)
    (hm : atVertex bits x < vertex bits g b) : False := by
  have hs := forward_pair h (hl.trans hm)
  obtain rfl := within_group h (valid bits x) hl hm
  have := Shape.outside hs he.arm
  unfold atVertex vertex at *
  omega

/-- Two increasing chords on the same page cannot have strictly alternating endpoints. -/
theorem Chord.nested (h : Chord m n bits p a b) (h' : Chord m n bits p c d)
    (hab : a < b) (hcd : c < d) (hl : a < c) (hm : c < b) : d ≤ b := by
  cases h with
  | inner hi =>
    cases h' with
    | inner hj =>
      obtain rfl := within_group hi (paired_bounds hj).1 hl hm
      have hn := Shape.nested (forward_pair hi hab) (forward_pair hj hcd)
      unfold vertex at *
      omega
    | outer hj => exact (between_impossible hi hj hl hm).elim
  | outer hi =>
    cases h' with
    | inner hj => exact le_of_not_gt (between_impossible hj hi.symm hm)
    | outer hj => exact hi.nested hj hab hcd hl hm

/-- For a nonempty grid the two chords at the cut of the last separator
are on the upper page. The cut is after vertex `order m n - 4`. -/
theorem chord_cut (bits : List Bool) (h : 0 < order m n) :
    Chord m n bits true (order m n - 6) (order m n - 4) ∧
    Chord m n bits true (order m n - 3) (order m n - 1) := by
  obtain ⟨g, a, ha, he⟩ := exists_vertex bits (show order m n - 1 < order m n by omega)
  have hs := (groupShape bits g).bounds.1
  have hv := vertex_lt (bits := bits) (g := g) (a := (groupShape bits g).size - 1) (by omega)
  have ht (i : ℕ) (hi : i ≤ 6) : order m n - i = vertex bits g ((groupShape bits g).size - i) := by
    unfold vertex at *
    omega
  rw [ht 6 (by decide), ht 4 (by decide), ht 3 (by decide), ht 1 (by decide)]
  exact ⟨.inner (.inl (groupShape bits g).cut.1), .inner (.inl (groupShape bits g).cut.2)⟩

/-- Cyclic neighbors in either orientation, including the last-to-first pair. The vertex
range is checked separately. -/
def Consecutive (N a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = N) ∨ (b = 0 ∧ a + 1 = N)

/-- The output adjacency consists of the spanning cycle and the two-page
perfect matching. The vertex range is checked separately. -/
def Adj (m n : ℕ) (bits : List Bool) (a b : ℕ) : Prop :=
  Consecutive (order m n) a b ∨ ∃ p, Chord m n bits p a b

/-- Adjacency is symmetric, including the closing pair of the spanning cycle. -/
theorem Adj.symm (h : Adj m n bits a b) : Adj m n bits b a := by
  rcases h with h | ⟨p, h⟩
  · left
    unfold Consecutive at *
    tauto
  · exact .inr ⟨p, h.symm⟩

/-- A chord is distinct from both cycle incidences at its first endpoint. -/
theorem Chord.not_consecutive (h : Chord m n bits p a b) : ¬Consecutive (order m n) a b := by
  have hn := h.bounds.2.2
  unfold Consecutive
  rcases lt_or_gt_of_ne hn with hl | hl
  · have := h.gap hl
    omega
  · have := h.symm.gap hl
    omega

end

end MetaMathlibExt.Complexity.NPComplete.CubicTile
