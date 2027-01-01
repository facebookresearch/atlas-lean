/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Contacts

/-!
# Placing tiles on the skew grid

Place a core at each occupied site, skewing the two positive unit steps to `(4,1)` and
`(1,4)`. The smaller cores route an outgoing edge through a pair of singleton bends. The
larger ones use the last contact directly. Only sites at the transverse diagonal offset
can interfere with one another, so neither may carry a large core at such an offset.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid

open Core

@[expose] public section

/-- A finite set of grid sites and a flag indicating a side-four core instead of side three. -/
structure Net where
  /-- Occupied sites. -/
  sites : Finset Cell
  /-- Which sites use the larger core. -/
  large : Cell → Bool

/-- If two occupied sites differ by `(1,-1)`, both must have the smaller core. -/
def Net.Spaced (G : Net) : Prop := ∀ p ∈ G.sites, ∀ q ∈ G.sites,
  p.1 + 1 = q.1 → q.2 + 1 = p.2 → G.large p = false ∧ G.large q = false

/-- `none` is a core, `some (v,b)` the first or second bend on its outgoing `v` link. -/
abbrev Tag := Option (Bool × Bool)

/-- The translated origin of a site on the skew grid, padded by one on each axis. -/
def anchor (p : Cell) : Cell := (4 * p.1 + p.2 + 1, p.1 + 4 * p.2 + 1)

/-- Use `x` along the indicated axis and `y` across it. -/
def along (v : Bool) (x y : ℕ) : Cell := if v then (y, x) else (x, y)

/-- Position within the site's four-by-four box. -/
def offset : Tag → Cell
  | none => (0, 0)
  | some (v, b) => along v 3 (if b then 2 else 1)

/-- The tile at a site and tag, whether or not the tag occurs. -/
def Net.tile (G : Net) (p : Cell) (a : Tag) : Tile :=
  ⟨anchor p + offset a, if a.isSome then 1 else if G.large p then 4 else 3⟩

/-- A bend occurs on a positive link out of a small core, and a core at every site. -/
def Net.Live (G : Net) (p : Cell) (a : Tag) : Prop :=
  p ∈ G.sites ∧ ∀ v b, a = some (v, b) → G.large p = false ∧ step p v ∈ G.sites

/-- Tiles in the grid, including both bends on each outgoing link of a small core. -/
def Net.tiles (G : Net) : Finset Tile := G.sites.biUnion fun p =>
  insert (G.tile p none) (((Finset.univ : Finset (Bool × Bool)).filter fun d =>
    G.large p = false ∧ step p d.1 ∈ G.sites).image fun d => G.tile p (some d))

/-- Tag of the last tile in a positive link before reaching the next site. -/
def lastTag (x v : Bool) : Tag := if x then none else some (v, true)

/-- The possible directed contacts: core to bend, bend to bend, and exit to next core.
The two endpoint tags are required separately to be live. -/
def Net.Wire (G : Net) (p : Cell) (a : Tag) (q : Cell) (b : Tag) (v : Bool) : Prop :=
  (p = q ∧ a = none ∧ b = some (v, false)) ∨
  (p = q ∧ a = some (!v, false) ∧ b = some (!v, true)) ∨
  (step p v = q ∧ a = lastTag (G.large p) v ∧ b = none)

/-- Membership of a tile is witnessed by a live grid position and tag. -/
theorem Net.mem_tiles {G : Net} {t : Tile} : t ∈ G.tiles ↔
    ∃ p a, G.Live p a ∧ G.tile p a = t := by
  constructor
  · intro h
    obtain ⟨p, hp, hm⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_insert.mp hm with rfl | he
    · exact ⟨p, none, ⟨hp, by simp⟩, rfl⟩
    obtain ⟨⟨v, b⟩, hd, rfl⟩ := Finset.mem_image.mp he
    refine ⟨p, some (v, b), ⟨hp, ?_⟩, rfl⟩
    intro w c eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact (Finset.mem_filter.mp hd).2
  · rintro ⟨p, a, ha, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨p, ha.1, ?_⟩
    rcases a with _ | ⟨v, b⟩
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(v, b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2 v b rfl⟩, rfl⟩)

/-- A live tag gives a member of the tile family. -/
theorem Net.Live.mem {G : Net} {p : Cell} {a : Tag} (ha : G.Live p a) : G.tile p a ∈ G.tiles :=
  Net.mem_tiles.mpr ⟨p, a, ha, rfl⟩

end

private def localCells (x : Bool) (a : Tag) : List Cell :=
  if a.isSome then [offset a] else cells (if x then 4 else 3)

-- A possible offset of a cell in the site box. The first and last corners are always empty.
private def Box (x : Bool) (p : Cell) : Prop :=
  p.1 ≤ 3 ∧ p.2 ≤ 3 ∧ (x = false → p.1 + p.2 = 3 → p.1 ≠ 0 ∧ p.2 ≠ 0)

private def Span (x : Bool) (p : Cell) : Prop :=
  Box x p ∧ 0 < p.1 + p.2 ∧ p.1 + p.2 < 6 ∧ (x = false → p ≠ (2, 2))

private def tip (x : Bool) (a : Tag) (v b : Bool) : Cell :=
  if a.isSome then offset a else port (if x then 4 else 3) v b

variable {G : Net} {p q : Cell} {a b : Tag} {v : Bool}

private theorem local_mem {c : Cell} : c ∈ (G.tile p a).region ↔
    ∃ u ∈ localCells (G.large p) a, anchor p + u = c := by
  rw [Tile.mem_region]
  cases a <;> cases hx : G.large p <;>
    simp [Net.tile, Tile.shape, offset, localCells, hx, show ((0, 0) : Cell) = 0 by rfl]

private theorem span (ha : G.Live p a) {u : Cell} (hu : u ∈ localCells (G.large p) a) :
    Span (G.large p) u := by
  rcases a with _ | ⟨v, b⟩
  · cases hx : G.large p <;>
      simp [localCells, Span, Box, hx, Prod.ext_iff] at hu ⊢ <;> omega
  · rw [show G.large p = false from (ha.2 _ _ rfl).1] at hu ⊢
    obtain rfl := List.mem_singleton.mp hu
    cases v <;> cases b <;> unfold Span Box <;> decide +kernel

private theorem bbox (ha : G.Live p a) {u : Cell} (hx : u.1 < (G.tile p a).n)
    (hy : u.2 < (G.tile p a).n) : Box (G.large p) (offset a + u) := by
  rcases a with _ | ⟨v, b⟩
  · cases he : G.large p <;> simp [offset, Net.tile, he, Box] at hx hy ⊢ <;> omega
  · have he := (ha.2 _ _ rfl).1
    cases v <;> cases b <;> simp [offset, along, Net.tile, he, Box] at hx hy ⊢ <;> omega

private theorem inside_box (ha : G.Live p a) (hb : G.Live p b) {u : Cell}
    (hx : u.1 < (G.tile p a).n) (hy : u.2 < (G.tile p a).n)
    (hu : offset a + u ∈ localCells (G.large p) b) : a = b ∧ u ∈ (G.tile p a).shape := by
  rcases a with _ | ⟨v, c⟩ <;> rcases b with _ | ⟨w, d⟩
  · cases he : G.large p <;> simpa [offset, localCells, Net.tile, Tile.shape, he] using hu
  · have he := (hb.2 _ _ rfl).1
    cases w <;> cases d <;>
      simp [Net.tile, he, localCells, offset, along, Prod.ext_iff] at hu hx hy <;> omega
  · have he := (ha.2 _ _ rfl).1
    cases v <;> cases c <;> simp [he, localCells, offset, along] at hu
  · have hz : u = (0, 0) := by
      simp [Net.tile] at hx hy
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    subst u
    cases v <;> cases c <;> cases w <;> cases d <;>
      simp [localCells, offset, along, Net.tile, Tile.shape] at hu ⊢

private theorem same_site (hg : G.Spaced) (hp : p ∈ G.sites) (hq : q ∈ G.sites)
    {u z : Cell} (hu : u.1 ≤ 3 ∧ u.2 ≤ 3) (hz : Box (G.large q) z)
    (he : anchor p + u = anchor q + z) : p = q := by
  have h₁ := hg _ hp _ hq
  have h₂ := hg _ hq _ hp
  simp only [Box, anchor, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hz he ⊢
  by_cases h : G.large q = false
  · have := hz.2.2 h
    omega
  · have hn₁ : ¬(p.1 + 1 = q.1 ∧ q.2 + 1 = p.2) := fun a => h (h₁ a.1 a.2).2
    have hn₂ : ¬(q.1 + 1 = p.1 ∧ p.2 + 1 = q.2) := fun a => h (h₂ a.1 a.2).1
    omega

private theorem next_site (hg : G.Spaced) (hp : p ∈ G.sites) (hq : q ∈ G.sites)
    {u z : Cell} (hu : Span (G.large p) u) (hz : Span (G.large q) z)
    (he : step (anchor p + u) v = anchor q + z) (hne : p ≠ q) :
    step p v = q ∧ u = along v 3 2 ∧ z = along v 0 1 := by
  have hn₁ : ¬(p.1 + 1 = q.1 ∧ q.2 + 1 = p.2) := by
    rintro ⟨h, h'⟩
    obtain ⟨ha, hb⟩ := hg _ hp _ hq h h'
    have := hu.1.2.2 ha
    have := hz.1.2.2 hb
    cases v <;> simp [step, anchor, Prod.ext_iff] at he <;> unfold Span Box at hu hz <;> omega
  have hn₂ : ¬(q.1 + 1 = p.1 ∧ p.2 + 1 = q.2) := by
    rintro ⟨h, h'⟩
    obtain ⟨ha, hb⟩ := hg _ hq _ hp h h'
    have := hu.1.2.2 hb
    have := hz.1.2.2 ha
    cases v <;> simp [step, anchor, Prod.ext_iff] at he <;> unfold Span Box at hu hz <;> omega
  unfold Span Box at hu hz
  cases v <;> simp [step, anchor, along, Prod.ext_iff] at he hne ⊢ <;> omega

private theorem same_patch (ha : G.Live p a) (hb : G.Live p b) (hne : a ≠ b)
    {u : Cell} (hu : u ∈ localCells (G.large p) a)
    (hz : step u v ∈ localCells (G.large p) b) :
    G.Wire p a p b v ∧ u = tip (G.large p) a v true := by
  rcases a with _ | ⟨w, c⟩ <;> rcases b with _ | ⟨z, d⟩
  · exact False.elim (hne rfl)
  · have he := (hb.2 _ _ rfl).1
    cases v <;> cases z <;> cases d <;>
      simp [he, Net.Wire, localCells, offset, step, along, Prod.ext_iff, tip, port] at hu hz ⊢ <;>
      omega
  · have he := (ha.2 _ _ rfl).1
    cases v <;> cases w <;> cases c <;>
      simp [he, localCells, offset, step, along, Prod.ext_iff] at hu hz <;> omega
  · obtain rfl := List.mem_singleton.mp hu
    cases v <;> cases w <;> cases c <;> cases z <;> cases d <;>
      simp [localCells, Net.Wire, offset, step, along, tip] at hz ⊢

private theorem far_side (ha : G.Live p a) (hu : along v 3 2 ∈ localCells (G.large p) a) :
    a = lastTag (G.large p) v ∧ along v 3 2 = tip (G.large p) a v true := by
  rcases a with _ | ⟨w, b⟩
  · cases v <;> cases he : G.large p <;>
      simp [localCells, along, lastTag, tip, port, he] at hu ⊢
  · have he := (ha.2 _ _ rfl).1
    cases v <;> cases w <;> cases b <;>
      simp [localCells, along, offset, lastTag, tip, he] at hu ⊢

private theorem near_side (hz : along v 0 1 ∈ localCells (G.large q) b) : b = none := by
  rcases b with _ | ⟨w, d⟩
  · rfl
  cases w <;> cases d <;> cases v <;> simp [localCells, offset, along] at hz

private theorem face_out (G : Net) (p : Cell) (a : Tag) (v : Bool) :
    (G.tile p a).face v true = (anchor p + tip (G.large p) a v true, v) := by
  cases a <;> cases h : G.large p <;>
    simp [Tile.face, Tile.socket, Net.tile, h, tip, offset]

/-- When the second tag is live, the endpoints of a wire identify the same contact edge. -/
public theorem Net.Wire.faces (hb : G.Live q b) (h : G.Wire p a q b v) :
    (G.tile p a).face v true = (G.tile q b).face v false := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have he := (hb.2 _ _ rfl).1
    cases v <;> simp [Net.tile, Tile.face, Tile.socket, offset, port, he, along, step,
      Prod.ext_iff]
  · cases v <;> simp [Net.tile, Tile.face, Tile.socket, offset, along, step, Prod.ext_iff]
  · cases hx : G.large p <;> cases hy : G.large (step p v) <;>
      simp only [lastTag, Tile.face, Tile.socket, Net.tile, hx, hy] <;> cases v <;>
      simp [offset, anchor, along, step, port, Prod.ext_iff] <;> omega

private theorem classify (hg : G.Spaced) (ha : G.Live p a) (hb : G.Live q b) {c : Cell}
    (hu' : c ∈ (G.tile p a).region) (hz' : step c v ∈ (G.tile q b).region)
    (hne : (p, a) ≠ (q, b)) : G.Wire p a q b v ∧ (c, v) = (G.tile p a).face v true := by
  obtain ⟨u, hu, rfl⟩ := local_mem.mp hu'
  obtain ⟨z, hz, he⟩ := local_mem.mp hz'
  rw [face_out]
  by_cases hp : p = q
  · subst q
    have eq : z = step u v := by
      apply add_left_cancel (a := anchor p)
      rw [he]
      cases v <;> simp [step, Prod.ext_iff, add_assoc]
    subst z
    obtain ⟨hw, h⟩ := same_patch ha hb (fun h => hne (h ▸ rfl)) hu hz
    exact ⟨hw, by rw [h]⟩
  · obtain ⟨h, rfl, rfl⟩ := next_site hg ha.1 hb.1 (span ha hu) (span hb hz) he.symm hp
    obtain ⟨hx, hy⟩ := far_side ha hu
    exact ⟨.inr (.inr ⟨h, hx, near_side hz⟩), by rw [hy]⟩

private theorem gap (hg : G.Spaced) (hp : p ∈ G.sites) {u : Cell} (hb : u.1 ≤ 3 ∧ u.2 ≤ 3)
    (hu : ¬Span (G.large p) u) : anchor p + u ∉ board G.tiles := by
  intro h
  obtain ⟨t, ht, hm⟩ := mem_board.mp h
  obtain ⟨q, b, hq, rfl⟩ := Net.mem_tiles.mp ht
  obtain ⟨z, hz, he⟩ := local_mem.mp hm
  have hs := span hq hz
  obtain rfl := same_site hg hp hq.1 hb hs.1 he.symm
  exact hu (add_left_cancel he ▸ hs)

private theorem bar {r : Rect} {o : Cell} {x y : ℕ} (hy : 0 < y)
    (he : (o + along v x y, v) ∈ kept [r])
    (h₁ : ¬inRect r (o + along v x (y - 1)) ∨ ¬inRect r (o + along v (x + 1) (y - 1)))
    (h₂ : ¬inRect r (o + along v x (y + 1)) ∨ ¬inRect r (o + along v (x + 1) (y + 1))) :
    Thin r v := by
  obtain ⟨a, ha, hp, hq⟩ := mem_kept.mp he
  obtain rfl := List.mem_singleton.mp ha
  cases v <;> simp only [inside_iff, Thin, step, along, Prod.fst_add, Prod.snd_add,
    Bool.false_eq_true, ↓reduceIte] at hp hq h₁ h₂ ⊢ <;> omega

private theorem narrow_wire (hg : G.Spaced) (ha : G.Live p a) (hb : G.Live q b)
    (h : G.Wire p a q b v) {r : Rect} (hr : ∀ c, inRect r c → c ∈ board G.tiles)
    (he : (G.tile p a).face v true ∈ kept [r]) : Thin r v := by
  have clear (q) (hq : q ∈ G.sites) : ¬inRect r (anchor q + (0, 0)) := fun h =>
    gap hg hq (u := (0, 0)) (by decide) (by simp [Span]) (hr _ h)
  have forward (w : Bool) (hq : step p w ∈ G.sites) :
      ¬inRect r (anchor p + along w 4 1) := by
    rw [show anchor p + along w 4 1 = anchor (step p w) + (0, 0) by
      cases w <;> simp [anchor, along, step, Prod.ext_iff] <;> omega]
    exact clear _ hq
  rw [face_out] at he
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hx := (hb.2 _ _ rfl).1
    rw [show tip (G.large p) none v true = along v 2 1 by cases v <;> simp [hx, tip, port, along]]
      at he
    apply bar (by decide) he
    · right
      exact fun h => gap hg ha.1 (by cases v <;> decide)
        (by cases v <;> simp [Span, Box, along, hx]) (hr _ h)
    · left
      exact fun h => gap hg ha.1 (by cases v <;> decide)
        (by cases v <;> simp [Span, along, hx]) (hr _ h)
  · rw [show tip (G.large p) (some (!v, false)) v true = along v 1 3 by cases v <;> rfl] at he
    apply bar (by decide) he
    · right
      have hx := (ha.2 _ _ rfl).1
      exact fun h => gap hg ha.1 (by cases v <;> decide)
        (by cases v <;> simp [Span, along, hx]) (hr _ h)
    · left
      rw [show along v 1 (3 + 1) = along (!v) 4 1 by cases v <;> rfl]
      exact forward _ (ha.2 _ _ rfl).2
  · rw [show tip (G.large p) (lastTag (G.large p) v) v true = along v 3 2 by
        cases G.large p <;> cases v <;> rfl] at he
    apply bar (by decide) he
    · exact .inr (forward _ hb.1)
    · left
      exact fun h => gap hg ha.1 (by cases v <;> decide)
        (by cases v <;> simp [Span, along]) (hr _ h)

private theorem isolated (hg : G.Spaced) (ha : G.Live p a) (hb : G.Live q b) {u : Cell}
    (hx : u.1 < (G.tile p a).n) (hy : u.2 < (G.tile p a).n)
    (h : (G.tile p a).o + u ∈ (G.tile q b).region) :
    (p, a) = (q, b) ∧ u ∈ (G.tile p a).shape := by
  obtain ⟨z, hz, he⟩ := local_mem.mp h
  have box := bbox ha hx hy
  change anchor q + z = anchor p + offset a + u at he
  rw [add_assoc] at he
  obtain rfl := same_site hg ha.1 hb.1 ⟨box.1, box.2.1⟩ (span hb hz).1 he.symm
  obtain rfl := add_left_cancel he
  obtain ⟨rfl, hu⟩ := inside_box ha hb hx hy hz
  exact ⟨rfl, hu⟩

/-- In a spaced net, a cell shared by two live tags identifies the site and tag. -/
public theorem Net.Spaced.unique (hg : G.Spaced) (ha : G.Live p a) (hb : G.Live q b)
    {c : Cell} (hc : c ∈ (G.tile p a).region) (hd : c ∈ (G.tile q b).region) :
    (p, a) = (q, b) := by
  obtain ⟨u, hu, rfl⟩ := Tile.mem_region.mp hc
  have h : u.1 < (G.tile p a).n ∧ u.2 < (G.tile p a).n := by
    unfold Tile.shape at hu
    split at hu
    · next hn => rw [List.mem_singleton] at hu; simp [hu, hn]
    · exact ⟨(mem_cells.mp hu).1, (mem_cells.mp hu).2.1⟩
  exact (isolated hg ha hb h.1 h.2 hd).1

private theorem tile_size (G : Net) (p : Cell) (a : Tag) :
    (G.tile p a).n = 1 ∨ (G.tile p a).n = 3 ∨ (G.tile p a).n = 4 := by
  simp only [Net.tile]
  split_ifs <;> simp

private theorem tile_pad (G : Net) (p : Cell) (a : Tag) :
    0 < (G.tile p a).o.1 ∧ 0 < (G.tile p a).o.2 := by
  simp only [Net.tile, anchor, Prod.fst_add, Prod.snd_add]
  omega

private theorem face_ends (G : Net) (p : Cell) (a : Tag) (v b : Bool) :
    point ((G.tile p a).face v b) b ∈ (G.tile p a).region ∧
    point ((G.tile p a).face v b) (!b) ∉ (G.tile p a).region := by
  obtain ⟨he, hi, ho⟩ := Layout.face_spec (tile_size G p a) (tile_pad G p a) v b
  exact ⟨he.symm ▸ Tile.add_mem_region.mpr hi, ho⟩

/-- In a spaced net every adjacency across a live contact reaches a live tag by a wire. -/
public theorem Net.Spaced.bridge (hg : G.Spaced) (ha : G.Live p a) {s : Bool}
    (he : (G.tile p a).face v s ∈ adj (board G.tiles)) :
    ∃ q b, G.Live q b ∧ (if s then G.Wire p a q b v else G.Wire q b p a v) := by
  obtain ⟨hi, ho⟩ := face_ends G p a v s
  have hq : point ((G.tile p a).face v s) (!s) ∈ board G.tiles := by
    cases s
    · exact (mem_adj.mp he).1
    · exact (mem_adj.mp he).2
  obtain ⟨t, ht, h⟩ := mem_board.mp hq
  obtain ⟨q, b, hb, rfl⟩ := Net.mem_tiles.mp ht
  have ne : (p, a) ≠ (q, b) := by
    intro heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ho h
  refine ⟨q, b, hb, ?_⟩
  cases s
  · exact (classify hg hb ha (c := ((G.tile p a).face v false).1) (v := v) h hi ne.symm).1
  · exact (classify hg ha hb (c := ((G.tile p a).face v true).1) (v := v) hi h ne).1

/-- For a wire between live tags, both endpoints of its contact are on the board. -/
public theorem Net.Wire.adj (ha : G.Live p a) (hb : G.Live q b) (hw : G.Wire p a q b v) :
    (G.tile p a).face v true ∈ Core.adj (board G.tiles) := by
  apply mem_adj.mpr
  refine ⟨mem_board.mpr ⟨_, ha.mem, (face_ends G p a v true).1⟩, ?_⟩
  rw [hw.faces hb]
  exact mem_board.mpr ⟨_, hb.mem, (face_ends G q b v false).1⟩

private theorem bends (hg : G.Spaced) (ha : G.Live p a) (hn : (G.tile p a).n = 1) :
    0 < weight ((G.tile p a).bits (adj (board G.tiles))) ∧
      ∀ v, (G.tile p a).face v false ∈ adj (board G.tiles) →
        (G.tile p a).face v true ∉ adj (board G.tiles) := by
  rcases a with _ | ⟨w, c⟩
  · cases h : G.large p <;> simp [Net.tile, h] at hn
  have live (d : Bool) : G.Live p (some (w, d)) := by
    refine ⟨ha.1, ?_⟩
    intro x y eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ha.2 _ _ rfl
  have hw : G.Wire p (some (w, false)) p (some (w, true)) (!w) :=
    .inr (.inl ⟨rfl, by simp, by simp⟩)
  have he := hw.adj (live false) (live true)
  have he' := he
  rw [hw.faces (live true)] at he'
  constructor
  · have bit := Tile.bits_iff.mpr he
    have bit' := Tile.bits_iff.mpr he'
    cases w <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at bit bit' <;>
      simp only [weight, bit, bit', Bool.toNat_true] <;> omega
  · intro v h₁ h₂
    obtain ⟨q, b, _, hq⟩ := hg.bridge ha h₁
    obtain ⟨r, d, _, hr⟩ := hg.bridge ha h₂
    change G.Wire q b p (some (w, c)) v at hq
    change G.Wire p (some (w, c)) r d v at hr
    cases h : G.large p <;> cases v <;> cases w <;> cases c <;>
      simp [Net.Wire, lastTag, h] at hq hr

/-- The skew-grid placement of a spaced net satisfies all geometric layout conditions. -/
public theorem Net.Spaced.layout (hg : G.Spaced) : Layout G.tiles := by
  constructor
  · intro t ht
    obtain ⟨p, a, _, rfl⟩ := Net.mem_tiles.mp ht
    exact tile_size G p a
  · intro t ht
    obtain ⟨p, a, _, rfl⟩ := Net.mem_tiles.mp ht
    exact tile_pad G p a
  · intro t ht u hu c hc hd
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    obtain ⟨q, b, hb, rfl⟩ := Net.mem_tiles.mp hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.unique ha hb hc hd)
    rfl
  · intro t ht u hx hy h
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    obtain ⟨s, hs, he⟩ := mem_board.mp h
    obtain ⟨q, b, hb, rfl⟩ := Net.mem_tiles.mp hs
    exact (isolated hg ha hb hx hy he).2
  · intro t ht e he s hi ho
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    obtain ⟨u, hu, hq⟩ := mem_board.mp (show point e (!s) ∈ board G.tiles by
      cases s
      · exact (mem_adj.mp he).1
      · exact (mem_adj.mp he).2)
    obtain ⟨q, b, hb, rfl⟩ := Net.mem_tiles.mp hu
    have hn : (p, a) ≠ (q, b) := by
      rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ho hq
    cases s
    · obtain ⟨hw, he⟩ := classify hg hb ha (v := e.2) (c := e.1) hq hi hn.symm
      exact he.trans (hw.faces ha)
    · exact (classify hg ha hb (v := e.2) (c := e.1) hi hq hn).2
  · intro t ht h
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    exact bends hg ha h
  · intro t ht v s r hr he
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    have ha' : (G.tile p a).face v s ∈ adj (board G.tiles) := by
      obtain ⟨u, hu, h₁, h₂⟩ := mem_kept.mp he
      obtain rfl := List.mem_singleton.mp hu
      exact mem_adj.mpr ⟨hr _ h₁, hr _ h₂⟩
    obtain ⟨q, b, hb, hw⟩ := hg.bridge ha ha'
    cases s
    · change G.Wire q b p a v at hw
      exact narrow_wire hg hb ha hw hr ((hw.faces ha).symm ▸ he)
    · exact narrow_wire hg ha hb hw hr he

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid
