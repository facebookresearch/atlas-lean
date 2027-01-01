/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Seams
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Double counting at contacts

An adjacency contributes one point to each of the tiles of its endpoints. For one tile,
this gives twice its retained internal adjacencies plus one per used contact. The only
extra tile besides the two square cores is a singleton at a right-angle bend.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core

/-- A tile records an origin and a natural side length. `Layout` restricts the latter to
one (a bend), three, or four. -/
public structure Tile where
  /-- The origin of the bounding square. -/
  o : Cell
  /-- The side of the bounding square. -/
  n : ℕ
  deriving DecidableEq

@[expose] public section

/-- Occupied cells of a tile in local coordinates. -/
def Tile.shape (t : Tile) := if t.n = 1 then [(0, 0)] else cells t.n

/-- The translated set of occupied cells. -/
def Tile.region (t : Tile) : Finset Cell := t.shape.toFinset.image (t.o + ·)

/-- All occupied cells of a family of tiles. -/
def board (T : Finset Tile) := T.biUnion Tile.region

/-- Local coordinates for a contact: the origin at side one, otherwise `port`. -/
def Tile.socket (t : Tile) (v pos : Bool) := if t.n = 1 then (0, 0) else port t.n v pos

/-- The endpoint on the side from which an edge is traversed in direction `pos`. -/
def point (e : Edge) (pos : Bool) : Cell := if pos then e.1 else step e.1 e.2

/-- For a decreasing direction, subtract one from the translated socket coordinate on that
axis, truncating at zero, to obtain the base of the edge. For an increasing direction use
the translated socket itself. -/
def Tile.face (t : Tile) (v pos : Bool) : Edge :=
  let p := t.o + t.socket v pos
  (if pos then p else p - step (0, 0) v, v)

/-- Which of the four contacts of `t` occur in `K`. -/
def Tile.bits (t : Tile) (K : Finset Edge) : Ports := fun v b => decide (t.face v b ∈ K)

/-- A side-one tile selects exactly one direction. Other sizes use `allowed`. -/
def Tile.rule (t : Tile) (s : Ports) : Prop := if t.n = 1 then weight s = 1 else allowed t.n s

/-- One for a bend, otherwise `bound t.n`, which is sharp for sides three and four. -/
def Tile.limit (t : Tile) : ℕ := if t.n = 1 then 1 else bound t.n

/-- Total score assigned to `t` by the retained edges `K`. -/
def Tile.load (t : Tile) (K : Finset Edge) :=
  2 * (K ∩ adj t.region).card + weight (t.bits K)

/-- Tiles of side one, three, or four have positive origin coordinates. Each occupied cell
belongs to a unique tile, each bounding square contains just its tile, and every crossing
uses a designated contact. Bends have a neighbor and at most one on each axis. Rectangles
contained in the board that traverse a contact have size one transverse to its axis. -/
structure Layout (T : Finset Tile) : Prop where
  /-- All tiles use one of the three sizes. -/
  size : ∀ t ∈ T, t.n = 1 ∨ t.n = 3 ∨ t.n = 4
  /-- The lower-coordinate endpoint exists even at negative contacts. -/
  pad : ∀ t ∈ T, 0 < t.o.1 ∧ 0 < t.o.2
  /-- A cell cannot be shared. -/
  unique : ∀ t ∈ T, ∀ u ∈ T, ∀ p ∈ t.region, p ∈ u.region → t = u
  /-- No other tile intrudes into the two missing corners. -/
  box : ∀ t ∈ T, ∀ p : Cell, p.1 < t.n → p.2 < t.n → t.o + p ∈ board T → p ∈ t.shape
  /-- Each adjacency leaving a tile is on the specified edge for that direction. -/
  contact : ∀ t ∈ T, ∀ e ∈ adj (board T), ∀ b, point e b ∈ t.region →
    point e (!b) ∉ t.region → e = t.face e.2 b
  /-- Bends have a neighbor but not two in opposite directions. -/
  bend : ∀ t ∈ T, t.n = 1 → 0 < weight (t.bits (adj (board T))) ∧
    ∀ v, t.face v false ∈ adj (board T) → t.face v true ∉ adj (board T)
  /-- A rectangle contained in the board which crosses a contact is thin. -/
  narrow : ∀ t ∈ T, ∀ v b, ∀ r, (∀ p, inRect r p → p ∈ board T) →
    t.face v b ∈ kept [r] → Thin r v

/-- A legal choice of board adjacencies realizing the rule at every tile. -/
def Solvable (T : Finset Tile) : Prop :=
  ∃ K ⊆ adj (board T), ∀ t ∈ T, t.rule (t.bits K)

/-- Half the difference between twice the adjacency count and the sum of the score limits,
using natural subtraction and rounding down. -/
def budget (T : Finset Tile) : ℕ :=
  (2 * (adj (board T)).card - ∑ t ∈ T, t.limit) / 2

/-- Occupancy on the board is witnessed by a tile. -/
@[simp] theorem mem_board {T : Finset Tile} {p : Cell} :
    p ∈ board T ↔ ∃ t ∈ T, p ∈ t.region := Finset.mem_biUnion

/-- Occupancy in a tile is witnessed by a local cell. -/
@[simp] theorem Tile.mem_region {t : Tile} {p : Cell} :
    p ∈ t.region ↔ ∃ q ∈ t.shape, t.o + q = p := by
  simp only [region, Finset.mem_image, List.mem_toFinset]

/-- A local cell translates into its tile exactly when it belongs to the shape. -/
@[simp] theorem Tile.add_mem_region {t : Tile} {p : Cell} : t.o + p ∈ t.region ↔ p ∈ t.shape := by
  simp only [mem_region, add_right_inj, exists_eq_right]

/-- A contact flag records membership of its edge. -/
@[simp] theorem Tile.bits_iff {t : Tile} {v b : Bool} {K : Finset Edge} :
    t.bits K v b ↔ t.face v b ∈ K := decide_eq_true_iff

/-- Bounds and omitted corners for local cells of a core. -/
@[simp] theorem mem_cells {p : Cell} {n : ℕ} :
    p ∈ cells n ↔ p.1 < n ∧ p.2 < n ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ 2 * n - 2 := by
  obtain ⟨x, y⟩ := p
  simp [cells, and_assoc, and_left_comm]

end

/-- A cell is inside a rectangle exactly when both coordinates lie in the two half-open
intervals starting at its origin, with lengths the width and height. -/
public theorem inside_iff {r : Rect} {p : Cell} : inRect r p ↔
    r.1 ≤ p.1 ∧ p.1 < r.1 + r.2.2.1 ∧ r.2.1 ≤ p.2 ∧ p.2 < r.2.1 + r.2.2.2 := by
  simp [inRect, and_assoc]

private def clip (t : Tile) (r : Rect) : Rect :=
  let x := r.1 - t.o.1
  let y := r.2.1 - t.o.2
  (x, y, min t.n (r.1 + r.2.2.1 - t.o.1) - x, min t.n (r.2.1 + r.2.2.2 - t.o.2) - y)

private theorem in_clip {t : Tile} {r : Rect} {p : Cell} :
    inRect (clip t r) p ↔ p.1 < t.n ∧ p.2 < t.n ∧ inRect r (t.o + p) := by
  rw [inside_iff, inside_iff]
  simp only [clip, Prod.fst_add, Prod.snd_add]
  omega

private def shift (t : Tile) (r : Rect) : Rect :=
  (t.o.1 + r.1, t.o.2 + r.2.1, r.2.2)

private theorem in_shift {t : Tile} {r : Rect} {p : Cell} :
    inRect (shift t r) p ↔ ∃ q, inRect r q ∧ t.o + q = p := by
  constructor
  · intro hp
    rw [inside_iff] at hp
    simp only [shift] at hp
    refine ⟨p - t.o, ?_, ?_⟩
    · rw [inside_iff]
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
        omega
  · rintro ⟨q, hq, rfl⟩
    simpa [inRect, shift, add_assoc] using hq

private theorem same_piece {rs : List Rect} (hd : rs.Pairwise RectDisjoint) {r s : Rect}
    (hr : r ∈ rs) (hs : s ∈ rs) {p : Cell} (hp : inRect r p) (hq : inRect s p) : r = s := by
  by_contra h
  have hd' := ((List.perm_cons_erase hr).pairwise_iff (fun h p e => h p e.symm)).mp hd
  exact (List.pairwise_cons.mp hd').1 _ ((List.mem_erase_of_ne (Ne.symm h)).mpr hs) _ ⟨hp, hq⟩

private theorem one_axis {s : Ports} (h : weight s = 1) {v w b c : Bool}
    (hv : s v b) (hw : s w c) : v = w := by
  unfold weight at h
  cases v <;> cases w <;> cases b <;> cases c <;> simp_all <;> omega

private theorem no_opposite (s : Ports) (ho : ∀ v, s v false → ¬s v true)
    (hc : ∀ b c, s false b → ¬s true c) : weight s ≤ 1 := by
  unfold weight
  cases a : s false false <;> cases b : s false true <;>
    cases c : s true false <;> cases d : s true true <;> simp_all

namespace Layout

variable {T : Finset Tile} (g : Layout T) {t : Tile}

/-- For a tile of one of the three allowed sizes at positive coordinates, the inner
endpoint of a contact lies in the tile and the other outside it. -/
public theorem face_spec (hs : t.n = 1 ∨ t.n = 3 ∨ t.n = 4)
    (hp : 0 < t.o.1 ∧ 0 < t.o.2) (v b : Bool) :
    point (t.face v b) b = t.o + t.socket v b ∧ t.socket v b ∈ t.shape ∧
      point (t.face v b) (!b) ∉ t.region := by
  obtain ⟨hx, hy⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · cases v <;> cases b <;> simp [point, Tile.face, step, Prod.ext_iff] <;> omega
  · rcases hs with hn | hn | hn <;> cases v <;> cases b <;>
      simp [Tile.socket, Tile.shape, hn, port]
  · intro h
    obtain ⟨p, hp, he⟩ := Tile.mem_region.mp h
    rcases hs with hn | hn | hn <;> cases v <;> cases b <;>
      simp [Tile.socket, Tile.shape, Tile.face, point, step, hn, port, Prod.ext_iff] at hp he <;>
      omega

include g

private theorem endpoint_count {p : Cell} (hp : p ∈ board T) :
    (∑ t ∈ T, if p ∈ t.region then 1 else 0) = 1 := by
  obtain ⟨u, hu, hp⟩ := mem_board.mp hp
  rw [Finset.sum_eq_single_of_mem u hu, ite_eq_left hp]
  intro t ht htu
  exact ite_eq_right (fun h => htu (g.unique _ ht _ hu p h hp))

private theorem count_one (ht : t ∈ T) {K : Finset Edge} (hk : K ⊆ adj (board T)) (b : Bool) :
    (∑ e ∈ K, if point e b ∈ t.region then 1 else 0) = (K ∩ adj t.region).card +
      (t.bits K false b).toNat + (t.bits K true b).toNat := by
  have aux (e : Edge) (he : e ∈ K) : (if point e b ∈ t.region then 1 else 0) =
      (if e ∈ adj t.region then 1 else 0) + (if t.face false b = e then 1 else 0) +
        (if t.face true b = e then 1 else 0) := by
    have edge (v) (h : t.face v b = e) : point e b ∈ t.region ∧ point e (!b) ∉ t.region := by
      rw [← h]
      obtain ⟨hx, hy, hz⟩ := face_spec (g.size _ ht) (g.pad _ ht) v b
      exact ⟨hx.symm ▸ Tile.add_mem_region.mpr hy, hz⟩
    have hi : e ∈ adj t.region ↔ point e b ∈ t.region ∧ point e (!b) ∈ t.region := by
      cases b <;> simp [point, and_comm]
    by_cases hf : t.face false b = e
    · have hne : t.face true b ≠ e := fun h => Bool.false_ne_true
        (congrArg Prod.snd (hf.trans h.symm))
      simp [hi, hf, hne, (edge _ hf).1, (edge _ hf).2]
    by_cases hg : t.face true b = e
    · simp [hi, hf, hg, (edge _ hg).1, (edge _ hg).2]
    have hh (hx : point e b ∈ t.region) : point e (!b) ∈ t.region := by
      by_contra hy
      have eq := (g.contact t ht e (hk he) b hx hy).symm
      cases hv : e.2 <;> rw [hv] at eq
      · exact hf eq
      · exact hg eq
    by_cases hx : point e b ∈ t.region
    · simp [hi, hx, hh hx, hf, hg]
    · simp [hi, hx, hf, hg]
  rw [Finset.sum_congr rfl aux, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq, ← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp [Tile.bits, Bool.toNat]

/-- In a layout, the sum of the tile scores for any subset of board adjacencies is twice
the size of that subset. -/
private theorem total {K : Finset Edge} (hk : K ⊆ adj (board T)) :
    (∑ t ∈ T, t.load K) = 2 * K.card := by
  have aux (b : Bool) : (∑ t ∈ T, ∑ e ∈ K, if point e b ∈ t.region then 1 else 0) = K.card := by
    rw [Finset.sum_comm, Finset.sum_eq_card_nsmul (b := 1)]
    · simp
    · intro e he
      apply g.endpoint_count
      cases b
      · exact (mem_adj.mp (hk he)).2
      · exact (mem_adj.mp (hk he)).1
  rw [two_mul, ← aux false]
  conv_rhs => rhs; rw [aux, ← aux true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [g.count_one ht hk, g.count_one ht hk, Tile.load, weight]
  omega

private theorem limit_le (ht : t ∈ T) : t.limit ≤ t.load (adj (board T)) := by
  unfold Tile.limit Tile.load
  split
  · next hn => have := (g.bend _ ht hn).1; omega
  · next hn =>
    have a : bound t.n ≤ 2 * (adj t.shape.toFinset).card := by
      unfold Tile.shape
      rcases (g.size _ ht).resolve_left hn with h | h <;> rw [h] <;> decide +kernel
    have b : (adj t.shape.toFinset).card ≤ (adj (board T) ∩ adj t.region).card := by
      apply Finset.card_le_card_of_injOn (fun e => (t.o + e.1, e.2))
      · intro e he
        obtain ⟨hp, hq⟩ := mem_adj.mp he
        have hs : step (t.o + e.1) e.2 = t.o + step e.1 e.2 := by
          cases e.2 <;> simp [step, Prod.ext_iff, add_assoc]
        have h₁ := (Tile.add_mem_region (t := t)).mpr (List.mem_toFinset.mp hp)
        have h₂ := (Tile.add_mem_region (t := t)).mpr (List.mem_toFinset.mp hq)
        rw [← hs] at h₂
        exact Finset.mem_inter.mpr ⟨mem_adj.mpr ⟨mem_board.mpr ⟨t, ht, h₁⟩,
          mem_board.mpr ⟨t, ht, h₂⟩⟩, mem_adj.mpr ⟨h₁, h₂⟩⟩
      · intro a _ b _ h
        exact Prod.ext (add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
    omega

private theorem box_bounds (ht : t ∈ T) {p : Cell} (hp : p ∈ t.shape) :
    p.1 < t.n ∧ p.2 < t.n := by
  rcases g.size _ ht with hn | hn | hn <;> simp [Tile.shape, hn] at hp ⊢ <;> grind

private theorem clip_part {P : List Cell} (hp : P.toFinset = board T) {rs : List Rect}
    (h : IsRectPartition P rs) (ht : t ∈ T) : IsRectPartition t.shape (rs.map (clip t)) := by
  refine ⟨?_, h.2.1.map _ ?_, ?_⟩
  · intro u hu p he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hx, hy, hq⟩ := in_clip.mp he
    exact g.box _ ht p hx hy (hp ▸ List.mem_toFinset.mpr (h.1 _ hr _ hq))
  · intro a b hd p he
    exact hd _ ⟨(in_clip.mp he.1).2.2, (in_clip.mp he.2).2.2⟩
  · intro p hq
    have hb := mem_board.mpr ⟨t, ht, Tile.add_mem_region.mpr hq⟩
    obtain ⟨r, hr, he⟩ := h.2.2 _ (List.mem_toFinset.mp (hp.symm ▸ hb))
    obtain ⟨hx, hy⟩ := g.box_bounds ht hq
    exact ⟨_, List.mem_map_of_mem hr, in_clip.mpr ⟨hx, hy, he⟩⟩

private theorem clip_count {P : List Cell} (hp : P.toFinset = board T) {rs : List Rect}
    (h : IsRectPartition P rs) (ht : t ∈ T) :
    (kept (rs.map (clip t))).card = (kept rs ∩ adj t.region).card := by
  have step_add (p v) : step (t.o + p) v = t.o + step p v := by
    cases v <;> simp [step, Prod.ext_iff, add_assoc]
  have part := g.clip_part hp h ht
  apply Finset.card_bij (fun e _ => (t.o + e.1, e.2))
  · intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := mem_kept.mp he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    refine Finset.mem_inter.mpr ⟨mem_kept.mpr ⟨u, hu, (in_clip.mp h₁).2.2, ?_⟩,
      mem_adj.mpr ⟨Tile.add_mem_region.mpr (part.1 _ (List.mem_map_of_mem hu) _ h₁), ?_⟩⟩
    · simpa only [step_add] using (in_clip.mp h₂).2.2
    · simpa only [step_add] using (Tile.add_mem_region (t := t)).mpr
        (part.1 _ (List.mem_map_of_mem hu) _ h₂)
  · intro e _ f _ he
    exact Prod.ext (add_left_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨p, v⟩ he
    obtain ⟨hk, ha⟩ := Finset.mem_inter.mp he
    obtain ⟨u, hu, h₁, h₂⟩ := mem_kept.mp hk
    obtain ⟨h₃, h₄⟩ := mem_adj.mp ha
    change p ∈ t.region at h₃
    change step p v ∈ t.region at h₄
    change inRect u p at h₁
    change inRect u (step p v) at h₂
    obtain ⟨q, hq, rfl⟩ := Tile.mem_region.mp h₃
    rw [step_add] at h₂ h₄
    obtain ⟨hx, hy⟩ := g.box_bounds ht hq
    obtain ⟨hx', hy'⟩ := g.box_bounds ht (Tile.add_mem_region.mp h₄)
    exact ⟨(q, v), mem_kept.mpr ⟨clip t u, List.mem_map_of_mem hu,
      in_clip.mpr ⟨hx, hy, h₁⟩, in_clip.mpr ⟨hx', hy', h₂⟩⟩, rfl⟩

private theorem active {P : List Cell} (hp : P.toFinset = board T) {rs : List Rect}
    (h : IsRectPartition P rs) (ht : t ∈ T) {v b : Bool} (he : t.bits (kept rs) v b) :
    ∃ r ∈ rs, inRect r (t.o + t.socket v b) ∧ Thin r v := by
  obtain ⟨r, hr, hx, hy⟩ := mem_kept.mp (Tile.bits_iff.mp he)
  refine ⟨r, hr, ?_, g.narrow _ ht v b r (fun p hq => hp ▸ List.mem_toFinset.mpr (h.1 _ hr p hq))
    (mem_kept.mpr ⟨r, .head _, hx, hy⟩)⟩
  rw [← (face_spec (g.size _ ht) (g.pad _ ht) v b).1]
  cases b
  · exact hy
  · exact hx

private theorem bend_bound {P : List Cell} (hp : P.toFinset = board T) {rs : List Rect}
    (h : IsRectPartition P rs) (ht : t ∈ T) (hn : t.n = 1) : weight (t.bits (kept rs)) ≤ 1 := by
  have sub := kept_subset h
  rw [hp] at sub
  apply no_opposite
  · exact fun v a b => (g.bend _ ht hn).2 v (sub (Tile.bits_iff.mp a)) (sub (Tile.bits_iff.mp b))
  · intro b c hb hc
    obtain ⟨r, hr, hx, wx⟩ := g.active hp h ht hb
    obtain ⟨s, hs, hy, wy⟩ := g.active hp h ht hc
    simp only [Tile.socket, hn, ↓reduceIte] at hx hy
    obtain rfl := same_piece h.2.1 hr hs hx hy
    obtain ⟨a, ha, hu, hv⟩ := mem_kept.mp (Tile.bits_iff.mp hb)
    have eq : a = r := by
      apply same_piece h.2.1 ha hr _ hx
      have hpt := (face_spec (g.size _ ht) (g.pad _ ht) false b).1
      simp only [Tile.socket, hn, ↓reduceIte] at hpt
      rw [← hpt]
      cases b
      · exact hv
      · exact hu
    subst a
    change inRect r (step (t.face false b).1 false) at hv
    simp only [inRect, Bool.and_eq_true, decide_eq_true_eq, step, Bool.false_eq_true,
      ↓reduceIte] at hu hv
    change r.2.2.1 = 1 at wy
    omega

private theorem upper {P : List Cell} (hp : P.toFinset = board T) {rs : List Rect}
    (h : IsRectPartition P rs) (ht : t ∈ T) :
    t.load (kept rs) ≤ t.limit ∧ (t.load (kept rs) = t.limit → t.rule (t.bits (kept rs))) := by
  by_cases hn : t.n = 1
  · have eq : adj t.region = ∅ := by
      ext ⟨p, v⟩
      cases v <;> simp [Tile.shape, hn, step, Prod.ext_iff] <;> omega
    simpa only [Tile.load, Tile.limit, Tile.rule, hn, eq, Finset.inter_empty, Finset.card_empty,
      Nat.mul_zero, Nat.zero_add, ↓reduceIte] using
      And.intro (g.bend_bound hp h ht hn) (id (α := weight (t.bits (kept rs)) = 1))
  have hs := (g.size _ ht).resolve_left hn
  have part := g.clip_part hp h ht
  rw [Tile.shape, ite_eq_right hn] at part
  have sel : ∀ v b, t.bits (kept rs) v b → available t.n (rs.map (clip t)) v b := by
    intro v b he
    obtain ⟨r, hr, hx, hw⟩ := g.active hp h ht he
    obtain ⟨xp, yp⟩ := g.box_bounds ht (face_spec (g.size _ ht) (g.pad _ ht) v b).2.1
    have hq := in_clip.mpr ⟨xp, yp, hx⟩
    rw [Tile.socket, ite_eq_right hn] at hq
    apply List.any_eq_true.mpr
    refine ⟨clip t r, List.mem_map_of_mem hr, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    refine ⟨hq, ?_⟩
    rw [inside_iff] at hq
    cases v <;> simp only [Thin, clip, Bool.false_eq_true, ↓reduceIte] at hw hq ⊢ <;> omega
  have eq : t.load (kept rs) = score (rs.map (clip t)) (t.bits (kept rs)) := by
    rw [Tile.load, ← g.clip_count hp h ht, card_kept part.2.1, score]
  rw [eq, Tile.limit, ite_eq_right hn, Tile.rule, ite_eq_right hn]
  obtain ⟨le, he⟩ := score_bound hs part sel
  exact ⟨le, fun h => (he h).2⟩

private theorem local_cover (ht : t ∈ T) {s : Ports} (h : t.rule s) :
    ∃ rs, IsRectPartition t.region.toList rs ∧ 2 * (kept rs).card + weight s = t.limit ∧
      ∀ v b, s v b → ∃ r ∈ rs, inRect r (point (t.face v b) b) ∧ Thin r v := by
  obtain ⟨rs, part, hs, hscore⟩ : ∃ rs, IsRectPartition t.shape rs ∧
      (∀ v b, s v b → ∃ r ∈ rs, inRect r (t.socket v b) ∧ Thin r v) ∧ score rs s = t.limit := by
    unfold Tile.rule at h
    by_cases hn : t.n = 1
    · rw [ite_eq_left hn] at h
      refine ⟨[(0, 0, 1, 1)], ⟨?_, by simp, ?_⟩, ?_, ?_⟩
      · intro r hr p hp
        obtain rfl := List.mem_singleton.mp hr
        rw [inside_iff] at hp
        simp [Tile.shape, hn, Prod.ext_iff]
        dsimp at hp
        omega
      · intro p hp
        rw [Tile.shape, ite_eq_left hn, List.mem_singleton] at hp
        subst p
        exact ⟨_, .head _, by decide⟩
      · intro v b _
        refine ⟨_, .head _, ?_, ?_⟩
        · simp [Tile.socket, hn, inRect]
        · simp [Thin]
      · simp [score, bonds, Tile.limit, hn, h]
    · obtain ⟨rs, hp, _, he, hscore⟩ := attain ((g.size _ ht).resolve_left hn)
        (s := s) (by simpa only [ite_eq_right hn] using h)
      refine ⟨rs, by simpa only [Tile.shape, ite_eq_right hn] using hp, ?_,
        by simpa only [Tile.limit, ite_eq_right hn] using hscore⟩
      intro v b hv
      rw [← he] at hv
      obtain ⟨r, hr, hr'⟩ := List.any_eq_true.mp hv
      rw [Tile.socket, ite_eq_right hn]
      rw [Bool.and_eq_true, beq_iff_eq] at hr'
      exact ⟨r, hr, hr'⟩
  have hd : (rs.map (shift t)).Pairwise RectDisjoint := by
    apply part.2.1.map
    intro r u hu p he
    obtain ⟨x, hx, rfl⟩ := in_shift.mp he.1
    obtain ⟨y, hy, e⟩ := in_shift.mp he.2
    exact hu _ ⟨hx, add_left_cancel e ▸ hy⟩
  refine ⟨rs.map (shift t), ⟨?_, hd, ?_⟩, ?_, ?_⟩
  · intro r hr p he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q, hq, rfl⟩ := in_shift.mp he
    exact Finset.mem_toList.mpr (Tile.add_mem_region.mpr (part.1 _ hu _ hq))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Tile.mem_region.mp (Finset.mem_toList.mp hp)
    obtain ⟨r, hr, he⟩ := part.2.2 _ hq
    exact ⟨_, List.mem_map_of_mem hr, in_shift.mpr ⟨q, he, rfl⟩⟩
  · rw [card_kept hd, List.map_map]
    exact hscore
  · intro v b hv
    obtain ⟨r, hr, hx, hw⟩ := hs v b hv
    exact ⟨_, List.mem_map_of_mem hr,
      in_shift.mpr ⟨_, hx, (face_spec (g.size _ ht) (g.pad _ ht) v b).1.symm⟩, hw⟩

private theorem combine {P : List Cell} (hp : P.toFinset = board T) {f : Tile → List Rect}
    (hf : ∀ t ∈ T, IsRectPartition t.region.toList (f t)) :
    IsRectPartition P (T.toList.flatMap f) := by
  have ins (t) (ht : t ∈ T.toList) (r) (hr : r ∈ f t) (p) (h : inRect r p) : p ∈ t.region :=
    Finset.mem_toList.mp ((hf t (Finset.mem_toList.mp ht)).1 _ hr _ h)
  refine ⟨?_, List.pairwise_flatMap.mpr ⟨fun t ht => (hf _ (Finset.mem_toList.mp ht)).2.1,
    T.nodup_toList.imp_of_mem ?_⟩, ?_⟩
  · intro r hr p h
    obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
    apply List.mem_toFinset.mp
    rw [hp]
    exact mem_board.mpr ⟨_, Finset.mem_toList.mp ht, ins t ht r hr p h⟩
  · intro t u ht hu ne r hr s hs p h
    exact ne (g.unique _ (Finset.mem_toList.mp ht) _ (Finset.mem_toList.mp hu) p
      (ins _ ht _ hr _ h.1) (ins _ hu _ hs _ h.2))
  · intro p h
    have hq := List.mem_toFinset.mpr h
    rw [hp] at hq
    obtain ⟨t, ht, h⟩ := mem_board.mp hq
    obtain ⟨r, hr, he⟩ := (hf t ht).2.2 _ (Finset.mem_toList.mpr h)
    exact ⟨r, List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr ht, hr⟩, he⟩

private def seams (T : Finset Tile) (K : Finset Edge) :=
  K.filter fun e => ∃ t ∈ T, ∃ b, e = t.face e.2 b

private theorem on_seam {K : Finset Edge} (hk : K ⊆ adj (board T))
    {e : Edge} (he : e ∈ seams T K) {p : Cell} (hp : Touch e p) :
    ∃ t ∈ T, ∃ b, e = t.face e.2 b ∧ point e b = p ∧ p ∈ t.region := by
  obtain ⟨hk', u, hu, a, ha⟩ := Finset.mem_filter.mp he
  have pu : point e a ∈ u.region ∧ point e (!a) ∉ u.region := by
    obtain ⟨heq, hi, ho⟩ := face_spec (g.size _ hu) (g.pad _ hu) e.2 a
    exact ⟨by rw [ha, heq]; exact Tile.add_mem_region.mpr hi, by rw [ha]; exact ho⟩
  obtain ⟨b, hb⟩ : ∃ b, point e b = p := by
    rcases hp with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩
  by_cases h : b = a
  · subst b
    exact ⟨u, hu, a, ha, hb, hb ▸ pu.1⟩
  have hba : b = !a := by cases b <;> cases a <;> simp at h ⊢
  have hq : point e b ∈ board T := by
    cases b
    · exact (mem_adj.mp (hk hk')).2
    · exact (mem_adj.mp (hk hk')).1
  obtain ⟨t, ht, hq⟩ := mem_board.mp hq
  refine ⟨t, ht, b, g.contact _ ht e (hk hk') b hq ?_, hb, hb ▸ hq⟩
  intro h'
  rw [hba, Bool.not_not] at h'
  obtain rfl := g.unique _ ht _ hu _ h' pu.1
  exact pu.2 (hba ▸ hq)

private theorem straight {K : Finset Edge} (hk : K ⊆ adj (board T))
    (h : ∀ t ∈ T, t.rule (t.bits K)) : Straight (seams T K) := by
  intro e he f hf p hpe hpf
  obtain ⟨t, ht, b, hb, hb', hp⟩ := g.on_seam hk he hpe
  obtain ⟨u, hu, c, hc, hc', hq⟩ := g.on_seam hk hf hpf
  obtain rfl := g.unique t ht u hu p hp hq
  by_cases hn : t.n = 1
  · have hw := h t ht
    rw [Tile.rule, ite_eq_left hn] at hw
    apply one_axis (b := b) (c := c) hw
    · rw [Tile.bits_iff, ← hb]
      exact (Finset.mem_filter.mp he).1
    · rw [Tile.bits_iff, ← hc]
      exact (Finset.mem_filter.mp hf).1
  have eq : t.o + t.socket e.2 b = t.o + t.socket f.2 c := by
    rw [← (face_spec (g.size _ ht) (g.pad _ ht) e.2 b).1,
      ← (face_spec (g.size _ ht) (g.pad _ ht) f.2 c).1, ← hb, ← hc, hb', hc']
  have hxy := add_left_cancel eq
  rcases (g.size _ ht).resolve_left hn with hn' | hn' <;>
    cases ha : e.2 <;> cases hd : f.2 <;> cases b <;> cases c <;>
    simp [Tile.socket, port, ha, hd, hn'] at hxy ⊢

private theorem realize {P : List Cell} (hp : P.toFinset = board T) {K : Finset Edge}
    (hk : K ⊆ adj (board T)) (h : ∀ t ∈ T, t.rule (t.bits K)) :
    ∃ rs, IsRectPartition P rs ∧ ∀ t ∈ T, t.limit ≤ t.load (kept rs) := by
  classical
  have hw (t : Tile) (ht : t ∈ T) := g.local_cover ht (h t ht)
  let f (t : Tile) := if ht : t ∈ T then (hw t ht).choose else []
  have spec (t : Tile) (ht : t ∈ T) : IsRectPartition t.region.toList (f t) ∧
      2 * (kept (f t)).card + weight (t.bits K) = t.limit ∧
      ∀ v b, t.bits K v b → ∃ r ∈ f t, inRect r (point (t.face v b) b) ∧ Thin r v := by
    rw [show f t = (hw t ht).choose by simp [f, ht]]
    exact (hw t ht).choose_spec
  have part := g.combine hp (f := f) (fun t ht => (spec _ ht).1)
  have ready : Ready (seams T K) (T.toList.flatMap f) := by
    intro e he p hp
    obtain ⟨t, ht, b, hb, hb', _⟩ := g.on_seam hk he hp
    have bit : t.bits K e.2 b := Tile.bits_iff.mpr (hb ▸ (Finset.mem_filter.mp he).1)
    obtain ⟨r, hr, hx, ht'⟩ := (spec t ht).2.2 e.2 b bit
    rw [← hb, hb'] at hx
    exact ⟨r, List.mem_flatMap.mpr ⟨t, Finset.mem_toList.mpr ht, hr⟩, hx, ht'⟩
  obtain ⟨rs, hr, hsub, hs⟩ := glue part (g.straight hk h) ready
  refine ⟨rs, hr, fun t ht => ?_⟩
  obtain ⟨htp, heq, _⟩ := spec t ht
  have hle : (kept (f t)).card ≤ (kept rs ∩ adj t.region).card := by
    apply Finset.card_le_card
    intro e he
    have hin := kept_subset htp he
    rw [Finset.toList_toFinset] at hin
    refine Finset.mem_inter.mpr ⟨hsub ?_, hin⟩
    obtain ⟨r, hr, hx, hy⟩ := mem_kept.mp he
    exact mem_kept.mpr ⟨r, List.mem_flatMap.mpr ⟨t, Finset.mem_toList.mpr ht, hr⟩, hx, hy⟩
  have hbit (v b) : (t.bits K v b).toNat ≤ (t.bits (kept rs) v b).toNat := by
    by_cases h' : t.bits K v b
    · have h'' : t.bits (kept rs) v b := Tile.bits_iff.mpr (hs
        (Finset.mem_filter.mpr ⟨Tile.bits_iff.mp h', t, ht, b, rfl⟩))
      rw [h', h'']
    · simp [h']
  have := hbit false false
  have := hbit false true
  have := hbit true false
  have := hbit true true
  rw [← heq, Tile.load, weight, weight]
  omega

/-- On a board satisfying the layout conditions the cut budget is met exactly when all
local contact rules have a simultaneous solution. The input list must have no duplicates
and enumerate the board, but its order is irrelevant. -/
public theorem feasible {P : List Cell} (hp : P.toFinset = board T) (nd : P.Nodup) :
    MinimumEdgeLengthRectangularPartitioningFeasible (P, budget T) ↔ Solvable T := by
  have hmax := Finset.sum_le_sum (s := T) (fun t ht => g.limit_le ht)
  rw [g.total (Finset.Subset.refl _)] at hmax
  have facts (rs : List Rect) (hr : IsRectPartition P rs) :
      kept rs ⊆ adj (board T) ∧ edgeLength P rs + (kept rs).card = (adj (board T)).card := by
    rw [← hp]
    exact ⟨kept_subset hr, length_add_kept nd hr⟩
  constructor
  · rintro ⟨rs, hr, he⟩
    change edgeLength P rs ≤ budget T at he
    obtain ⟨hs, hl⟩ := facts rs hr
    have hle := fun t ht => (g.upper hp hr (t := t) ht).1
    have heq : (∑ t ∈ T, t.load (kept rs)) = ∑ t ∈ T, t.limit := by
      have := Finset.sum_le_sum hle
      rw [g.total hs] at this ⊢
      unfold budget at he
      omega
    exact ⟨kept rs, hs, fun t ht => (g.upper hp hr ht).2
      ((Finset.sum_eq_sum_iff_of_le hle).mp heq t ht)⟩
  · rintro ⟨K, hk, h⟩
    obtain ⟨rs, hr, hb⟩ := g.realize hp hk h
    obtain ⟨hs, hl⟩ := facts rs hr
    have := Finset.sum_le_sum hb
    rw [g.total hs] at this
    refine ⟨rs, hr, ?_⟩
    change edgeLength P rs ≤ budget T
    unfold budget
    omega

end Layout

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core
